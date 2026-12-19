# Certified Weight-Space Programming in Hardware-Native E2M1 (NVFP4)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25392967.svg)](https://doi.org/10.5281/zenodo.25392967) · **Zenodo (PDF + archive):** [10.5281/zenodo.25392967](https://zenodo.org/records/25392967) (Concept DOI: [10.5281/zenodo.25392966](https://doi.org/10.5281/zenodo.25392966)) · **Writeup:** [kevencrick.com/p/certified-iwsp-e2m1-lean4/](https://kevencrick.com/p/certified-iwsp-e2m1-lean4/)

Lean 4 proofs (Lean 4.37.0, core library `Init` only, no package dependencies) for two fixed transformer parameter tables whose coefficients all lie in the scalar E2M1 alphabet {0, ±0.5, ±1, ±1.5, ±2, ±3, ±4, ±6}. One table recognizes the Dyck-1 language and the other adds binary numbers. Both work at every positive input length. The development also proves matching lower bounds on the architecture under explicitly stated model classes.

**Author:** Keven Crick (ORCID 0009-0005-1705-5205).
**Acknowledged related work:** the public GitHub repositories `PilferedParrot/certwsp` (2026-11-30) and `Aditi0522/Cinder` (2026-11-21) also use the term weight-space programming. Going by their published descriptions, `certwsp` provides Lean 4 specifications, bound-propagation and MILP verification benchmarks, and certificate-survival experiments for weight-space-programmed networks. `Cinder` studies weight-space modifications aimed at Lean theorem-proving performance. Neither one states all-length proofs for fixed E2M1 parameter tables, and this development is independent of both.
**Prior transformer constructions:** Transformer constructions for these tasks predate this work. RASP (Weiss et al., ICML 2021, arXiv:2106.06981) gives Dyck-1 programs compiling to 2 layers and 1 head (2L/1H), and Tracr (Lindner et al., NeurIPS 2023, arXiv:2301.05062) compiles RASP programs to weights. C-RASP (Yang & Chiang, NeurIPS 2024, arXiv:2404.04393v2; depth hierarchy for fixed-precision rounding transformers in Yang, Cadilhac & Chiang, arXiv:2506.16055v3) and ALTA (Shaw et al., arXiv:2410.18077v2) extend this, with ALTA constructing length-invariant addition and parity for Universal Transformers. Yao et al. (ACL 2021, arXiv:2105.11115v3) construct bounded-depth Dyck transformers, and Jiang et al. (arXiv:2602.16473v2) verify C-RASP programs with SMT-based model checking. Our contribution is restricted to fixed parameter tables whose entries lie in the E2M1 alphabet, exactness proofs at every length in pure-core Lean, and matching lower bounds in the stated model classes.
**Search scope:** No prior Lean 4 formalization of exact E2M1 transformer circuits for Dyck-1 recognition or binary addition was found in dated searches of GitHub and Palomar (December 18, 2026); absence of a hit does not establish global priority.

## The two circuits

| Circuit | Attention | Layers | Heads per layer | Residual width | ReLU widths | Slots | Nonzero | Biases |
|---|---|---:|---:|---:|---|---:|---:|---|
| Dyck-1 | inclusive causal uniform (zero query and key rows) | 2 | 1 | 2 | 3, 1 | 38 | 15 (all ±1) | none |
| Binary addition | strict causal, rightmost hard, with BOS | 1 | 1 | 2 | 1 | 30 | 16 (values in {−2,…,2}) | in E2M1 |

Neither circuit uses positional encodings (NoPE), layer normalization or learned scale factors. Lean checks the signed integer codes obtained by doubling each coefficient, and it checks that halving those codes recovers the coefficients exactly (`tables`). `weights.jsonl` lists both tables as doubled codes, and `Weights.lean` regenerates them from the definitions.

"E2M1" here means the scalar payload alphabet. NVFP4 and MX block and tensor scales do not appear in these equations. No device kernel or hardware run is certified.

## What is proved

All names are in the namespace `CertifiedIWSP`. The definitions are in `CertifiedIWSP/Model.lean`, and the entry point is `CertifiedIWSP/Solution.lean`.

### Dyck-1 recognizer (`Dyck.lean`, `Bounds.lean`, `Precision.lean`, `Scan.lean`)

- **Uniform attention.** `flat_logits`, `unit_mass`, `uniform_row`, `normalized_mass`: all logits are zero. For any score transform g with g(0) = 1 (the exponential included) and any inverse temperature, every attention weight equals 1/n. The last statement holds over every linearly ordered field.
- **Exactness.** `dyck_exact`: for every word w with |w| ≥ 1, the circuit's final score has a positive denominator and a nonnegative numerator, and the numerator is 0 exactly when w is a Dyck-1 word.
  - Lean computes this in exact integer arithmetic, with numerator and denominator kept separate. The layer means are cleared position by position and the fractions are added by cross multiplication (`sum_formula` and the layer formula in `Dyck.lean`).
  - Identifying this form with a rational forward pass uses the positive homogeneity of the bias-free ReLU layers. That step is explained in the comments of `Model.lean` but is not a separate Lean theorem.
- **Depth lower bound, and its scope.** `dyck1_depth_lower_bound` proves `¬ Shallow Dyck`. The depth lower bound is proved for permutation-invariant pooling (the `Shallow` class: softmax / CAHA / linear). In that class, no one-layer model whose final-position output is read by an arbitrary postprocessor can recognize Dyck-1, for any embedding and any number of heads.
  - Tie-breaking hard-attention variants (L-UHA / R-UHA) are **not** covered by the formal results.
  - `unrestricted_tie` shows why the restriction is needed. If a tie policy may inspect the ordered prefix, a single selection decides Dyck-1.
  - `sum_heads_impossible` covers heads that are coordinate sums of per-token features. `interior_collision` gives an infinite family of colliding pairs.
- **Binary32.**
  - Lean does **not** model floating-point execution of the Dyck-1 circuit. `dyck_nondyadic` shows only that the layer-one mean of the prefix `(()` is 1/3, which has no finite binary expansion.
  - In binary32, whether the accept/reject decision stays exact depends on how attention is evaluated:
    - *Post-divided attention.* Here the unnormalized value sum is accumulated and then divided once, as in FlashAttention-style online softmax. The decision survives because each division preserves sign and zero.
    - *Eager attention.* Here normalized probabilities are multiplied into the values (P@V). Binary32 fails from length 6: the Dyck word `((()))` is rejected.
  - These are numerical observations (sequential binary32 accumulation, exhaustive over all words up to length 14), not Lean theorems.
  - What Lean does prove (`exact_integers`, `balance_bound`, `scan_spec`, `scan_decision`) is a separate result: a division-free streaming scan, with any rounding that fixes representable integers, reaches the same decision as the exact circuit for every length up to 2²⁴. This guarantee concerns the decision only.

### Binary adder (`Addition.lean`, `Bounds.lean`, `Tight.lean`, `Precision.lean`)

- **Exactness.**
  - `rightmost_max`: the hard head returns the rightmost maximum, with BOS included.
  - `carry_exact`: the head reads the incoming carry.
  - `adder_bit`, `add_columns`, `digits_spec`, `adder_exact`: for all L and all A, B < 2^L, the L + 1 output bits are binary digits and decode to A + B.
- **All-length rounding invariance.** `bounded_trace` and `trace_binary32` show that every intermediate value lies in {0, ±1, ±2, ±3}, which are exact binary32 values. `rounded_pair` and `rounded_exact` then cover any operation-by-operation rounding that fixes these values. Under such rounding, with exact comparisons and rightmost tie selection, the output bit is unchanged at every length.
- **Matching lower bounds for (D, H, d_model, d_ff) = (1, 1, 2, 1).** The four bounds are proved in two model classes, not in one:
  - `depth_heads_lower_bound` gives D ≥ 1 and H ≥ 1. The class is any stack of positionwise blocks: arbitrary types, embeddings that may depend on position, arbitrary residual updates, and H context channels that may see the whole history. Any such stack that decides the final carry at the zero pad needs at least one block and at least one channel.
  - `d_model_lower_bound`, `d_ff_lower_bound`, `joint_lower` give d_model ≥ 2 and d_ff ≥ 1 jointly. The class is one layer with one strict causal rightmost hard-attention head and BOS. It uses **NoPE token-only embeddings** e : Tok → R^d, an affine-key score for the d_model bound, and an additive residual with a strict or inclusive threshold readout for the d_ff bound. The bounds hold over every commutative ring with a compatible linear order (`Lean.Grind.OrderedRing`, for example Int or Rat). The real numbers satisfy these axioms, but `Init` has no real-number type and none is constructed.
  - `six_witnesses` collects the six forced score and readout relations used for these bounds.
  - `joint_upper` (CanAdd Int 2 1) and `stack_upper` (one block with one channel) show that the concrete network attains all four values.
  - Nothing is claimed about trading extra layers or heads for width, or about the number of nonzero coefficients.

## Scope

- The statements cover exact integer and rational semantics, and value-preserving rounding models. Neither GPU kernels nor attention kernels are modeled.
- NoPE, a final-token readout and the stated head symmetry are hypotheses of the Dyck-1 depth bound. NoPE token-only embeddings and one rightmost hard head are hypotheses of the width and hidden-size bounds.

## Build and check

Requirements: Lean 4.37.0. There are no external packages.

```bash
sha256sum -c SHA256SUMS
lake build
lake env lean Audit.lean
lake env leanchecker --fresh CertifiedIWSP.Solution
lake env lean Weights.lean
```

**Size and hygiene.**
- The 8 modules in `CertifiedIWSP/` contain 941 lines, 57 theorems (37 public) and 84 definitions.
- Every module starts with `module`. Each module imports only `Init` or other modules of the library.
- The modules contain no `sorry`, no `axiom` and no `native_decide`.
- `#print axioms` for the 34 declarations named above reports only `propext`, `Classical.choice` and `Quot.sound`.

**Independent checks.** These used the unmodified sources, with Lean 4.37.0 at commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d.
- **x86-64 and aarch64:** a clean `lake build` with 0 warnings, the 34 axiom reports and a fresh kernel replay by `leanchecker`. The axiom reports are identical on both architectures and use only `propext`, `Classical.choice` and `Quot.sound`. The statements were compared verbatim with an independent statement-only copy, and the parameter tables were regenerated and matched.
- **Non-vacuity:** the lower-bound hypotheses are inhabited by the concrete adder over Int. The one-layer class used for the Dyck-1 depth bound is inhabited. The rounding hypotheses are satisfied by exact rounding.
- **Altered statements rejected:** 33 deliberately false versions of the theorem statements and 16 deliberately false versions of the definitions were all rejected. The altered definitions include removing the permutation-invariance hypothesis of the depth bound.
- **Automated sweep:** 77 further statement mutations (inequality flips, hypothesis removals and a trivialized definition) were all rejected, so no hypothesis is unused.

## Licence

Apache-2.0 (see `LICENSE`).

## How to cite

Keven Crick, *Certified Weight-Space Programming in Hardware-Native E2M1 (NVFP4)* (Lean 4 formalization), 2026.

Related literature (DOI/arXiv only):
- G. Weiss, Y. Goldberg and E. Yahav, *Thinking Like Transformers*, arXiv:2106.06981 (ICML 2021).
- D. Lindner et al., *Tracr: Compiled Transformers as a Laboratory for Interpretability*, arXiv:2301.05062 (NeurIPS 2023).
- A. Yang and D. Chiang, *Counting Like Transformers: Compiling Temporal Counting Logic Into Softmax Transformers*, arXiv:2404.04393v2 (NeurIPS 2024).
- A. Yang, M. Cadilhac and D. Chiang, *Knee-Deep in C-RASP: A Transformer Depth Hierarchy*, arXiv:2506.16055v3.
- P. Shaw et al., *ALTA: Compiler-Based Analysis of Transformers*, arXiv:2410.18077v2.
- S. Yao, B. Peng, C. Papadimitriou and K. Narasimhan, *Self-Attention Networks Can Process Bounded Hierarchical Languages*, arXiv:2105.11115v3 (ACL 2021).
- H. Jiang, M. Hague, P. Rümmer and A. W. Lin, *Synthesis and Verification of Transformer Programs*, arXiv:2602.16473v2.
- Y. Mehta et al., *Interpretable weight-space programming builds transparent transformers and brain encoding models*, arXiv:2611.18114.
- S. Bhattamishra, K. Ahuja and N. Goyal, *On the Ability and Limitations of Transformers to Recognize Formal Languages*, arXiv:2009.11264.
- A. Yang et al., *The Transformer Cookbook*, arXiv:2510.00368 (§9.2.1).
- Y. Wang, Z. Wang and H. Kang, *An Algebra of Transformers*, arXiv:2610.36795 (§7.2).
- B. Darvish Rouhani et al., *Microscaling Data Formats for Deep Learning*, arXiv:2310.10537 (E2M1 element format).
- IEEE Standard for Floating-Point Arithmetic, IEEE 754-2019, doi:10.1109/IEEESTD.2019.8766229 (binary32).

---

## Manuscript & Fail-Closed Verification

- **Manuscript:** `latex/main.pdf` (sources in `latex/main.tex`, `latex/references.bib`, `latex/main.bbl`, Version `v1.0.0`, Apache-2.0)
- **Fail-Closed Verification:** `python3 -IB repro/verify_all.py` (add `--lake /path/to/lake` for live build, audits, and `leanchecker --fresh`)

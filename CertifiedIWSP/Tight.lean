module
public import CertifiedIWSP.Bounds
public import CertifiedIWSP.Dyck
public section
namespace CertifiedIWSP
open Std Lean.Grind

private theorem pad_target (h : List Col) : target h Z = 1 ↔ carry h = 1 := by
  have hc := (carry_exact h Z).2
  change (0 + carry h) % 2 = 1 ↔ _
  omega

theorem joint_lower {R : Type} [CommRing R] [LE R] [DecidableLE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] {d f : Nat}
    (ok : CanAdd R d f) : 2 ≤ d ∧ 1 ≤ f := by
  obtain ⟨e,rows,own,past,extra,weak,hit⟩ := ok
  refine ⟨?_, d_ff_lower_bound weak _ _ _ _ hit⟩
  apply d_model_lower_bound e (rows Z) (fun u =>
    positive weak (own Z + past u + (List.finRange f).foldr (fun i a => extra Z u i + a) 0))
  intro h _
  exact (hit h Z).trans (pad_target h)

private theorem actual_score (x : Col) (t : Tok) :
    keyScore (actualRows x) (vec (embed t)) = score x t := by
  change affine aq (embed (some x)) *
    (ak.1.1 * (embed t).1 + (ak.1.2 * (embed t).2 + 0) + ak.2) + 0 = _
  simp [score, affine, dot]

private theorem actual_output (x : Col) (t : Tok) :
    ownTerm x + pastTerm (vec (embed t)) + (List.finRange 1).foldr
      (fun i a => reluTerm x (vec (embed t)) i + a) 0 = readBit x t := by
  have hu : unvec (vec (embed t)) = embed t := rfl
  simp [ownTerm,pastTerm,reluTerm,hu,List.finRange_succ,readBit,finalV,hidden,res,val,
    plus,dot,ar,ao,a2,mulV]
  <;> omega

theorem joint_upper : CanAdd Int 2 1 := by
  refine ⟨fun t => vec (embed t),actualRows,ownTerm,pastTerm,reluTerm,false,?_⟩
  intro h x
  unfold classify
  simp only [actual_score, actual_output]
  change 0 < emit h x ↔ _
  rw [adder_bit]
  unfold target
  omega

/-- The concrete one-block realization also witnesses the depth/head envelope. -/
theorem stack_upper :
    ∃ bs : List (Block 1 V Int), bs.length = 1 ∧
      ∀ h x, dot ar (stack (fun _ y => embed (some y)) bs h x) = emit h x := by
  let update := fun (_ : Nat) (u : V) (a : Fin 1 → Int) =>
    let z := plus u (mulV (a 0) ao)
    plus z (plus (mulV (max 0 (affine a1 z)) a2.1) a2.2)
  exact ⟨[(update,fun h x _ => val (pick (score x) h))],rfl,fun _ _ => rfl⟩
end CertifiedIWSP

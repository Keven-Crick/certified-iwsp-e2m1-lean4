module
public import CertifiedIWSP.Model
public section
namespace CertifiedIWSP
open Std Lean.Grind

theorem tables :
    audit dyckWeights [-1,0,1] 38 15 ∧ audit addWeights [-2,-1,0,1,2] 30 16 ∧
    f1.length = 3 ∧ f2.length = 1 := by
  unfold audit
  decide +kernel

theorem flat_logits (x y : V) : dot q0 x * dot k0 y = 0 := by
  simp [dot, q0]

theorem unit_mass {R : Type} [CommRing R] (g : R → R) (hg : g 0 = 1)
    (β : R) (x y : V) : mass g β x y = 1 := by
  unfold mass
  rw [flat_logits, Ring.intCast_zero, Semiring.mul_zero, hg]

theorem uniform_row {R : Type} [CommRing R] (g : R → R) (hg : g 0 = 1)
    (β : R) (x : V) (ys : List V) :
    ys.foldr (fun y a => mass g β x y + a) 0 = @Nat.cast R Semiring.natCast ys.length := by
  induction ys with
  | nil => exact (Semiring.natCast_zero).symm
  | cons y ys ih =>
    rw [List.foldr_cons, unit_mass g hg, ih, List.length_cons, Semiring.natCast_succ,
      AddCommMonoid.add_comm]

/-- Normalized mass on a nonempty row. This includes any temperature and any g with g(0)=1. -/
theorem normalized_mass {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (g : R → R) (hg : g 0 = 1) (β : R)
    (x y : V) (ys : List V) (h : 0 < ys.length) :
    let z := ys.foldr (fun v a => mass g β x v + a) 0
    0 < z ∧ mass g β x y / z = 1 / @Nat.cast R Semiring.natCast ys.length := by
  dsimp only
  rw [uniform_row g hg, unit_mass g hg]
  exact ⟨OrderedRing.pos_natCast_of_pos _ h,rfl⟩

theorem first_formula (w : List Bool) : first w = (max 0 (-bal w), bal w) := by
  have he : (fun b => dot v0 (emb b)) = (fun b => if b then (1 : Int) else -1) := by
    funext b
    cases b <;> decide
  unfold first
  rw [he]
  change ff f1 (plus _ (mulV (bal w) o1)) = _
  cases w.getLast?.getD false <;>
    simp [ff, f1, plus, mulV, dot, emb, o1] <;> omega

private theorem fractions (l : List V) (h : ∀ x ∈ l, 0 ≤ x.1 ∧ 0 < x.2) :
    let t := l.foldr fracAdd (0,1)
    0 ≤ t.1 ∧ 0 < t.2 ∧ (t.1 = 0 ↔ ∀ x ∈ l, x.1 = 0) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hd⟩ := h x (by simp)
    obtain ⟨hy, he, hz⟩ := ih fun y hy => h y (by simp [hy])
    have hxy := Int.mul_nonneg hx (Int.le_of_lt he)
    have hyx := Int.mul_nonneg hy (Int.le_of_lt hd)
    refine ⟨Int.add_nonneg hxy hyx, Int.mul_pos hd he, ?_⟩
    simp only [List.foldr_cons, fracAdd, List.forall_mem_cons, ← hz]
    constructor
    · intro ha
      have hm : x.1 * (l.foldr fracAdd (0,1)).2 = 0 := by omega
      have hn : (l.foldr fracAdd (0,1)).1 * x.2 = 0 := by omega
      rw [Int.mul_eq_zero] at hm hn
      omega
    · rintro ⟨h1,h2⟩
      simp [h1,h2]

private theorem prefix_formula (w : List Bool) (j : Nat) :
    (atPrefix w j).1 = max 0 (-bal (w.take (j+1))) := by
  simp [atPrefix, first_formula, dot, v0]

theorem sum_formula (w : List Bool) :
    0 ≤ (total w).1 ∧ 0 < (total w).2 ∧
    ((total w).1 = 0 ↔ ∀ j : Nat, 0 ≤ bal (w.take j)) := by
  have hs := fractions ((List.range w.length).map (atPrefix w)) (by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    rw [prefix_formula]
    change _ ∧ 0 < (↑(j+1) : Int)
    omega)
  refine ⟨hs.1, hs.2.1, hs.2.2.trans ?_⟩
  simp only [List.forall_mem_map, List.mem_range, prefix_formula]
  constructor
  · intro h j
    cases j with
    | zero => simp [bal]
    | succ j =>
      by_cases hj : j < w.length
      · have := h j hj
        omega
      · rw [List.take_of_length_le (by omega)]
        cases hw : w.length with
        | zero => simp [List.length_eq_zero_iff.mp hw, bal]
        | succ n =>
          have ht := h n (by omega)
          rw [List.take_of_length_le (by omega)] at ht
          omega
  · intro h i _
    have := h (i+1)
    omega

theorem dyck_exact (w : List Bool) (hw : 1 ≤ w.length) :
    0 < (dyckRun w).2 ∧ 0 ≤ (dyckRun w).1 ∧ ((dyckRun w).1 = 0 ↔ Dyck w) := by
  obtain ⟨ht,hd,hz⟩ := sum_formula w
  refine ⟨Int.mul_pos (by omega) hd, ?_⟩
  simp [dyckRun, first_formula, dot, ff, rd, f2, mulV, plus, o2, Dyck, ← hz]
  have hp := Int.mul_nonneg (Int.le_of_lt hd) (show 0 ≤ max 0 (-bal w) by omega)
  constructor
  · omega
  · constructor
    · intro h
      have ht0 : (total w).1 = 0 := by omega
      have hb := hz.mp ht0 w.length
      rw [List.take_length] at hb
      by_cases hpos : 0 < bal w
      · have := Int.mul_pos hd hpos
        omega
      · omega
    · rintro ⟨h,ht0⟩
      simp [h,ht0]
end CertifiedIWSP

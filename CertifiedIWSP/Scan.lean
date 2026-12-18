module
public import CertifiedIWSP.Precision
public section
namespace CertifiedIWSP

private theorem normalized (a k : Nat) (ha : 0 < a) (hb : a < 2^k) (hk : k ≤ 24) :
    ∃ m e : Nat, e ≤ 24 ∧ 2^23 ≤ m ∧ m < 2^24 ∧ a * 2^23 = m * 2^e := by
  induction k with
  | zero => simp at hb; omega
  | succ k ih =>
    by_cases h : a < 2^k
    · exact ih h (by omega)
    have low := Nat.mul_le_mul_right (2^(23-k)) (Nat.le_of_not_lt h)
    have high := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos (23-k))
    rw [← Nat.pow_add, show k + (23-k) = 23 by omega] at low
    rw [← Nat.pow_add, show k+1 + (23-k) = 24 by omega] at high
    refine ⟨a * 2^(23-k), k, by omega, low, high, ?_⟩
    rw [Nat.mul_assoc, ← Nat.pow_add, show 23-k+k = 23 by omega]

theorem exact_integers (z : Int) (h : z.natAbs ≤ 2^24) : Integral32 z := by
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  by_cases hmax : z.natAbs < 2^24
  · exact normalized z.natAbs 24 (by omega) hmax (by decide)
  · have he : z.natAbs = 2^24 := by omega
    rw [he]
    exact ⟨2^23,24,by decide⟩

theorem balance_bound (w : List Bool) : (bal w).natAbs ≤ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [bal] at * <;> omega

private theorem snoc_safe (w : List Bool) (b : Bool) :
    (∀ i, 0 ≤ bal ((w ++ [b]).take i)) ↔ (∀ i, 0 ≤ bal (w.take i)) ∧ 0 ≤ bal (w ++ [b]) := by
  constructor
  · intro h
    refine ⟨?_, by simpa only [List.take_length] using h (w ++ [b]).length⟩
    intro i
    by_cases hi : i ≤ w.length
    · simpa only [List.take_append_of_le_length hi] using h i
    · rw [List.take_of_length_le (by omega)]
      simpa using h w.length
  · rintro ⟨h,hb⟩ i
    by_cases hi : i ≤ w.length
    · rw [List.take_append_of_le_length hi]
      exact h i
    · rw [List.take_of_length_le (by simp; omega)]
      exact hb

theorem scan_spec (r : Int → Int) (hr : ∀ z, Integral32 z → r z = z)
    (w : List Bool) (hw : w.length ≤ 2^24) :
    (scan r w).1 = bal w ∧ ((scan r w).2 = true ↔ ∀ i, 0 ≤ bal (w.take i)) := by
  suffices ∀ p : List Bool, p.reverse.length ≤ 2^24 →
      (scan r p.reverse).1 = bal p.reverse ∧
      ((scan r p.reverse).2 = true ↔ ∀ i, 0 ≤ bal (p.reverse.take i)) by
    simpa using this w.reverse (by simpa)
  intro p
  induction p with
  | nil => simp [scan,bal]
  | cons b p ih =>
    rw [List.reverse_cons]
    intro hl
    obtain ⟨he,hs⟩ := ih (by simp at hl ⊢; omega)
    have hb := hr _ (exact_integers _ (Nat.le_trans (balance_bound (p.reverse ++ [b])) hl))
    have step : bal (p.reverse ++ [b]) = bal p.reverse + if b then 1 else -1 := by simp [bal]
    rw [snoc_safe]
    unfold scan at he hs ⊢
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,he,← step,hb,
      Bool.and_eq_true,decide_eq_true_eq,hs,true_and]

theorem scan_decision (r : Int → Int) (hr : ∀ z, Integral32 z → r z = z)
    (w : List Bool) (hw : 1 ≤ w.length) (hu : w.length ≤ 2^24) :
    ((scan r w).1 = 0 ∧ (scan r w).2 = true) ↔ (dyckRun w).1 = 0 := by
  obtain ⟨h1,h2⟩ := scan_spec r hr w hu
  rw [h1,h2,(dyck_exact w hw).2.2]
  rfl
end CertifiedIWSP

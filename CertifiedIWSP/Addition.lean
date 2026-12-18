module
public import CertifiedIWSP.Model
public section
namespace CertifiedIWSP
open Std

private theorem snoc {C : List Col → Prop} (nil : C [])
    (step : ∀ h x, C h → C (h ++ [x])) (h : List Col) : C h := by
  suffices ∀ l : List Col, C l.reverse by simpa using this h.reverse
  intro l
  induction l with
  | nil => exact nil
  | cons x xs ih => rw [List.reverse_cons]; exact step _ _ ih

theorem pick_next {R : Type} [LE R] [DecidableLE R] (s : Tok → R) (h : List Col) (x : Col) :
    pick s (h ++ [x]) = if s (pick s h) ≤ s (some x) then some x else pick s h := by
  unfold pick
  rw [List.foldl_append]
  rfl

theorem rightmost_max {R : Type} [LE R] [DecidableLE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] (s : Tok → R) (h : List Col) : Rightmost s h (pick s h) := by
  induction h using snoc with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | step h x ih =>
    obtain ⟨l,r,he,hl,hr⟩ := ih
    rw [pick_next]
    split
    next hle =>
      refine ⟨none :: h.map some, [], by simp, ?_, by simp⟩
      rw [he]
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact Std.le_trans (hl t ht) hle
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact hle
        · exact Std.le_trans (Std.le_of_lt (hr t ht)) hle
    next hgt =>
      refine ⟨l, r ++ [some x], ?_, hl, ?_⟩
      · rw [List.map_append, ← List.cons_append, he, List.append_assoc]
        rfl
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hr t ht
        · rw [List.mem_singleton.mp ht]
          exact Std.not_le.mp hgt

private def stop (t : Tok) := t = none ∨ t = some Z ∨ t = some G
private theorem stop_step (x y : Col) (t : Tok) (ht : stop t) :
    let r := if score x t ≤ score x (some y) then some y else t
    stop r ∧ val r = ↑((count y + (val t).toNat) / 2) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨u,v⟩ := y
  rcases ht with rfl | rfl | rfl <;> cases a <;> cases b <;> cases u <;> cases v <;>
    simp only [stop] <;> decide +kernel

theorem carry_next (h : List Col) (x : Col) :
    carry (h ++ [x]) = (count x + carry h) / 2 := by
  simp [carry, List.foldl_append]

private theorem invariant (h : List Col) (x : Col) :
    stop (pick (score x) h) ∧ val (pick (score x) h) = ↑(carry h) := by
  induction h using snoc with
  | nil => exact ⟨Or.inl rfl, rfl⟩
  | step h y ih =>
    have hi := stop_step x y _ ih.1
    rw [ih.2, Int.toNat_natCast] at hi
    rw [pick_next, carry_next]
    exact hi

theorem carry_exact (h : List Col) (x : Col) :
    val (pick (score x) h) = ↑(carry h) ∧ carry h ≤ 1 := by
  obtain ⟨ht,he⟩ := invariant h x
  refine ⟨he, ?_⟩
  rcases ht with ht | ht | ht <;> rw [ht] at he
  · change (0:Int) = ↑(carry h) at he
    omega
  · change (0:Int) = ↑(carry h) at he
    omega
  · change (1:Int) = ↑(carry h) at he
    omega

private theorem read_formula (x : Col) (t : Tok) :
    readBit x t = ↑((count x + (val t).toNat) % 2) := by
  obtain ⟨a,b⟩ := x
  rcases t with _ | ⟨u,v⟩
  · cases a <;> cases b <;> decide +kernel
  · cases a <;> cases b <;> cases u <;> cases v <;> decide +kernel

theorem adder_bit (h : List Col) (x : Col) : emit h x = ↑(target h x) := by
  rw [emit, read_formula, (carry_exact h x).1, Int.toNat_natCast, target]

theorem bounded_trace (x : Col) (t : Tok) :
    (trace x t).all (fun n => decide (-3 ≤ n ∧ n ≤ 3)) = true := by
  obtain ⟨a,b⟩ := x
  rcases t with _ | ⟨u,v⟩
  · cases a <;> cases b <;> decide +kernel
  · cases a <;> cases b <;> cases u <;> cases v <;> decide +kernel

theorem add_columns (h xs : List Col) :
    number (outputs h xs) = number (xs.map fun x => x.1.toNat) +
      number (xs.map fun x => x.2.toNat) + carry h := by
  induction xs generalizing h with
  | nil =>
    have hb := (carry_exact h Z).2
    simp [outputs, number, adder_bit, target, count, Z]
    omega
  | cons x xs ih =>
    simp only [outputs, number, List.map_cons, adder_bit, Int.toNat_natCast, ih, carry_next,
      target, count]
    omega

private theorem digit (a : Nat) : (decide (a%2=1)).toNat = a%2 := by
  rcases Nat.mod_two_eq_zero_or_one a with h|h <;> simp [h]

theorem digits_spec (L A B : Nat) (ha : A < 2^L) (hb : B < 2^L) :
    (digits L A B).length = L ∧ number ((digits L A B).map fun x => x.1.toNat) = A ∧
    number ((digits L A B).map fun x => x.2.toNat) = B := by
  induction L generalizing A B with
  | zero =>
    simp only [Nat.pow_zero] at ha hb
    simp [digits, number, show A = 0 by omega, show B = 0 by omega]
  | succ n ih =>
    rw [Nat.pow_succ] at ha hb
    obtain ⟨hl,h₁,h₂⟩ := ih (A/2) (B/2) (by omega) (by omega)
    simp only [digits, List.length_cons, hl, List.map_cons, number, digit, h₁, h₂]
    exact ⟨trivial,Nat.mod_add_div A 2,Nat.mod_add_div B 2⟩

theorem output_spec (h xs : List Col) :
    (outputs h xs).length = xs.length+1 ∧ ∀ b ∈ outputs h xs, b < 2 := by
  induction xs generalizing h with
  | nil =>
    simp [outputs, adder_bit, target]
    <;> omega
  | cons x xs ih =>
    obtain ⟨hl,hb⟩ := ih (h ++ [x])
    simp [outputs, adder_bit, target, hl]
    exact ⟨by omega,hb⟩

theorem adder_exact (L A B : Nat) (ha : A < 2^L) (hb : B < 2^L) :
    (digits L A B).length = L ∧ (outputs [] (digits L A B)).length = L+1 ∧
    (∀ b ∈ outputs [] (digits L A B), b < 2) ∧ number (outputs [] (digits L A B)) = A+B := by
  obtain ⟨hl,h₁,h₂⟩ := digits_spec L A B ha hb
  obtain ⟨ho,he⟩ := output_spec [] (digits L A B)
  rw [add_columns, h₁, h₂, ho, hl]
  exact ⟨rfl,rfl,he,rfl⟩
end CertifiedIWSP

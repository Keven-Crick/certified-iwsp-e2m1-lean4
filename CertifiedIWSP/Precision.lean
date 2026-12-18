module
public import CertifiedIWSP.Tight
public section
namespace CertifiedIWSP

theorem dyck_nondyadic : (first [true,true,false]).2 = 1 ∧
    ∀ (m : Int) (k : Nat), 3*m ≠ (2:Int)^k := by
  refine ⟨by decide +kernel, ?_⟩
  intro m k
  induction k generalizing m with
  | zero => rw [Int.pow_zero]; omega
  | succ k ih =>
    rw [Int.pow_succ]
    intro h
    exact ih (m/2) (by omega)

private theorem small (n : Int) (h : -3 ≤ n ∧ n ≤ 3) : Small32 n := by
  have cases7 : n = -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr ⟨-12582912,1,by decide⟩
  · exact Or.inr ⟨-8388608,1,by decide⟩
  · exact Or.inr ⟨-8388608,0,by decide⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨8388608,0,by decide⟩
  · exact Or.inr ⟨8388608,1,by decide⟩
  · exact Or.inr ⟨12582912,1,by decide⟩

theorem trace_binary32 (x : Col) (t : Tok) : ∀ n ∈ trace x t, Small32 n := by
  intro n hn
  exact small n (of_decide_eq_true (List.all_eq_true.mp (bounded_trace x t) n hn))

theorem rounded_pair (r : Int → Int) (hr : ∀ n, Small32 n → r n = n) (x : Col) (t : Tok) :
    rounded r x t = (score x t, readBit x t) := by
  have hf (n : Int) (hn : -3 ≤ n ∧ n ≤ 3) : r n = n := hr n (small n hn)
  have h₀ := hf 0 (by decide)
  have h₁ := hf 1 (by decide)
  have h₂ := hf 2 (by decide)
  have h₃ := hf 3 (by decide)
  have h₄ := hf (-1) (by decide)
  have h₅ := hf (-2) (by decide)
  obtain ⟨a,b⟩ := x
  rcases t with _ | ⟨u,v⟩
  · cases a <;> cases b <;>
      simp [rounded,Int.max_def,embed,aq,ak,av,ao,a1,a2,ar,h₀,h₁,h₂,h₄,h₅] <;> decide +kernel
  · cases a <;> cases b <;> cases u <;> cases v <;>
      simp [rounded,Int.max_def,embed,aq,ak,av,ao,a1,a2,ar,h₀,h₁,h₂,h₃,h₄,h₅] <;> decide +kernel

theorem rounded_exact (r : Int → Int) (hr : ∀ n, Small32 n → r n = n)
    (h : List Col) (x : Col) :
    (rounded r x (pick (fun t => (rounded r x t).1) h)).2 = ↑(target h x) := by
  simp only [rounded_pair r hr]
  exact adder_bit h x

private def pad : Nat → List Bool
  | 0 => []
  | n+1 => true :: false :: pad n

private theorem prepend (w : List Bool) : Dyck (true :: false :: w) ↔ Dyck w := by
  have hb (l : List Bool) : bal (true :: false :: l) = bal l := by
    simp [bal]
    <;> omega
  unfold Dyck
  rw [hb]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h i
    rw [← hb]
    exact h (i+2)
  · intro h i
    match i with
    | 0 | 1 => simp [bal]
    | n+2 => rw [List.take_succ_cons,List.take_succ_cons,hb]; exact h n

private theorem padding (n : Nat) (w : List Bool) : Dyck (pad n ++ w) ↔ Dyck w := by
  induction n with
  | zero => simp [pad]
  | succ n ih => simp [pad,prepend,ih]

/-- An arbitrarily large common prefix and suffix can hide an adjacent swap. -/
theorem interior_collision (k : Nat) :
    ∃ p : List Bool, k ≤ p.length ∧ Dyck (p ++ [true,false] ++ p) ∧
      ¬ Dyck (p ++ [false,true] ++ p) := by
  have hl : (pad k).length = 2*k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [pad,ih]; omega
  refine ⟨pad k, by omega, ?_, ?_⟩
  · rw [List.append_assoc,padding]
    exact (prepend _).mpr (by simpa using (padding k []).mpr (by simp [Dyck,bal]))
  · rw [List.append_assoc,padding]
    intro h
    have hb := h.2 1
    simp [bal] at hb
end CertifiedIWSP

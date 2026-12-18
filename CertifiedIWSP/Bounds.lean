module
public import CertifiedIWSP.Addition
public section
namespace CertifiedIWSP
open Std Lean.Grind

/-- A one-layer final query cannot inspect the order of the earlier multiset. -/
theorem dyck1_depth_lower_bound : ¬ Shallow Dyck := by
  rintro ⟨X,Y,e,H,A,post,inv,eval⟩
  have perm : List.Perm [true,true,false] [false,true,true] :=
    (List.Perm.cons true (List.Perm.swap false true [])).trans (List.Perm.swap false true [true])
  have eq : (fun i => A i (e false) ([true,true,false].map e)) =
            (fun i => A i (e false) ([false,true,true].map e)) := by
    funext i
    exact inv _ _ _ _ (perm.map e)
  have good : Dyck ([true,true,false] ++ [false]) := by
    refine ⟨by decide, ?_⟩
    intro j
    match j with
    | 0 | 1 | 2 | 3 => decide
    | n+4 => rw [List.take_of_length_le (by simp)]; decide
  have ok := (eval _ _).mp good
  rw [eq] at ok
  have bad := ((eval [false,true,true] false).mpr ok).2 1
  exact (show ¬ 0 ≤ bal (([false,true,true] ++ [false]).take 1) by decide) bad

/-- Coordinate sums include the softmax normalizer and each weighted value sum.
    The final token's own contribution can be added by postprocessing. -/
theorem sum_heads_impossible {R X I : Type} [CommRing R] {H : Nat} (e : Bool → X)
    (term : Fin H → X → X → I → R) (post : X → (Fin H → I → R) → Prop) :
    ¬ (∀ p x, Dyck (p ++ [x]) ↔ post (e x) (fun h i =>
      (p.map e).foldr (fun y a => term h (e x) y i + a) 0)) := by
  intro hit
  apply dyck1_depth_lower_bound
  refine ⟨X,I → R,e,H,fun h q l i => l.foldr (fun y a => term h q y i + a) 0,post,?_,hit⟩
  intro j q l r hp
  funext i
  apply hp.foldr_eq'
  intro x _ y _ z
  grind

/-- An order-sensitive selector among maximizers can encode the decision itself. -/
theorem unrestricted_tie (p : List Bool) (x : Bool) :
    tie (p ++ [x]) ∈ p ++ [x] ∧
    (tie (p ++ [x]) = true ∧ x = false ↔ Dyck (p ++ [x])) := by
  have chk (w : List Bool) :
      (bal w = 0 ∧ (List.range w.length).all (fun i => decide (0 ≤ bal (w.take i))) = true)
        ↔ Dyck w := by
    simp only [Dyck,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    refine and_congr_right fun hz => ⟨?_,fun h i _ => h i⟩
    intro h i
    by_cases hi : i < w.length
    · exact h i hi
    · rw [List.take_of_length_le (by omega),hz]; exact Int.le_refl _
  unfold tie
  split
  next h =>
    replace h := (chk _).mp h
    have hx : x = false := by
      cases x with
      | false => rfl
      | true =>
        have hb := h.1
        have hp := h.2 p.length
        rw [List.take_left] at hp
        simp [bal] at hb hp
        omega
    have hm : true ∈ p ++ [x] := by
      generalize hw : p ++ [x] = w at h ⊢
      cases w with
      | nil => simp at hw
      | cons b bs =>
        cases b with
        | true => simp
        | false => exact False.elim ((show ¬ 0 ≤ bal ((false :: bs).take 1) by
            simp [bal]) (h.2 1))
    exact ⟨hm, fun _ => h, fun _ => ⟨rfl,hx⟩⟩
  next h =>
    have hh := mt (chk _).mpr h
    cases x <;> simp [List.getLast?_append, hh]

private theorem no_channel {X Y : Type} (e : Nat → Col → X)
    (bs : List (Block 0 X Y)) (h k : List Col) (x : Col) (hk : h.length = k.length) :
    stack e bs h x = stack e bs k x := by
  unfold stack
  rw [hk]
  have he : (fun u (b : Block 0 X Y) => b.1 k.length u (b.2 h x)) =
            (fun u (b : Block 0 X Y) => b.1 k.length u (b.2 k x)) := by
    funext u b
    apply congrArg (b.1 k.length u)
    funext i
    exact Fin.elim0 i
  rw [he]

theorem depth_heads_lower_bound {H : Nat} {X Y : Type} (e : Nat → Col → X)
    (bs : List (Block H X Y)) (post : X → Prop)
    (ok : CarryExact fun h => post (stack e bs h Z)) :
    1 ≤ bs.length ∧ 1 ≤ H := by
  have sep : stack e bs [G] Z ≠ stack e bs [Z] Z := by
    intro he
    have h := (ok [G] (by decide)).mpr (by decide)
    change post (stack e bs [G] Z) at h
    rw [he] at h
    exact (show carry [Z] ≠ 1 by decide) ((ok [Z] (by decide)).mp h)
  constructor
  · cases bs with
    | nil => exact False.elim (sep rfl)
    | cons => simp
  · cases H with
    | zero => exact False.elim (sep (no_channel e bs [G] [Z] Z rfl))
    | succ => omega

section Ordered
variable {R : Type} [LE R] [DecidableLE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]

/-- Two unequal outputs on the two orders force both resets to tie above or at BOS. -/
private theorem order_pair (s : Tok → R) (sep : pick s [G,Z] ≠ pick s [Z,G]) :
    s (some G) = s (some Z) ∧ s none ≤ s (some G) ∧
    pick s [G,Z] = some Z ∧ pick s [Z,G] = some G := by
  simp only [pick, List.foldl_cons, List.foldl_nil] at *
  grind

theorem six_witnesses (s : Tok → R) (post : Tok → Prop)
    (ok : CarryExact fun h => post (pick s h)) :
    s (some G) = s (some Z) ∧ s (some P) < s (some Z) ∧ post (some G) ∧ ¬ post (some Z) := by
  have sep (l r : List Col) (hl : l ≠ []) (hr : r ≠ []) (h1 : carry l = 1) (h0 : carry r ≠ 1) :
      pick s r ≠ pick s l := by
    intro he
    have ht := (ok l hl).mpr h1
    change post (pick s l) at ht
    rw [← he] at ht
    exact h0 ((ok r hr).mp ht)
  obtain ⟨eq,hb,_,_⟩ := order_pair s (sep [Z,G] [G,Z] (by decide) (by decide) (by decide) (by decide))
  have hz : pick s [Z] = some Z := by
    have h : s none ≤ s (some Z) := eq ▸ hb
    simp [pick,h]
  have hg : pick s [G] = some G := by simp [pick,hb]
  refine ⟨eq, ?_, ?_, ?_⟩
  · apply Std.not_le.mp
    intro h
    have hn := sep [G,P] [Z,P] (by decide) (by decide) (by decide) (by decide)
    apply hn
    change pick s ([Z] ++ [P]) = pick s ([G] ++ [P])
    rw [pick_next, pick_next, hz, hg, eq, ite_eq_left h, ite_eq_left h]
  · rw [← hg]
    exact (ok [G] (by decide)).mpr (by decide)
  · rw [← hz]
    exact fun h => (show carry [Z] ≠ 1 by decide) ((ok [Z] (by decide)).mp h)


variable [CommRing R] [OrderedRing R]

omit [LE R] [DecidableLE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem key_affine (rows : List (R × (Fin 1 → R) × R)) :
    ∃ a b : R, ∀ z, keyScore rows z = a * z 0 + b := by
  induction rows with
  | nil => exact ⟨0,0,fun z => by simp [keyScore, Semiring.zero_mul, AddCommMonoid.zero_add]⟩
  | cons r rs ih =>
    obtain ⟨a,b,he⟩ := ih
    refine ⟨r.1 * r.2.1 0 + a, r.1 * r.2.2 + b, ?_⟩
    intro z
    change r.1 * ((r.2.1 0 * z 0 + 0) + r.2.2) + keyScore rs z = _
    rw [he]
    grind

omit [DecidableLE R] in
private theorem inject_slope {a x y : R} (ha : a ≠ 0) (he : a*x = a*y) : x = y := by
  have step (u v : R) (hlt : u < v) (h : a*u = a*v) : False := by
    rcases Std.lt_trichotomy a 0 with hneg|hz|hpos
    · exact (Std.ne_of_lt (OrderedRing.mul_lt_mul_of_neg_left hlt hneg)) h.symm
    · exact ha hz
    · exact (Std.ne_of_lt (OrderedRing.mul_lt_mul_of_pos_left hlt hpos)) h
  rcases Std.lt_trichotomy x y with h|h|h
  · exact False.elim (step _ _ h he)
  · exact h
  · exact False.elim (step _ _ h he.symm)

/-- No assumptions at all on the value map plus downstream pointwise computation. -/
theorem d_model_lower_bound {d : Nat} (e : Tok → Fin d → R)
    (rows : List (R × (Fin d → R) × R)) (post : (Fin d → R) → Prop)
    (ok : CarryExact fun h => post (e (pick (fun t => keyScore rows (e t)) h))) :
    2 ≤ d := by
  obtain ⟨he,hl,hg,hz⟩ := six_witnesses (fun t => keyScore rows (e t)) (fun t => post (e t)) ok
  have sep : e (some G) ≠ e (some Z) := fun h => hz (h ▸ (show post (e (some G)) from hg))
  cases d with
  | zero => exact False.elim (sep (funext fun i => Fin.elim0 i))
  | succ d =>
    cases d with
    | succ => omega
    | zero =>
      obtain ⟨a,b,ha⟩ := key_affine rows
      simp only [ha] at he hl
      have hn : a ≠ 0 := by
        intro h
        rw [h, Semiring.zero_mul, Semiring.zero_mul] at hl
        exact Std.lt_irrefl hl
      have hm : a * e (some G) 0 = a * e (some Z) 0 := by grind
      apply False.elim
      apply sep
      funext i
      rw [show i = 0 by omega]
      exact inject_slope hn hm

omit [DecidableLE R] in
/-- A threshold class cannot switch in opposite directions under the same change of value. -/
private theorem xor_obstruction (weak : Bool) (u v a b : R) (h1 : positive weak (u + a))
    (h2 : ¬ positive weak (u + b)) (h3 : ¬ positive weak (v + a))
    (h4 : positive weak (v + b)) : False := by
  cases weak <;> simp [positive] at * <;> grind

theorem d_ff_lower_bound {f : Nat} (weak : Bool) (scores : Col → Tok → R)
    (own : Col → R) (past : Tok → R) (extra : Col → Tok → Fin f → R)
    (ok : ∀ h x, classify weak scores own past extra h x ↔ target h x = 1) : 1 ≤ f := by
  cases f with
  | succ => omega
  | zero =>
    simp only [classify, List.finRange_zero, List.foldr_nil, Semiring.add_zero] at ok
    have z1 := (ok [Z,G] Z).mpr (by decide)
    have z0 := mt (ok [G,Z] Z).mp (by decide)
    have p0 := mt (ok [Z,G] P).mp (by decide)
    have p1 := (ok [G,Z] P).mpr (by decide)
    obtain ⟨_,_,zz,zg⟩ := order_pair (scores Z) (by
      intro h
      rw [h] at z0
      exact z0 z1)
    obtain ⟨_,_,pz,pg⟩ := order_pair (scores P) (by
      intro h
      rw [h] at p1
      exact p0 p1)
    rw [zg] at z1
    rw [zz] at z0
    rw [pg] at p0
    rw [pz] at p1
    exact False.elim (xor_obstruction weak (own Z) (own P) (past (some G)) (past (some Z))
      z1 z0 p0 p1)
end Ordered
end CertifiedIWSP

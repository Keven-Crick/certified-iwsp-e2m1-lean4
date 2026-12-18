module
public import Init
@[expose] public section
namespace CertifiedIWSP
open Std Lean.Grind

/-- Residual coordinates or a row of two integral coefficients. -/
abbrev V := Int × Int
def dot (u v : V) := u.1 * v.1 + u.2 * v.2
def plus (u v : V) : V := (u.1 + v.1, u.2 + v.2)
def mulV (k : Int) (v : V) : V := (k * v.1, k * v.2)
def flat (u : V) := [u.1, u.2]
/-- A list of (input row, output column) pairs, all evaluated at the same input. -/
def ff (units : List (V × V)) (x : V) : V :=
  units.foldr (fun u y => plus y (mulV (max 0 (dot u.1 x)) u.2)) x
/-- The two E2M1 parameter tables use twice-value integer codes. -/
def pack (ws : List Int) := ws.map (2 * ·)
def e2m1 : List Int := [0,1,-1,2,-2,3,-3,4,-4,6,-6,8,-8,12,-12]
/-- Counts stored slots and nonzeros, checks both alphabets and exact integer decoding. -/
def audit (ws alphabet : List Int) (n k : Nat) : Prop :=
  ws.length = n ∧ (ws.filter (· != 0)).length = k ∧ ws.all (alphabet.contains ·) = true ∧
  (pack ws).all (e2m1.contains ·) = true ∧ (pack ws).map (· / 2) = ws

/-- True opens a pair. Balance is a signed count, independent of the circuit. -/
def bal (w : List Bool) := (w.map fun x => if x then (1:Int) else -1).sum
def Dyck (w : List Bool) : Prop := bal w = 0 ∧ ∀ i : Nat, 0 ≤ bal (w.take i)
/-- Two embeddings followed by the shared Q,K,V rows and the distinct output columns. -/
def emb (b : Bool) : V := if b then (1,0) else (-1,0)
def q0 : V := (0,0)
def k0 : V := (0,0)
def v0 : V := (1,0)
def o1 : V := (0,1)
def o2 : V := (1,0)
/-- Three neurons cancel the input sign and write the rectified negative prefix mean. -/
def f1 : List (V × V) := [((1,0),(-1,0)), ((-1,0),(1,0)), ((0,-1),(1,0))]
/-- One neuron adds the positive final mean to the accumulated error coordinate. -/
def f2 : List (V × V) := [((0,1),(1,0))]
def rd : V := (1,0)
def neurons (us : List (V × V)) := us.flatMap fun u => flat u.1 ++ flat u.2
def headRows (o : V) := [q0,k0,v0,o].flatMap flat
def dyckWeights := flat (emb true) ++ flat (emb false) ++ headRows o1 ++ neurons f1 ++
  headRows o2 ++ neurons f2 ++ flat rd
/-- Unnormalized row mass after any score transform, including exp. -/
def mass {R : Type} [CommRing R] (g : R → R) (β : R) (x y : V) :=
  g (β * @Int.cast R Ring.intCast (dot q0 x * dot k0 y))
/-- Layer one numerator on a nonempty prefix, denominator its length. -/
def first (w : List Bool) := ff f1 (plus (mulV w.length (emb (w.getLast?.getD false)))
  (mulV (w.map (fun b => dot v0 (emb b))).sum o1))
/-- Cross-multiplied addition of numerator/denominator pairs. -/
def fracAdd (x y : V) : V := (x.1 * y.2 + y.1 * x.2, x.2 * y.2)
def atPrefix (w : List Bool) (j : Nat) : V := (dot v0 (first (w.take (j+1))), ↑(j+1))
/-- Sum of the first coordinates of all layer-one states with their own denominators. -/
def total (w : List Bool) := ((List.range w.length).map (atPrefix w)).foldr fracAdd (0,1)
/-- Final numerator and denominator. The L in the second mean also clears the residual. -/
def dyckRun (w : List Bool) : V :=
  (dot rd (ff f2 (plus (mulV (total w).2 (first w)) (mulV (total w).1 o2))),
   ↑w.length * (total w).2)

/-- One column, and the extra distinct symbol none for BOS. -/
abbrev Col := Bool × Bool
abbrev Tok := Option Col
/-- Kill, one representative propagate symbol, and generate. -/
def Z : Col := (false,false)
def P : Col := (false,true)
def G : Col := (true,true)
def alphabet : List Tok := [none, some Z, some P, some (true,false), some G]
def embed : Tok → V
  | none | some (false,false) => (0,0)
  | some (true,true) => (2,1)
  | _ => (1,0)
/-- Query, key and value affine rows, output column, feed-forward maps and readout. -/
def aq : V × Int := ((0,0),1)
def ak : V × Int := ((-1,2),1)
def av : V × Int := ((0,1),0)
def ao : V := (1,0)
def a1 : V × Int := ((1,-2),-1)
def a2 : V × V := ((-2,0),(0,0))
def ar : V := (1,-2)
def row (a : V × Int) := flat a.1 ++ [a.2]
def addWeights := alphabet.flatMap (fun t => flat (embed t)) ++ [aq,ak,av].flatMap row ++
  flat ao ++ row a1 ++ flat a2.1 ++ flat a2.2 ++ flat ar
def affine (a : V × Int) (x : V) := dot a.1 x + a.2
def score (x : Col) (t : Tok) := affine aq (embed (some x)) * affine ak (embed t)
/-- Scan the strictly earlier tokens, replacing the incumbent even on ties. -/
def pick {R : Type} [LE R] [DecidableLE R] (s : Tok → R) (h : List Col) :=
  h.foldl (fun t y => if s t ≤ s (some y) then some y else t) (none : Tok)
/-- An occurrence whose score weakly dominates its left side and strictly dominates its right. -/
def Rightmost {R : Type} [LE R] [LT R] (s : Tok → R) (h : List Col) (j : Tok) : Prop :=
  ∃ l r : List Tok, none :: h.map some = l ++ j :: r ∧
    (∀ t ∈ l, s t ≤ s j) ∧ (∀ t ∈ r, s t < s j)
def val (t : Tok) := affine av (embed t)
/-- Attention residual, followed by one ReLU and the second residual. -/
def res (x : Col) (t : Tok) := plus (embed (some x)) (mulV (val t) ao)
def hidden (x : Col) (t : Tok) := max 0 (affine a1 (res x t))
def finalV (x : Col) (t : Tok) := plus (res x t) (plus (mulV (hidden x t) a2.1) a2.2)
def readBit (x : Col) (t : Tok) := dot ar (finalV x t)
def emit (h : List Col) (x : Col) := readBit x (pick (score x) h)
/-- Coordinates, affine products, dot sums and all layer outputs for one candidate. -/
def terms (a u : V) := [a.1*u.1, a.2*u.2, dot a u]
def trace (x : Col) (t : Tok) :=
  let u := embed (some x)
  let v := embed t
  flat u ++ flat v ++ terms aq.1 u ++ terms ak.1 v ++ terms av.1 v ++
  [affine aq u, affine ak v, score x t, val t] ++ flat (mulV (val t) ao) ++ flat (res x t) ++
  terms a1.1 (res x t) ++ [affine a1 (res x t), hidden x t] ++ flat (mulV (hidden x t) a2.1) ++
  flat (plus (mulV (hidden x t) a2.1) a2.2) ++ flat (finalV x t) ++ terms ar (finalV x t)
/-- Arithmetic specification in little-endian order. -/
def count (x : Col) := x.1.toNat + x.2.toNat
def carry (h : List Col) := h.foldl (fun c x => (count x + c) / 2) 0
def target (h : List Col) (x : Col) := (count x + carry h) % 2
/-- Evaluate every input column and a final zero pad. BOS enters through pick. -/
def outputs (h : List Col) : List Col → List Nat
  | [] => [(emit h Z).toNat]
  | x :: xs => (emit h x).toNat :: outputs (h ++ [x]) xs
/-- Decode a little-endian digit list. -/
def number : List Nat → Nat
  | [] => 0
  | b :: bs => b + 2 * number bs
/-- The LSB-first paired low bits of two natural numbers at a given width. -/
def digits : Nat → Nat → Nat → List Col
  | 0, _, _ => []
  | n+1, a, b => (decide (a%2=1), decide (b%2=1)) :: digits n (a/2) (b/2)

/-- NoPE final query with arbitrary embeddings, heads and postprocessing.
    Each head depends on context only through its multiset. -/
def Shallow (F : List Bool → Prop) : Prop :=
  ∃ (X Y : Type) (e : Bool → X) (H : Nat) (A : Fin H → X → List X → Y)
    (post : X → (Fin H → Y) → Prop),
    (∀ i q l r, List.Perm l r → A i q l = A i q r) ∧
    ∀ p x, F (p ++ [x]) ↔ post (e x) (fun i => A i (e x) (p.map e))
/-- A legal zero-score tie policy may inspect order if unconstrained. -/
def tie (w : List Bool) : Bool :=
  if bal w = 0 ∧ (List.range w.length).all (fun i => decide (0 ≤ bal (w.take i))) = true
  then true else w.getLast?.getD false
/-- A general residual update and H context channels. Channels may see the entire history. -/
abbrev Block (H : Nat) (X Y : Type) :=
  (Nat → X → (Fin H → Y) → X) × (List Col → Col → Fin H → Y)
def stack {H : Nat} {X Y : Type} (e : Nat → Col → X) (bs : List (Block H X Y))
    (h : List Col) (x : Col) :=
  bs.foldl (fun u b => b.1 h.length u (b.2 h x)) (e h.length x)
/-- A fixed arbitrary query dotted with affine key coordinates, one triple per coordinate. -/
def keyScore {R : Type} [CommRing R] {d : Nat} (rows : List (R × (Fin d → R) × R))
    (z : Fin d → R) :=
  rows.foldr (fun r a => r.1 * (((List.finRange d).foldr
    (fun i b => r.2.1 i * z i + b) 0) + r.2.2) + a) 0
/-- Exactness of the carry at the final padded zero, for every nonempty history. -/
def CarryExact (f : List Col → Prop) := ∀ h, h ≠ [] → (f h ↔ carry h = 1)
/-- Strict and inclusive linear thresholds, after absorbing the bias. -/
def positive {R : Type} [CommRing R] [LT R] [LE R] (weak : Bool) (z : R) : Prop :=
  if weak then 0 ≤ z else 0 < z
/-- One head with additive residual, f arbitrary hidden contributions and threshold readout. -/
def classify {R : Type} [CommRing R] [LT R] [LE R] [DecidableLE R] {f : Nat}
    (weak : Bool) (scores : Col → Tok → R) (own : Col → R) (past : Tok → R)
    (extra : Col → Tok → Fin f → R) (h : List Col) (x : Col) :=
  let j := pick (scores x) h
  positive weak (own x + past j + (List.finRange f).foldr (fun i a => extra x j i + a) 0)

/-- Single-layer, single-head envelope with arbitrary value processing and f nonlinear terms.
    A past token is visible only through its selected d-dimensional embedding. -/
def CanAdd (R : Type) [CommRing R] [LT R] [LE R] [DecidableLE R] (d f : Nat) : Prop :=
  ∃ (e : Tok → Fin d → R) (rows : Col → List (R × (Fin d → R) × R))
    (own : Col → R) (past : (Fin d → R) → R) (extra : Col → (Fin d → R) → Fin f → R)
    (weak : Bool), ∀ h x, classify weak (fun y t => keyScore (rows y) (e t)) own
      (fun t => past (e t)) (fun y t => extra y (e t)) h x ↔ target h x = 1
/-- Convert an integral pair into two indexed coordinates for the attainment witness. -/
def vec (u : V) (i : Fin 2) := if i.val = 0 then u.1 else u.2
def unvec (u : Fin 2 → Int) : V := (u 0, u 1)
def actualRows (x : Col) := [(affine aq (embed (some x)),vec ak.1,ak.2)]
def ownTerm (x : Col) := dot ar (embed (some x))
def pastTerm (u : Fin 2 → Int) := dot ar (mulV (affine av (unvec u)) ao)
def reluTerm (x : Col) (u : Fin 2 → Int) (_ : Fin 1) :=
  let z := plus (embed (some x)) (mulV (affine av (unvec u)) ao)
  dot ar (plus (mulV (max 0 (affine a1 z)) a2.1) a2.2)

/-- Zero or a normal binary32 value with exponent 0 or 1 and a signed 24-bit significand. -/
def Small32 (n : Int) : Prop :=
  n = 0 ∨ ∃ (m : Int) (e : Nat), e ≤ 1 ∧ 2^23 ≤ m.natAbs ∧ m.natAbs < 2^24 ∧
    n * 2^23 = m * (2:Int)^e
/-- Operation-by-operation integer rounding model for one candidate, returning score and bit. -/
def rounded (r : Int → Int) (x : Col) (t : Tok) : V :=
  let d := fun (a b : V) => r (r (a.1*b.1) + r (a.2*b.2))
  let aff := fun (a : V × Int) (b : V) => r (d a.1 b + a.2)
  let add := fun (a b : V) => (r (a.1+b.1), r (a.2+b.2))
  let scale := fun (k : Int) (a : V) => (r (k*a.1), r (k*a.2))
  let u := embed (some x)
  let v := embed t
  let z := add u (scale (aff av v) ao)
  let a := r (max 0 (aff a1 z))
  (r (aff aq u * aff ak v), d ar (add z (add (scale a a2.1) a2.2)))

/-- Unsigned significand in the normal binary32 encoding of the absolute value. -/
def Integral32 (z : Int) : Prop :=
  z = 0 ∨ ∃ m e : Nat, e ≤ 24 ∧ 2^23 ≤ m ∧ m < 2^24 ∧ z.natAbs * 2^23 = m * 2^e
/-- Division-free streaming decision with a rounding function on each balance update. -/
def scan (r : Int → Int) (w : List Bool) : Int × Bool :=
  w.foldl (fun s b => let n := r (s.1 + if b then 1 else -1)
                     (n, s.2 && decide (0 ≤ n))) (0,true)
end CertifiedIWSP

import Cost.Amounts
namespace Directed.Serial
abbrev Unary := List Unit
def bars (a : ℕ) : Unary := List.replicate a ()
@[simp] theorem bars_len (a : ℕ) : (bars a).length = a := List.length_replicate

def scan (x : Word) : Unary → Bool × ℕ
 | [] => below x 0
 | _::t => match x with
   | [] => (true,0)
   | _::xs => let z := scan xs t; (z.1,1+z.2)
termination_by t => t.length

theorem scan_eq (x : Word) (t : Unary) : scan x t = below x t.length := by
  induction t generalizing x with
  | nil => rw [scan]; rfl
  | cons u t ih =>
    cases x <;> simp only [scan,List.length_cons,below,ih]

def expand (x : Word) (n : ℕ) : Unary → Word × ℕ
 | [] => (x,0)
 | _::t =>
   let p := expand x n t
   let z := times p.1 n
   (z.1,p.2+z.2)

theorem expand_eq (x : Word) (n : ℕ) (t : Unary) : expand x n t = raise x n t.length := by
  induction t with
  | nil => rfl
  | cons u t ih => simp only [expand,ih,List.length_cons,raise]

def circuit (n : ℕ) (x y : Unary) :=
  let p := expand (unit (n^5)) n y
  let q := scan p.1 x
  (q.1,p.2+q.2)

theorem circuit_eq (n : ℕ) (x y : Unary) :
    circuit n x y = check n x.length y.length := by
  simp only [circuit,check,expand_eq,scan_eq]

/-- Concatenation, charging one token copy per cell tick and one delimiter per cell. -/
def join : List Unary → Unary × ℕ
 | [] => ([],0)
 | x::t =>
   let q := join t
   (x ++ q.1,x.length+1+q.2)

theorem join_spec (l : List Unary) :
    (join l).1.length = (l.map List.length).sum ∧
    (join l).2 = (join l).1.length + l.length := by
  induction l with
  | nil => simp [join]
  | cons a t ih =>
    simp only [join,List.length_append,List.length_cons,List.map_cons,List.sum_cons]
    omega

open Finset Maker Adaptive Difference
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {P : Finset (Pair V)} {U : Finset V} {w : Family V} {B : ℚ} {K n : ℕ}

@[instance_reducible] def indexOrd : LinearOrder (Pair V × V) :=
  LinearOrder.lift' (fun e => [e.1.1,e.1.2,e.2]) (by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩; simp; grind)
def indices (P : Finset (Pair V)) (U : Finset V) := @arrange _ indexOrd (P ×ˢ U)
def wires (P : Finset (Pair V)) (U : Finset V) (x : Pair V → V → ℕ) :=
  (indices P U).map fun e => bars (x e.1 e.2)

theorem lengths (P : Finset (Pair V)) (U : Finset V) (x : Pair V → V → ℕ) :
    (join (wires P U x)).1.length = cells P U x ∧
      (wires P U x).length ≤ Fintype.card V ^ 3 := by
  obtain ⟨nd,eq,len⟩ := @arrangement _ indexOrd (inferInstanceAs (DecidableEq (Pair V × V))) (P ×ˢ U)
  constructor
  · rw [(join_spec _).1,wires,List.map_map,cells,← sum_product (f:=fun e : Pair V × V => x e.1 e.2)]
    rw [← eq,List.sum_toFinset _ nd]
    simp [indices,Function.comp_def]
  simp only [wires,indices,List.length_map,len,card_product]
  rw [show Fintype.card V^3 = Fintype.card V^2 * Fintype.card V by ring]
  exact Nat.mul_le_mul ((card_le_univ P).trans_eq (by simp [Pair,pow_two])) (card_le_univ _)

def booth (n : ℕ) (x y : List Unary) :=
  let a := join x
  let b := join y
  let z := circuit n a.1 b.1
  (z.1,a.2+b.2+z.2)
def cost (n : ℕ) := 2*(n^4+n^3)+gateCost n

omit [DecidableRel G] in
theorem booth_spec {z : Family V} {D : ℚ} (s : Stable G K P U w B)
    (q : Stable G K P U z D) (hk : 0 < K) (h : K ≤ Fintype.card V) :
    let n := Fintype.card V
    let r := booth n (wires P U (table K w)) (wires P U (table K z))
    r.1 = logarithmic n (weight P U w) (weight P U z) ∧ r.2 ≤ cost n := by
  intro n r
  have aux {u : Family V} {c : ℚ} (b : Stable G K P U u c) :
      (join (wires P U (table K u))).2 ≤ n^4 + n^3 := by
    rw [(join_spec _).2,(lengths ..).1]
    exact Nat.add_le_add (count b h).2 (lengths ..).2
  obtain ⟨a,b⟩ := vote_eq s q hk h
  simp only [r,booth,circuit_eq,(lengths ..).1]
  exact ⟨a,Nat.add_le_add ((Nat.add_le_add (aux s) (aux q)).trans_eq (two_mul _).symm) b⟩
end Directed.Serial

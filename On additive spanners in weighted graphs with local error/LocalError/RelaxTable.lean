import LocalError.EdgeTable
namespace LocalError.DP
open SimpleGraph Finset Ordered
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : V}

abbrev Cache (G : SimpleGraph V) (t : V) :=
  List (Σ i : V × ℕ, Option (G.Walk i.1 t))

def fetch (i : V × ℕ) : Cache G t → Option (G.Walk i.1 t)
  | [] => none
  | ⟨a,x⟩::xs => if h : a = i then h ▸ x else fetch i xs

def tab (keys : List (V × ℕ)) (f : (i : V × ℕ) → Option (G.Walk i.1 t)) : Cache G t :=
  keys.map fun i => ⟨i,f i⟩

theorem fetch_tab {keys : List (V × ℕ)} {i : V × ℕ} (hi : i ∈ keys)
    (f : (i : V × ℕ) → Option (G.Walk i.1 t)) : fetch i (tab keys f) = f i := by
  induction keys with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : a = i
    · subst a; simp [tab,fetch]
    · rw [tab,List.map_cons,fetch,dite_eq_right h]
      exact ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h))

def states (vs : List V) (k : ℕ) := vs.product (List.range (k+1))

omit [DecidableEq V] in
theorem in_states {vs : List V} (hv : ∀ x, x ∈ vs) (s : V) {b k : ℕ} (hb : b ≤ k) :
    (s,b) ∈ states vs k := List.mem_product.mpr ⟨hv s,List.mem_range.mpr (Nat.lt_succ_of_le hb)⟩

def toll (H : Finset (Sym2 V)) (s v : V) : ℕ := if s(s,v) ∈ H then 0 else 1

theorem toll_eq {s v : V} {N : Network V} (H : Finset (Sym2 V)) (a : N.G.Adj s v)
    (p : N.G.Walk v t) :
    Network.missing H (.cons a p : N.G.Walk s t) = toll H s v + Network.missing H p := by
  by_cases h : s(s,v) ∈ H <;> simp [Network.missing,toll,h,add_comm]

def extend [DecidableRel G.Adj] (H : Finset (Sym2 V)) (T : Cache G t)
    (s : V) (b : ℕ) (v : V) : Option (G.Walk s t) :=
  if a : G.Adj s v then
    if toll H s v ≤ b then (fetch (v,b-toll H s v) T).map (Walk.cons a) else none
  else none

def options [DecidableRel G.Adj] (H : Finset (Sym2 V)) (vs : List V) (T : Cache G t)
    (s : V) (b : ℕ) := stop G s t ++ vs.filterMap (extend H T s b)

def score {s : V} (w : Sym2 V → ℚ) (p : G.Walk s t) := toLex (price w p,p.length)

structure Stage (G : SimpleGraph V) (t : V) where
  rows : Cache G t
  slots : ℕ

def sweep (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Finset (Sym2 V)) (t : V) (k : ℕ) : ℕ → Stage G t
  | 0 => ⟨tab (states vs k) (fun i => chooseMin (score w) (stop G i.1 t)),0⟩
  | h+1 =>
    let prev := sweep G vs w H t k h
    let rows := tab (states vs k) (fun i =>
      chooseMin (score w) (options H vs prev.rows i.1 i.2))
    ⟨rows,prev.slots + rows.length*vs.length⟩

theorem sweep_charge (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (H : Finset (Sym2 V)) (t : V) (k h : ℕ) :
    (sweep G vs w H t k h).slots = h * (vs.length * (k+1) * vs.length) := by
  induction h with
  | zero => simp [sweep]
  | succ h ih => simp [sweep,ih,tab,states,Nat.succ_mul,List.product, List.length_flatMap]
end LocalError.DP

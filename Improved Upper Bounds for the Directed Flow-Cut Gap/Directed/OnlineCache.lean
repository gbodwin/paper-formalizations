import Directed.OnlineLocal
namespace Directed.Online
open Finset Adaptive Maker
variable {X Y : Type} [BEq X] [LawfulBEq X]

def table (l : List X) (f : X → Y) := l.map fun x => (x,f x)

theorem lookup_table (l : List X) (f : X → Y) (x : X) :
    (table l f).lookup x = if x ∈ l then some (f x) else none := by
  induction l with
  | nil => simp [table]
  | cons y l ih =>
    change List.lookup x ((y,f y)::table l f) = _
    by_cases h : x = y
    · subst y; simp
    simp [List.lookup_cons,h,ih,beq_eq_false_iff_ne.mpr h]

variable {V : Type} [Fintype V] [LinearOrder V]

def cells (P : Finset (Pair V)) (w : Family V) :=
  table ((ordered P).map Subtype.val)
    (fun j => table ((univ : Finset V).sort (· ≤ ·)) (w j))

theorem cells_size (P : Finset (Pair V)) (w : Family V) :
    (cells P w).length = P.card ∧
    ∀ p ∈ cells P w, p.2.length = Fintype.card V := by
  constructor
  · simp only [cells,table,List.length_map,(sorted P).2.2]
  intro p hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
  simp [table]

def cache (P : Finset (Pair V)) (w : Family V) : Family V :=
  let l := cells P w
  fun j => match l.lookup j with
    | none => w j
    | some row => fun i => (row.lookup i).getD 0

theorem cache_eq (P : Finset (Pair V)) (w : Family V) : cache P w = w := by
  funext j i
  simp only [cache,cells,lookup_table]
  split
  · simp [lookup_table]
  rfl

def prepare (G : V → V → Prop) [DecidableRel G] (cmp : ℚ → ℚ → Bool) (P : Finset (Pair V))
    (U : Finset V) (w : Family V) (B : ℚ) :=
  let z := cache P (Maker.next G U B w)
  if cmp (weight P U w) (weight P U z) then (z,4*B) else (w,B)

theorem prepare_eq (G : V → V → Prop) [DecidableRel G] (cmp : ℚ → ℚ → Bool) (P : Finset (Pair V))
    (U : Finset V) (w : Family V) (B : ℚ) :
    prepare G cmp P U w B = update G cmp P U w B := by
  simp only [prepare,cache_eq,update]
end Directed.Online

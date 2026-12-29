import WeightedAdditive.Certificates
open Finset
open scoped Classical
noncomputable section
namespace WA.NearExample
inductive N (m d k : ℕ) where
  | s | t | a | b | l | r
  | v (i : Fin (m+1))
  | x (i : Fin (m+1)) (j : Fin d)
  | c (i : Fin (m+1))
  | e (i : Fin (m+1))
  | g (i : Fin (m+1))
  | h (i : Fin (m+1))
  | sl (j : Fin d)
  | tl (j : Fin d)
  | z (j : Fin k)
deriving Fintype

open N
variable {m d k : ℕ}
local notation "I" => Fin (m+1)
local notation "U" => N m d k
local notation "M" => (m:ℝ)
local notation "W" => ((m:ℝ)+4)

inductive Keep : U → U → Prop where
  | as' : Keep a s
  | bt : Keep b t
  | al : Keep a l
  | br : Keep b r
  | ac (i : I) : Keep a (c i)
  | be (i : I) : Keep b (e i)
  | ls (j : Fin d) : Keep (sl j) s
  | lt (j : Fin d) : Keep (tl j) t
  | xv (i : I) (j : Fin d) : Keep (x i j) (v i)
  | xc (i : I) (j : Fin d) : Keep (x i j) (c i)
  | xe (i : I) (j : Fin d) : Keep (x i j) (e i)
  | hv (i : I) : Keep (h i) (v i)
  | hg (i : I) : Keep (h i) (g i)
  | zg (j : Fin k) (i : I) : Keep (z j) (g i)
  | zl (j : Fin k) : Keep (z j) l
  | zr (j : Fin k) : Keep (z j) r

inductive Lost : U → U → Prop where
  | start : Lost s (v 0)
  | step (i j : I) (eq : i.val + 1 = j.val) : Lost (v i) (v j)
  | stop : Lost (v (Fin.last m)) t

def cost : U → U → ℝ
  | s, v _ | v _, s | v _, t | t, v _ | v _, v _
  | sl _, s | s, sl _ | tl _, t | t, tl _
  | x _ _, v _ | v _, x _ _ => 1
  | a, c i | c i, a => (i.val:ℝ) + 2
  | b, e i | e i, b => M - (i.val:ℝ) + 2
  | _, _ => W

theorem sym (u w : U) : cost u w = cost w u := by cases u <;> cases w <;> rfl

theorem idx (i : I) : (i.val : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ i.isLt

theorem bounds {u w : U} (h : Keep u w ∨ Lost u w) :
    0 < cost u w ∧ cost u w ≤ W := by
  have hm : 0 ≤ M := Nat.cast_nonneg _
  rcases h with h|h
  · cases h <;> simp only [cost]
    case ac i => constructor <;> linarith [idx i, Nat.cast_nonneg (α := ℝ) i.val]
    case be i => constructor <;> linarith [idx i, Nat.cast_nonneg (α := ℝ) i.val]
    all_goals constructor <;> linarith
  · cases h <;> simp only [cost] <;> constructor <;> linarith

def kept (m d k : ℕ) := undirected (@Keep m d k)
def graph (m d k : ℕ) : Graph (N m d k) where
  E := undirected (fun u w => Keep u w ∨ Lost u w)
  w := Sym2.lift ⟨cost,sym⟩
  «W» := (m:ℝ)+4
  nonneg := by positivity
  pos := every_edge fun _ _ h => (bounds h).1
  bound := every_edge fun _ _ h => (bounds h).2

local notation "G" => graph m d k
local notation "H" => kept m d k

theorem subset : H ⊆ (G).E :=
  every_edge fun _ _ h => mem_undirected.mpr (.inl (.inl h))

theorem edge {u w : U} (e : Keep u w) : Can G H u w (cost u w) :=
  let h : s(u,w) ∈ H := mem_undirected.mpr (.inl e)
  Can.edge (subset h) h

theorem absent {u w : U} (e : Lost u w) :
    s(u,w) ∈ (G).E ∧ s(u,w) ∉ H ∧ cost u w = 1 := by
  refine ⟨mem_undirected.mpr (.inl (.inr e)),?_,?_⟩
  · intro h
    rcases mem_undirected.mp h with h|h <;> cases e <;> cases h
  cases e <;> rfl


end WA.NearExample

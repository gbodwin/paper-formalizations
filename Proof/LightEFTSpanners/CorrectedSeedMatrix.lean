import LightEFTSpanners.CorrectedPriceRepair

/-! Concrete integer matrix for a half-edge query. Coordinate zero
is the homogenizing variable. The remaining columns are all unordered
keys and all ordered endpoint/flow quadruples. -/
namespace LightEFTSpanners.SeedMatrix
open Finset SimpleGraph Flow Raw SeedRounding SeedBudget StrictLP
variable {n : ℕ}

abbrev Col (n : ℕ) := Option (Key n ⊕ (V n × V n × V n × V n))
abbrev Form (n : ℕ) := Col n → ℤ
abbrev Point (n : ℕ) := Col n → ℚ

def pairs (n : ℕ) := (List.finRange n).product (List.finRange n)
def allKeys (n : ℕ) := (pairs n).map fun p => s(p.1,p.2)
def columns (n : ℕ) : List (Col n) :=
  none :: ((allKeys n).map (fun e => some (.inl e)) ++
    (pairs n).flatMap fun p => (pairs n).map fun q => some (.inr (p.1,p.2,q.1,q.2)))

theorem pair_mem (p : V n × V n) : p ∈ pairs n := List.mem_product.mpr ⟨by simp,by simp⟩
theorem key_mem (e : Key n) : e ∈ allKeys n := by
  obtain ⟨a,b⟩ := e
  exact List.mem_map.mpr ⟨(a,b),pair_mem _,rfl⟩
theorem columns_mem (c : Col n) : c ∈ columns n := by
  rcases c with _| (e|⟨a,b,u,v⟩)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,key_mem _,rfl⟩))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(a,b),pair_mem _,List.mem_map.mpr ⟨(u,v),pair_mem _,rfl⟩⟩))

def one (n : ℕ) : Form n := Pi.single none 1
def edge (e : Key n) : Form n := Pi.single (some (.inl e)) 1
def flow (a b u v : V n) : Form n := Pi.single (some (.inr (a,b,u,v))) 1
def avail (F : Finset (Key n)) (e : Key n) := if e ∈ F then one n else edge e
def capacity (G : SimpleGraph (V n)) [DecidableRel G.Adj] (F : Finset (Key n)) (u v : V n) :=
  if G.Adj u v then avail F s(u,v) else 0

def cell (G : SimpleGraph (V n)) [DecidableRel G.Adj] (F : Finset (Key n)) (a b u v : V n) :=
  [0 - (flow a b u v + flow a b v u),capacity G F u v - flow a b u v,one n - flow a b u v]

def balance (k : ℕ) (a b u : V n) : Form n :=
  (∑ v, flow a b u v) - Pi.single none ((k:ℤ) * (point a u - point b u))

def commodity (G : SimpleGraph (V n)) [DecidableRel G.Adj] (k : ℕ)
    (F : Finset (Key n)) (a b : V n) : List (Form n) :=
  if G.Adj a b then
    if connected G a b k then
      ((pairs n).flatMap fun p => cell G F a b p.1 p.2) ++
      (List.finRange n).map (balance k a b)
    else [avail F s(a,b) - one n]
  else []

def budget (E : Finset (Key n)) (w : Key n → ℕ) (H : ℕ) (F : Finset (Key n)) (T : ℕ) : Form n :=
  Pi.single none ((T:ℤ) - ↑(H*paid w F)) -
    ∑ e ∈ E, if e ∈ F then 0 else ((2:ℤ) * ↑(H*w e)) • edge e

def constraints (G : SimpleGraph (V n)) [DecidableRel G.Adj] (k : ℕ)
    (E : Finset (Key n)) (w : Key n → ℕ) (H : ℕ) (F : Finset (Key n)) (e : Key n) (T : ℕ) :=
  [budget E w H F T,edge e + edge e - one n] ++ (allKeys n).map edge ++
    (pairs n).flatMap fun p => commodity G k F p.1 p.2

def probe (G : SimpleGraph (V n)) [DecidableRel G.Adj] (k : ℕ)
    (E : Finset (Key n)) (w : Key n → ℕ) (H : ℕ) : Probe (Key n) :=
  fun F e T => StrictLP.test (columns n) none (T + 3*(H*paid w E) + 2*k + n + 5)
    (precision E w H) (constraints G k E w H F e T)

def fractions (z : Point n) (e : Key n) := z (some (.inl e))
def shipments (z : Point n) (a b u v : V n) := z (some (.inr (a,b,u,v)))

variable {z : Point n} {G : SimpleGraph (V n)} [DecidableRel G.Adj]
    {F E : Finset (Key n)} {w : Key n → ℕ} {H T k : ℕ}

theorem eval_one (ht : z none = 1) : eval (one n) z = 1 := by simp [one,ht]
@[simp] theorem eval_edge (e : Key n) : eval (edge e) z = fractions z e := by simp [edge,fractions]
@[simp] theorem eval_flow (a b u v : V n) : eval (flow a b u v) z = shipments z a b u v := by
  simp [flow,shipments]
theorem eval_avail (ht : z none = 1) (e : Key n) :
    eval (avail F e) z = fraction F (fractions z) e := by
  unfold avail fraction; split <;> simp [eval_one ht]

theorem eval_capacity (ht : z none = 1) (u v : V n) :
    eval (capacity G F u v) z = capQ G (fraction F (fractions z)) u v := by
  unfold capacity capQ; split <;> simp [eval_avail ht]

theorem eval_budget (ht : z none = 1) :
    eval (budget E w H F T) z = (T:ℚ) - cost E w H F (fractions z) := by
  rw [budget,eval_sub,eval_single,ht,mul_one,Int.cast_sub,Int.cast_natCast,
    Int.cast_natCast,eval_sum,cost,remaining,mul_sum,← sub_sub]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  split
  · simp
  · rw [eval_mul,eval_edge,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,rates,mul_assoc]

end LightEFTSpanners.SeedMatrix

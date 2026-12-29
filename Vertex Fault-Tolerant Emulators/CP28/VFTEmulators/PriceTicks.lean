import VFTEmulators.ResidualTicks
namespace VFTEmulators.Dual
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]
local notation "N" => Fintype.card V

def cellTicks (n k : ℕ) := 256*(width n+k+1)
def tableTicks (n k : ℕ) := 8*passTicks n + cellTicks n k * width n
def demandTicks (n k : ℕ) :=
  tableTicks n k + 4*passTicks n + cellTicks n k + (width n * roundTicks n k + passTicks n)

def cache (h : List (Sym2 V)) (k d : ℕ) :=
  (freeze (dp h (16*k*d) k),tableTicks N k + cellTicks N k * tabWork h (16*k*d) k)

def demand (f k d : ℕ) (h : List (Sym2 V)) (e : Sym2 V) : List (Sym2 V) × ℕ :=
  let p := orientation e
  let c := cache h k d
  let D := d^(k-1)
  let w := price D c.1
  let r := residual h.toFinset p.1 p.2 k (width N) (freeze w)
  let t := c.2 + 4*passTicks N + cellTicks N k
  if p.1 = p.2 then (h,t) else
    (if ∑ i ∈ r.1, w i < 4*k*f*D then h ++ [e] else h,t+r.2)

theorem demand_eq (f k d : ℕ) (h : List (Sym2 V)) (e : Sym2 V) :
    (demand f k d h e).1 = (dpStep f k d h e).1 ∧
    (demand f k d h e).2 ≤ demandTicks N k + cellTicks N k*tabWork h (16*k*d) k := by
  let p := orientation e
  let w := price (d^(k-1)) (dp h (16*k*d) k)
  obtain ⟨eq,le⟩ := residual_ok h.toFinset p.1 p.2 k (width N) w
  simp only [demand,dpStep,cache,frozen,graphCover,demandTicks]
  unfold p w at eq le
  rw [eq]
  split <;> exact ⟨rfl,by dsimp only; omega⟩

def priced (f k d : ℕ) : List (Sym2 V) → List (Sym2 V) → Ledger V × ℕ
  | [],h =>
    let c := cache h k d
    ((h,c.1),c.2)
  | e::es,h =>
    let a := demand f k d h e
    let r := priced f k d es a.1
    (r.1,a.2+r.2)

theorem priced_eq (f k d : ℕ) (es h : List (Sym2 V)) :
    (priced f k d es h).1 = recompute (execute f k d es h).1 k d ∧
    (priced f k d es h).2 ≤ es.length * demandTicks N k + tableTicks N k +
      cellTicks N k * (execute f k d es h).2 := by
  induction es generalizing h with
  | nil => simp [priced,execute,cache,frozen,recompute]
  | cons e es ih =>
    obtain ⟨same,charge⟩ := demand_eq f k d h e
    obtain ⟨eq,le⟩ := ih (dpStep f k d h e).1
    simp only [priced,same,execute,List.length_cons,Nat.succ_mul es.length,
      Nat.mul_add (cellTicks N k)]
    exact ⟨eq,by omega⟩

def scanTicks (n f k : ℕ) :=
  64*(n*n)*(n*n)+4 + (n*n*demandTicks n k + tableTicks n k + cellTicks n k*polynomial n f k)

def pricedScan (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f k d : ℕ) :=
  let a := priced f k d (schedule G W) []
  (a.1,sortCharge G.card + a.2)

theorem pricedScan_eq (G : Graph V) (W : Sym2 V → ℝ≥0∞) (f : ℕ) {k : ℕ} (hk : 0 < k) :
    let d := coverScale N f k
    (pricedScan G W f k d).1 = (run G W f k d).1 ∧
    (pricedScan G W f k d).2 ≤ scanTicks N f k := by
  intro d
  obtain ⟨eq,le⟩ := priced_eq f k d (schedule G W) []
  have len : (schedule G W).length ≤ N*N := by simpa [schedule] using graph_order G
  refine ⟨eq,Nat.add_le_add ((sort_le _).trans ?_) (le.trans ?_)⟩
  · have := graph_order G
    gcongr
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)
    (Nat.mul_le_mul_left _ (implementation G W f hk).2)
end
end VFTEmulators.Dual

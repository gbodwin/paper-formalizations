import SelectorRunScan

open GraphRegularity GraphRegularity.PositiveSelector GraphRegularity.Cost
open NotesBridge
namespace SelectorRun
variable {n b s : ℕ}

structure Answer (n : ℕ) where
  masks : Option (Pair n)
  work : ℕ
  queries : ℕ

/-- All requests, their branch results, and a single cached-key scan.
The empty-domain branch does not invoke the external optimizer. -/
def run (solve : Solver n) (A : QMat n) (d : Fin n → ℕ) : Answer n :=
  let w := totalWeight d
  if w.1 = 0 then ⟨none,w.2+4,0⟩ else
    let gs := makeRequests n w.1
    let pool' := gather solve A d gs.1
    let best := scan A d (fun _ => true,fun _ => true) pool'.masks
    ⟨some best.1.1,w.2+gs.2+pool'.work+best.2+16,pool'.queries⟩

/-- A polynomial in dimension and numerical total cost. This does not
replace numerical W with its binary length. -/
def budget (n w : ℕ) :=
  let q := w^2*n^2
  totalCost n 1 + requestCost n w + (q*branchCost n+1) + scanCost n (2*n*q)+16

theorem run_ok (solve : Solver n) (A : QMat n) (d : Fin n → ℕ) :
    let ans := run solve A d
    ans.masks = select solve A d ∧ ans.work ≤ budget n (W d) ∧
    ans.queries = (W d)^2*n^2 := by
  unfold run select
  rw [weight_eq]
  dsimp only
  split
  next hw =>
    simp [hw,budget]
    omega
  next hw =>
    obtain ⟨e,c,q⟩ := gather_ok solve A d (requests d)
    rw [calls] at c q
    change _ = pool solve A d at e
    rw [requests_eq]
    dsimp only
    rw [e,scan_eq,q]
    have l : scanCost n (pool solve A d).length ≤ scanCost n (2*n*((W d)^2*n^2)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (count solve A d)) _
    exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left c _) l) _,rfl⟩

theorem zero (solve : Solver n) (A : QMat n) (d : Fin n → ℕ) (hw : W d = 0) :
    run solve A d = ⟨none,totalCost n 1+4,0⟩ ∧ ∀ S, volN d S = 0 := by
  exact ⟨by simp [run,weight_eq,hw],(zero_total solve A d hw).2⟩

/-- This endpoint uses only the standard, external bounded-rational-LP
optimizer specification from NotesBridgeCost. The output and tie rule are
identical to those of the original selector for the same optimizer. -/
theorem correct {A : QMat n} {d : Fin n → ℕ} {L : LP.Optimizer n}
    (ha : ∀ p, 0 ≤ A p) (hw : 0 < W d) (hl : LP.Exact L) :
    let ans := run (LP.adapter L) A d
    ans.masks = select (LP.adapter L) A d ∧
    ans.work ≤ budget n (W d) ∧ ans.queries = (W d)^2*n^2 ∧
    ∃ D, ans.masks = some D ∧ 0 < volN d D.1 ∧ 0 < volN d D.2 ∧
      ∀ C : Pair n, 0 < volN d C.1 → 0 < volN d C.2 →
        |Layers.ratio (matrix A) (costs d) C| ≤ |Layers.ratio (matrix A) (costs d) D| := by
  obtain ⟨e,c,q⟩ := run_ok (LP.adapter L) A d
  exact ⟨e,c,q,e.symm ▸ absolute ha (LP.solves hl A d) hw⟩

end SelectorRun

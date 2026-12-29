import WSDense
open GraphRegularity GraphRegularity.PositiveSelector GraphRegularity.Machine GraphRegularity.Cost
open NotesBridge
namespace SelectorRun.WS
variable {n b s : ℕ} {A : QMat n} {d : Fin n → ℕ} {L : DenseOptimizer n}

structure Result (n : ℕ) where
  masks : Option (Pair n)
  key : ℚ
  work : ℕ
  queries : ℕ

def runW (s : ℕ) (L : DenseOptimizer n) (ha : LP.Input A b) (d : Fin n → ℕ) : Result n :=
  let t := totalWeight d
  if t.1 = 0 then ⟨none,0,t.2+4,0⟩ else
    let gs := makeRequests n t.1
    let q := batchW s L A d gs.1
    let a := scanW ha d (fun _ => true,fun _ => true) q.masks
    ⟨some a.1.1,a.1.2,t.2+gs.2+q.work+a.2+16,q.queries⟩

def runTime (n b s w : ℕ) :=
  let q := w^2*n^2
  totalCost n 1 + requestCost n w + (q*singleTime n s + 1) + scanTime n b w (2*n*q)+16

theorem run_spec (ha : LP.Input A b) (hs : LP.OutputBound (asLP L) (b+2*W d+1) s) :
    let t := runW s L ha d
    let o := LP.adapter (asLP L)
    t.masks = PositiveSelector.select o A d ∧
    t.key = (if W d = 0 then 0 else Search.key (Search.num A) (costsQ d) (winner o A d)) ∧
    t.work ≤ runTime n b s (W d) ∧ t.queries = (W d)^2*n^2 := by
  unfold runW PositiveSelector.select
  rw [weight_eq]
  dsimp only
  split
  next hw =>
    simp [hw,runTime]
    omega
  next hw =>
    obtain ⟨e,c,q⟩ := batch_spec ha hs (requests d) (fun _ h => h)
    rw [calls] at c q
    change _ = pool (LP.adapter (asLP L)) A d at e
    obtain ⟨z,g⟩ := scan_spec ha d (fun _ => true,fun _ => true) (pool (LP.adapter (asLP L)) A d)
    rw [requests_eq]
    dsimp only
    rw [e,z,q]
    have l := g.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (count _ _ _)) _)
    exact ⟨rfl,rfl,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left c _) l) _,rfl⟩

theorem exact (ha : LP.Input A b) (hs : LP.OutputBound (asLP L) (b+2*W d+1) s)
    (hl : LP.Exact (asLP L)) (hn : ∀ p, 0 ≤ A p) (hw : 0 < W d) :
    let t := runW s L ha d
    t.work ≤ runTime n b s (W d) ∧ t.queries = (W d)^2*n^2 ∧
    ∃ D, t.masks = some D ∧ 0 < volN d D.1 ∧ 0 < volN d D.2 ∧
      t.key = Search.key (Search.num A) (costsQ d) D ∧
      ∀ C : Pair n, 0 < volN d C.1 → 0 < volN d C.2 →
        |Layers.ratio (matrix A) (costs d) C| ≤ |Layers.ratio (matrix A) (costs d) D| := by
  obtain ⟨e,k,u,q⟩ := run_spec ha hs
  obtain ⟨D,f,x,y,h⟩ := absolute hn (LP.solves hl A d) hw
  refine ⟨u,q,D,e.trans f,x,y,?_,h⟩
  rw [PositiveSelector.select,ite_eq_right hw.ne'] at f
  rw [k,ite_eq_right hw.ne',Option.some.inj f]

theorem zero (ha : LP.Input A b) (L : DenseOptimizer n) (s : ℕ) (hw : W d = 0) :
    runW s L ha d = ⟨none,0,totalCost n 1+4,0⟩ ∧ ∀ S, volN d S = 0 :=
  ⟨by simp [runW,weight_eq,hw],(zero_total (LP.adapter (asLP L)) A d hw).2⟩

end SelectorRun.WS

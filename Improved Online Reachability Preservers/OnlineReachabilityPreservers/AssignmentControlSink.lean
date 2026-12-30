import OnlineReachabilityPreservers.AssignmentControlDomain
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section

open OfflineScc (prepare sep PrepRun Left Q prepared)

def fixed (s f : Word) : Selector := fun g p d q budgetWord path cost =>
  PLift (budgetWord = f) ×
    (Σ r h : Word, Phase g p f d p [] (restrictTo s (fields q/2) q) r h path cost)

def dimension (g : Word) := (readField g).1.length-1
def targetSize (G : List (Arc n)) (S : List (Fin n)) (d : Arc n) (p : ℕ) :=
  size G d p + (rows (diagonal S)).length

def scale : Polynomial ℕ := X + C 2*X*X*X
def setup : Polynomial ℕ :=
  let prod := C 2*X*X
  let first := C 2*(C 2*X)*X+C 4*(C 2*X)+C 2*X+C 4+C 1
  let second := C 2*prod*X+C 4*prod+C 2*X+C 4+C 1
  let root := C 6*(prod*X)+C 4
  let project := steinerUnarySccDemandReadyClock.comp (X+C 1)
  let scans := C 64*(X*X+C 1)*(X+C 1)*(space+C 1)
  let t := project+first+second+root+scans
  t+C 8192*(X+C 1+C (auxiliary+1)*t)
def sinkClock := setup + directedClock.comp scale

/-- Only the original promise is counted for σ. The two instances of
projection read the same graph. The second receives the diagonal of S. -/
structure Sink (g s d p out : Word) (time : ℕ) where
  targets : Left
  f : Word
  arith : BudgetRun (dimension g) (fields s/2) p.length f
  a : ℕ
  t : ℕ
  project : PrepRun prepare (g ++ [sep]) s targets a
  directed : Directed (fixed (targets 63) f) g d p out t
  paid : let x := g.length+d.length+p.length+s.length
         let n := dimension g
         let σ := fields s/2
         let scans := 64*(n*n+1)*(σ+1)*(space.eval x+1)
         total x (a+productTime (2*n) σ+productTime arith.a.length p.length+
           (6*arith.b.length+4)+scans)+t ≤ time

theorem dim (G : List (Arc n)) : dimension (graphWord G) = n := cardinal G
theorem count (S : List (Fin n)) : fields (rows (diagonal S))/2 = S.length := by
  rw [fields_rows,diagonal,List.length_map]; omega

theorem targetLimits (G : List (Arc n)) (S : List (Fin n)) (d : Arc n) (p : ℕ) :
    let x := targetSize G S d p
    n ≤ x ∧ G.length ≤ x ∧ p ≤ x ∧ S.length ≤ x ∧ size G d p ≤ x := by
  obtain ⟨a,b,c⟩ := sizes G d p
  have h := (OfflineController.rows_complete (diagonal S)).1
  rw [diagonal,List.length_map] at h
  unfold targetSize diagonal
  omega

theorem scalable (G : List (Arc n)) (S : List (Fin n)) (d : Arc n) (p : ℕ) :
    let x := scale.eval (targetSize G S d p)
    size G d p ≤ x ∧ Limits (Q G) p (endpointBudget n S.length p) x := by
  let y := targetSize G S d p
  obtain ⟨a,b,c,h,fit⟩ := targetLimits G S d p
  have large : y ≤ scale.eval y := by simp only [scale,eval_add,eval_X]; omega
  refine ⟨fit.trans large,a.trans large,((OfflineScc.lengths G [d]).1.trans b).trans large,
    c.trans large,?_⟩
  unfold endpointBudget
  rw [scale,eval_add,eval_X,eval_mul,eval_X,eval_mul,eval_X,eval_mul,eval_C,eval_X]
  apply Nat.add_le_add a
  apply le_trans (Nat.sqrt_le_self _)
  gcongr

theorem setupCost (G : List (Arc n)) (S : List (Fin n)) (d : Arc n) (p : ℕ) :
    let x := targetSize G S d p
    total x (steinerUnarySccDemandReadyClock.eval
      ((OfflineScc.rawGraph G).length+(rows (diagonal S)).length)+
      productTime (2*n) S.length+productTime (2*n*S.length) p+
      (6*(2*n*S.length*p)+4)+64*(n*n+1)*(S.length+1)*(space.eval x+1)) ≤ setup.eval x := by
  intro x
  obtain ⟨hn,_,hp,hs,_⟩ := targetLimits G S d p
  have raw : (OfflineScc.rawGraph G).length+(rows (diagonal S)).length ≤ x+1 := by
    simp only [OfflineScc.rawGraph,List.length_append,List.length_singleton,x,targetSize,size]
    omega
  have time := monoClock steinerUnarySccDemandReadyClock raw
  simp only [setup,total,productTime,eval_add,eval_mul,eval_comp,eval_C,eval_X]
  gcongr

def fixedRun (G : List (Arc n)) (S : List (Fin n)) (d : Arc n) (p : ℕ) (simple : S.Nodup) :
    Directed (fixed (prepared G (diagonal S) 63) (units (2*endpointBudget n S.length p)))
      (graphWord G) (pair d) (units p) (pathWord (knownSinkPath G.toFinset S.toFinset p d))
      (directedClock.eval (scale.eval (targetSize G S d p))) := by
  let x := scale.eval (targetSize G S d p)
  let T := projected G S
  let D := domain T
  let F := endpointBudget n S.length p
  obtain ⟨fit,lim⟩ := scalable G S d p
  have short := Nat.mul_le_mul_right (roundCost.eval x) (Nat.succ_le_succ lim.quota)
  have bound : (p+1)*roundCost.eval x ≤ searchBound.eval x := by
    rw [searchBound,eval_mul,eval_add,eval_X,eval_C]
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos x))
    simp only [attemptBound,phaseBound,eval_add,eval_mul,eval_X,eval_C]
    exact short.trans (Nat.le_add_right ..)
  have eq : knownSinkPath G.toFinset S.toFinset p d =
      liftPath G.toFinset d (choice G p d D.toFinset F) := by
    have same : (Q G).toFinset = condensation G.toFinset := (steinerUnarySccCondensationRows_exact G).2
    unfold choice rule knownSinkPath D T F
    rw [same,domain_eq,Fintype.card_fin,List.toFinset_card_of_nodup simple]
    rfl
  rw [eq]
  apply runWith G p d _ _ _ _ fit bound
  rw [OfflineScc.prepP,projection]
  unfold fixed
  rw [restriction]
  have plan := attempt lim (show Ordered D from List.Pairwise.filter _ (allOrdered n))
    (projectDemand G.toFinset d)
  exact ⟨⟨rfl⟩,plan.r,rows plan.H,plan.run⟩

def sinkRun (G : List (Arc n)) (S : List (Fin n)) (d : Arc n) (p : ℕ) (simple : S.Nodup) :
    Sink (graphWord G) (rows (diagonal S)) (pair d) (units p)
      (pathWord (knownSinkPath G.toFinset S.toFinset p d)) (sinkClock.eval (targetSize G S d p)) := by
  let arith := computeBudget (dimension (graphWord G)) (fields (rows (diagonal S))/2) (units p).length
  refine ⟨prepared G (diagonal S),_,arith,_,directedClock.eval (scale.eval (targetSize G S d p)),OfflineScc.prepRun G (diagonal S),?_,?_⟩
  · simp only [dim,count,units,List.length_replicate]
    exact fixedRun G S d p simple
  · simp only [arith,computeBudget,dim,count,units,List.length_replicate,sinkClock,eval_add,eval_comp]
    apply Nat.add_le_add_right
    simpa only [targetSize,size,units,List.length_replicate] using setupCost G S d p

end
end OnlineReachabilityPreservers.AssignmentController

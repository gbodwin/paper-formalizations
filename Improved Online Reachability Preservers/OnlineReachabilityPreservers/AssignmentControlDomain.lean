import OnlineReachabilityPreservers.AssignmentControlDirected
import OnlineReachabilityPreservers.AssignmentControlRoot
import OnlineReachabilityPreservers.RestrictedNonAdaptive
import OnlineReachabilityPreservers.SteinerUnaryQuotientMachine
import OnlineReachabilityPreservers.SteinerUnaryProductMachine
/-! The endpoint promise is supplied as a list of distinct diagonal pairs.
The projected diagonal can contain repetitions. Filter the canonical pair
enumeration by target membership so that each surviving pair occurs once. -/
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section

open OfflineScc (prepare sep PrepRun Left Q prepared)
def diagonal (S : List (Fin n)) : List (Arc n) := S.map fun t => (t,t)
def projected (G : List (Arc n)) (S : List (Fin n)) :=
  S.map (componentLabel G.toFinset)
def domain (T : List (Fin n)) :=
  (steinerAllArcQueries n).filter fun e => decide (e.2 ∈ T)

def member (k : Word) : ℕ → Word → Bool
  | 0, _ => false
  | i+1, w => decide ((readField w).1 = k) || member k i (splitRow w).2

def restrictTo (s : Word) : ℕ → Word → Word
  | 0, _ => []
  | i+1, w =>
    let (e,r) := splitRow w
    let rest := restrictTo s i r
    if member (readField e).2 (fields s / 2) s then e ++ rest else rest

theorem member_eq (t : Fin n) (T : List (Fin n)) :
    member (key t.val) T.length (rows (diagonal T)) = decide (t ∈ T) := by
  induction T with
  | nil => simp [member]
  | cons x T ih =>
    have read : (readField (rows ((x,x)::diagonal T))).1 = key x.val := by
      rw [row_data,pair,List.append_assoc,read_key]
    have eq : key x.val = key t.val ↔ t = x := ⟨fun e => Fin.ext (key_inj e.symm),by rintro rfl; rfl⟩
    change member _ (_+1) (rows ((x,x)::diagonal T)) = _
    rw [member,read,(parse _ _).2]
    apply Bool.eq_iff_iff.mpr
    simp only [ih,decide_eq_true_eq,List.mem_cons,Bool.or_eq_true,eq]

theorem restriction (T : List (Fin n)) (E : List (Arc n)) :
    restrictTo (rows (diagonal T)) (fields (rows E)/2) (rows E) =
      rows (E.filter fun e => decide (e.2 ∈ T)) := by
  have count (A : List (Arc n)) : fields (rows A)/2 = A.length := by rw [fields_rows]; omega
  rw [count]
  induction E with
  | nil => rfl
  | cons e E ih =>
    have next : (readField (pair e)).2 = key e.2.val := by rw [pair,read_key]
    rw [List.length_cons,restrictTo,(parse e E).2]
    have len : (diagonal T).length = T.length := List.length_map _
    simp only [next,count,len,member_eq,ih,List.filter_cons]
    split <;> simp only [row_data]

theorem projection (G : List (Arc n)) (S : List (Fin n)) :
    OfflineScc.P G (diagonal S) = diagonal (projected G S) := by
  rw [OfflineScc.P,steinerUnarySccProjectedDemandRows_eq]
  simp only [diagonal,projected,List.map_map]
  rfl

theorem domain_eq (G : List (Arc n)) (S : List (Fin n)) :
    (domain (projected G S)).toFinset =
      Finset.univ ×ˢ S.toFinset.image (componentLabel G.toFinset) := by
  ext e
  simp [domain,projected,steinerAllArcQueries_cover]

def productTime (a b : ℕ) := 2*a*b+4*a+2*b+4+1

abbrev Multiply (a b : ℕ) (w : List Bool) :=
  TM2OutputsInTime steinerUnaryProductMachine (encodeSteinerUnaryProductRequests [(a,b)])
    (some w) (productTime a b)
def mulRun (a b : ℕ) : Multiply a b (List.replicate (a*b) true) := by
  have run := steinerUnaryProductMachine_run [(a,b)]
  simp only [steinerUnaryProductSum,steinerUnaryProductSteps,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero] at run
  exact run

/-- Each numerical operand is obtained by a linear scan of an available
stream. Neither the cardinality of the projected set nor a real root is used. -/
structure BudgetRun (n σ p : ℕ) (f : Word) where
  a : List Bool
  b : List Bool
  root : List Unit
  first : Multiply (2*n) σ a
  second : Multiply a.length p b
  sqrt : TM2OutputsInTime AssignmentRoot.machine (AssignmentRoot.u b.length)
    (some root) (6*b.length+4)
  out : f = units (2*(n+root.length))

def computeBudget (n σ p : ℕ) : BudgetRun n σ p (units (2*endpointBudget n σ p)) := by
  refine ⟨List.replicate (2*n*σ) true,List.replicate (2*n*σ*p) true,
    AssignmentRoot.u (2*n*σ*p).sqrt,mulRun _ _,?_,?_,?_⟩
  · rw [List.length_replicate]; exact mulRun _ _
  · rw [List.length_replicate]; exact AssignmentRoot.nativeRun _
  · rw [AssignmentRoot.u,List.length_replicate]; rfl

end
end OnlineReachabilityPreservers.AssignmentController

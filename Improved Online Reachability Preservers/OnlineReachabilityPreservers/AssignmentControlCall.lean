import OnlineReachabilityPreservers.AssignmentControlProgram
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section

theorem read_key (i : ℕ) (s : Word) : readField (key i ++ s) = (key i,s) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change readField (flag true::(key i ++ s)) = (flag true::key i,s)
    rw [readField,ite_eq_right (by decide),ih]

theorem row_data (e : Arc n) (Q : List (Arc n)) :
    rows (e::Q) = pair e ++ rows Q := by
  obtain ⟨u,v⟩ := e
  simp [rows,pair,key,units]

theorem parse (e : Arc n) (Q : List (Arc n)) :
    rows (e::Q) ≠ [] ∧ splitRow (rows (e::Q)) = (pair e,rows Q) := by
  rw [row_data]
  refine ⟨by simp [pair,key],?_⟩
  simp only [splitRow,pair,List.append_assoc,read_key]

theorem key_inj {i j : ℕ} (eq : key i = key j) : i = j := by
  simpa only [key,units,List.length_append,List.length_replicate,Nat.add_right_cancel_iff]
    using congrArg List.length eq

theorem pair_inj (e d : Arc n) : pair e = pair d ↔ e = d := by
  refine ⟨fun eq => ?_,by rintro rfl; rfl⟩
  have same := congrArg readField eq
  rw [pair,pair,read_key,read_key,Prod.mk.injEq] at same
  exact Prod.ext (Fin.ext (key_inj same.1)) (Fin.ext (key_inj same.2))

def pathWord (a : Option (List (Arc n))) := encodeSteinerUnaryPriorityPathAnswer [] a
def rule (G : List (Arc n)) := quotaPathRule G.toFinset
def test (G H : List (Arc n)) (p F : ℕ) (e : Arc n) := decide (F < p*AssignmentTrial.delta G H e)

theorem load_eq (G H : List (Arc n)) (p F : ℕ) (e : Arc n) :
    loadTrial (graphWord G) (rows H) (units p) (units (2*F)) (pair e) =
      AssignmentTrial.initial (AssignmentTrial.start G H e).stk p F := by
  unfold loadTrial AssignmentTrial.initial AssignmentTrial.start pair
  rw [read_key,rows_eq]
  have raw : steinerUnarySccConnectorGraphWord G = graphWord G := graph_eq _
  rw [raw]
  congr 1
  funext i
  fin_cases i <;> rfl

def space : Polynomial ℕ := X + C 2 + C 2*X*(X*X+X+C 2)
def pass : Polynomial ℕ := C 8*(space+C 1)
def nativeTicks := AssignmentTrial.trialClock.comp (C 5*space)
def charge : Polynomial ℕ :=
  let input := C 5*pass
  let growth := C (steinerFinTM2PushBound (AssignmentTrial.machine AssignmentTrial.worker))*nativeTicks
  input + nativeTicks + C 102*(input + C 8*(growth+C 1))

theorem room (x : ℕ) : x+1+2*x*(x*x+x+2) ≤ space.eval x := by
  simp only [space,eval_add,eval_C,eval_mul,eval_X]
  omega

theorem roomRows {x : ℕ} (hn : n ≤ x) (R : List (Arc n)) (fit : R.length ≤ x*x+x+2) :
    (rows R).length ≤ space.eval x :=
  (rows_length R).trans <| le_trans (by gcongr : 2*n*R.length ≤ 2*x*(x*x+x+2))
    ((Nat.le_add_left _ _).trans (room x))

theorem roomPair {x : ℕ} (hn : n ≤ x) (e : Arc n) : (pair e).length ≤ space.eval x := by
  have a := roomRows hn [e] (by simp)
  rwa [row_data,rows,List.append_nil] at a

theorem roomGraph {x : ℕ} (hn : n ≤ x) (G : List (Arc n)) (fit : G.length ≤ x*x+x+2) :
    (graphWord G).length ≤ space.eval x :=
  (graph_length G).trans <| le_trans (by gcongr) (room x)

theorem roomDouble (x : ℕ) : 2*x ≤ space.eval x := by
  have h := Nat.le_mul_of_pos_right (2*x) (show 0 < x*x+x+2 by omega)
  have := room x
  omega

theorem small {x : ℕ} {w : Word} (h : w.length ≤ space.eval x) : sweep w ≤ pass.eval x := by
  simp only [sweep,pass,eval_add,eval_C,eval_mul]
  omega

theorem few (H : List (Arc n)) (unique : H.Nodup) : H.length ≤ n*n := by
  simpa only [List.toFinset_card_of_nodup unique,Fintype.card_prod,Fintype.card_fin]
    using Finset.card_le_univ H.toFinset

structure Limits (G : List (Arc n)) (p F x : ℕ) : Prop where
  vertices : n ≤ x
  graph : G.length ≤ x
  quota : p ≤ x
  budget : F ≤ x

theorem fieldBounds {x p F : ℕ} {G H : List (Arc n)} (lim : Limits G p F x)
    (unique : H.Nodup) (e : Arc n) :
    (graphWord G).length ≤ space.eval x ∧ (rows H).length ≤ space.eval x ∧
    (units p).length ≤ space.eval x ∧ (units (2*F)).length ≤ space.eval x ∧
    (pair e).length ≤ space.eval x := by
  have hn := lim.vertices
  have h := (few H unique).trans (Nat.mul_le_mul hn hn)
  have := roomDouble x
  have := lim.graph
  refine ⟨roomGraph hn _ (by omega),roomRows hn _ (by omega),?_,?_,roomPair hn e⟩
  · rw [units,List.length_replicate]; have := lim.quota; omega
  · rw [units,List.length_replicate]; have := lim.budget; omega

theorem widthEq (G H : List (Arc n)) (e : Arc n) :
    AssignmentTrial.width G H e = (graphWord G).length+(rows H).length+(pair e).length := by
  unfold AssignmentTrial.width pair
  rw [List.length_append,rows_eq,show steinerUnarySccConnectorGraphWord G = graphWord G from graph_eq _,
    Nat.add_assoc ((graphWord G).length+(rows H).length)]
  rfl

def invoke {x p F : ℕ} {G H : List (Arc n)} (lim : Limits G p F x)
    (unique : H.Nodup) (e : Arc n) :
    Call (graphWord G) (rows H) (units p) (units (2*F)) (pair e)
      (test G H p F e) (rows (AssignmentTrial.updated G H e))
      (pathWord (rule G H.toFinset e)) (charge.eval x) := by
  obtain ⟨a,b,c,d,y⟩ := fieldBounds lim unique e
  have out := AssignmentTrial.output_spec G H e p F unique
  let w := AssignmentTrial.width G H e + p + 2*F
  refine ⟨AssignmentTrial.lastFrame G H e p F,AssignmentTrial.trialClock.eval w,?_,
    out.2.2.1,out.1,out.2.1,?_⟩
  · rw [load_eq]; exact AssignmentTrial.nativeRun G H e p F unique
  have input := show sweep (graphWord G) + sweep (rows H) + sweep (units p) +
      sweep (units (2*F)) + sweep (pair e) ≤ 5*pass.eval x by
    have := small a; have := small b; have := small c; have := small d; have := small y; omega
  have tick : AssignmentTrial.trialClock.eval w ≤ nativeTicks.eval x := by
    rw [nativeTicks,eval_comp,eval_mul,eval_C]
    apply monoClock
    unfold w
    rw [widthEq]
    simp only [units,List.length_replicate] at c d
    omega
  simp only [bill,charge,eval_add,eval_mul,eval_C]
  gcongr

end
end OnlineReachabilityPreservers.AssignmentController

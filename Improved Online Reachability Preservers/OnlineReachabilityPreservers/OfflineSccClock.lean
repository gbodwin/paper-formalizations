import OnlineReachabilityPreservers.OfflineSccOutput

/-! Charge the three complete machines and all transfers in native transitions. -/
namespace OnlineReachabilityPreservers.OfflineScc
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)

open OfflineController (Port greedy divider graphWord queue)
variable (A : Prepare) (B : Lift)
variable {n : ℕ}

open Polynomial
open OfflineController (result tapeClock monoClock)
noncomputable section

def scale : Polynomial ℕ := X + Polynomial.C 4*X*X + Polynomial.C 4

def outerClock (pre post : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 20*scale + Polynomial.C 20 + pre.comp scale + tapeClock.comp scale + post.comp scale

def beforeTime (pre post : Polynomial ℕ) (G D K P C R : List (Arc n)) :=
  let H := result K P
  (rows D).length+2 +
  pre.eval ((rawGraph G).length+(rows D).length) +
  ((graphWord K).length+1+((graphWord K).length+1)+((rows P).length+1)) +
  tapeClock.eval (OfflineController.encode K P).length +
  (1+((graphWord G).length+1)+((rows H).length+1)+((rows H).length+1)) +
  post.eval ((rawGraph G).length+(rows H).length) +
  ((rows C).length+1+((rows R).length+1)+((rows R).length+(rows C).length+1))

theorem subgraph (K P : List (Arc n)) :
    (result K P).toFinset ⊆ K.toFinset ∧ (result K P).length ≤ K.length := by
  obtain ⟨simple,eq⟩ := OfflineController.result_spec K P
  have sub : (result K P).toFinset ⊆ K.toFinset := by
    rw [eq]
    exact (offlinePrune_spec K.toFinset P).1
  rw [← List.toFinset_card_of_nodup simple]
  exact ⟨sub,(Finset.card_le_card sub).trans (List.toFinset_card_le _)⟩

theorem clock_bound (pre post : Polynomial ℕ) (G D K P C R : List (Arc n))
    (kg : K.length ≤ G.length) (pd : P.length = D.length)
    (cc : C.length ≤ 2*n) (rh : R.length ≤ (result K P).length) :
    beforeTime pre post G D K P C R ≤ (outerClock pre post).eval (input G D).length := by
  let x := (input G D).length
  let H := result K P
  have hx : x = (rows D).length + (n+1+(rows G).length+1+1) := by
    simp only [x,input,List.length_append,List.length_cons,List.length_reverse,List.length_nil,
      graphWord,OfflineController.headLength]
  have g := (OfflineController.rows_complete G).1
  have d := (OfflineController.rows_complete D).1
  have hn : n ≤ x := by omega
  have hh : H.length ≤ G.length := (subgraph K P).2.trans kg
  have small (Y : List (Arc n)) (h : Y.length ≤ x) :
      (rows Y).length ≤ 2*x*x :=
    (OfflineNativeDecision.rows_length Y).trans (by gcongr)
  have k := small K (by omega)
  have p := small P (by omega)
  have h := small H (by omega)
  have r := small R (rh.trans (hh.trans (by omega)))
  have c : (rows C).length ≤ 4*x*x := by
    have le := (OfflineNativeDecision.rows_length C).trans (Nat.mul_le_mul_left (2*n) cc)
    calc
      _ ≤ 2*x*(2*x) := le.trans (by gcongr)
      _ = _ := by ring
  have raw : (rawGraph G).length = n+1+(rows G).length+1 := by
    simp only [rawGraph,graphWord,List.length_append,OfflineController.headLength,List.length_cons,List.length_nil]
  have qlen : (graphWord K).length = n+1+(rows K).length := by
    rw [graphWord,List.length_append,OfflineController.headLength]
  have glen : (graphWord G).length = n+1+(rows G).length := by
    rw [graphWord,List.length_append,OfflineController.headLength]
  have plen : (OfflineController.encode K P).length = (rows P).length+1+((graphWord K).length+1) := by
    simp only [OfflineController.encode,List.length_append,queue,List.length_reverse,List.length_cons,
      List.length_nil]
  have eq : scale.eval x = x + 4*x*x + 4 := by simp only [scale,eval_add,eval_mul,eval_X,eval_C]
  have tw : 4*x*x = 2*(2*x*x) := by ring
  have a : pre.eval ((rawGraph G).length+(rows D).length) ≤ pre.eval (scale.eval x) :=
    monoClock pre (by omega)
  have b : tapeClock.eval (OfflineController.encode K P).length ≤ tapeClock.eval (scale.eval x) :=
    monoClock tapeClock (by omega)
  have e : post.eval ((rawGraph G).length+(rows H).length) ≤ post.eval (scale.eval x) :=
    monoClock post (by omega)
  unfold H at h e
  change _ ≤ (outerClock pre post).eval x
  simp only [beforeTime,outerClock,eval_add,eval_mul,eval_C,eval_comp]
  omega
end

end OnlineReachabilityPreservers.OfflineScc

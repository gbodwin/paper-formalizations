import OnlineReachabilityPreservers.OfflineSccRoute

/-! Concatenate the two output streams and erase the entire residual frame. -/
namespace OnlineReachabilityPreservers.OfflineScc
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)

open OfflineController (Port greedy divider graphWord queue)
variable (A : Prepare) (B : Lift)
variable {n : ℕ}

def leftover (z : Right) := Function.update (Function.update z 42 []) 64 []

def collect (x : Left) (z : Right) (C R : List (Arc n)) (hc : z 42 = rows C) (hr : z 64 = rows R) :
    Run A B .connectors (box x blank z [] []) .finish (box x blank (leftover z) [] (rows (C++R)))
      ((rows C).length+1+((rows R).length+1)+((rows R).length+(rows C).length+1)) := by
  let t := Function.update z 42 []
  have one := route (A := A) (B := B) (i := w 42) (j := tmp) (h := by decide)
    (l := .connectors) (k := .selected) (prefixes := []) rfl
    (box x blank z [] []) (rows C) ([]) hc rfl
  rw [List.nil_append,List.append_nil,set_tmp,set_w] at one
  have two := route (A := A) (B := B) (i := w 64) (j := tmp) (h := by decide)
    (l := .selected) (k := .emit) (prefixes := []) rfl
    (box x blank t (rows C).reverse []) (rows R) ((rows C).reverse) hr rfl
  rw [List.nil_append,set_tmp,set_w] at two
  have three := route (A := A) (B := B) (i := tmp) (j := out) (h := by decide)
    (l := .emit) (k := .finish) (prefixes := []) rfl
    (box x blank (leftover z) ((rows R).reverse ++ (rows C).reverse) []) ((rows R).reverse ++ (rows C).reverse) ([]) rfl rfl
  rw [List.reverse_append,List.reverse_reverse,List.reverse_reverse,List.nil_append,List.append_nil,
    ← OfflineController.rows_append,set_out,set_tmp,List.length_append,List.length_reverse,List.length_reverse] at three
  exact chain (chain one two) three

open Polynomial
noncomputable section

def cleanedClock (p : Polynomial ℕ) : Polynomial ℕ :=
  p + (Polynomial.C (Fintype.card Slot) * (X + Polynomial.C (steinerFinTM2PushBound (machine A B))*p)+Polynomial.C 1)

/-- Charge all garbage, including private workers' archives. The number of ports
and the greatest number of pushes in one transition are machine constants. -/
def cleanup (raw result : Word) (t : Tapes) (output : t out = result)
    (p : Polynomial ℕ)
    (before : EvalsToInTime (machine A B).step (initList (machine A B) raw)
      (some (state A B .finish t)) (p.eval raw.length)) :
    TM2OutputsInTime (machine A B) raw (some result) ((cleanedClock A B p).eval raw.length) := by
  let M := machine A B
  let cap := raw.length + steinerFinTM2PushBound M * p.eval raw.length
  have bound : Sweep.mass t ≤ Fintype.card Slot * cap := by
    have each (i : Slot) : (t i).length ≤ cap := by
      have lim := steinerFinTM2FrameLength_le M before i
      apply lim.trans
      apply Nat.add_le_add_right
      rw [init_state]
      change (box (initial raw) blank blank [] [] i).length ≤ raw.length
      rcases i with j|j|j|(_|_)
      · change (Function.update (blank : Left) 52 raw j).length ≤ _
        by_cases h : j=52
        · subst j; rw [Function.update_self]
        · rw [Function.update_of_ne h]; exact Nat.zero_le _
      all_goals exact Nat.zero_le _
    simpa only [Sweep.mass,Finset.sum_const,Finset.card_univ,smul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => each i)
  have last := Sweep.run (idle A B) (save A B) Prod.fst .finish (host := code A B) out ports
    ports_spec (fun _ => rfl) rfl t
  have endEq : (⟨none,idle A B,fun k => if k=out then t out else []⟩ : M.Cfg) =
      haltList M result := by
    rw [output]
    apply congrArg (TM2.Cfg.mk (none : Option (Label A B)) (idle A B))
    funext i
    rcases i with j|j|j|(_|_) <;> rfl
  rw [endEq] at last
  have all := EvalsToInTime.trans _ _ _ _ _ _ before last
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [cleanedClock,eval_add,eval_mul,eval_C,eval_X]
  change Sweep.mass t + 1 + p.eval raw.length ≤ p.eval raw.length + (Fintype.card Slot * cap + 1)
  omega

end

end OnlineReachabilityPreservers.OfflineScc

import OnlineReachabilityPreservers.AssignmentNativeProduct
import OnlineReachabilityPreservers.AssignmentNativeScan

/-! Certified threshold branch. Ties always reject. -/
namespace OnlineReachabilityPreservers.AssignmentTrial
open OfflineNativeDecision (Symbol Word flag token rows Arc)
open StateTransition Turing Turing.TM2.Stmt StackIndexEmbedding
open StackMachineTag (Program)

variable (W : Forward)

def checkState (s : Frame) (b c : ℕ) := {s with budget := units b, spent := units c, answer := []}

def verdict (s : Frame) (b c : ℕ) :=
  {s with budget := units (b-c), spent := units (c-(b+1)), answer := [flag (decide (b < c))]}

def compare (s : Frame) (b c : ℕ) :
    Run W .check (checkState s b c) none (verdict s b c) (c+1) := by
  induction c generalizing b with
  | zero =>
    let t := tapes (checkState s b 0)
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨none,idle W,
      Function.update (Function.update t (a 6) []) (a 7) [flag false]⟩ : (machine W).Cfg) = _
    unfold t
    rw [set_spent,set_answer]
    simp [verdict,checkState,units,cfg]
    rfl
  | succ c ih =>
    cases b with
    | zero =>
      let t := tapes (checkState s 0 (c+1))
      refine ⟨⟨1,?_⟩,Nat.succ_le_succ (Nat.zero_le _)⟩
      change some (⟨none,idle W,Function.update (Function.update
        (Function.update t (a 6) (units c)) (a 5) []) (a 7) [flag true]⟩ : (machine W).Cfg) = _
      unfold t
      rw [set_spent,set_budget,set_answer]
      simp [verdict,checkState,units,cfg]
      rfl
    | succ b =>
      have one : Run W .check (checkState s (b+1) (c+1)) (some .check) (checkState s b c) 1 := by
        let t := tapes (checkState s (b+1) (c+1))
        refine ⟨⟨1,?_⟩,le_rfl⟩
        change some (⟨some .check,idle W,Function.update
          (Function.update t (a 6) (units c)) (a 5) (units b)⟩ : (machine W).Cfg) = _
        unfold t
        rw [set_spent,set_budget]
        rfl
      have same : verdict s (b+1) (c+1) = verdict s b c := by simp [verdict]
      rw [same]
      simpa only [Nat.add_comm 1] using chain one (ih b)

def initial (g : Fin 94 → Word) (p F : ℕ) : Frame :=
  {work := g, quota := units p, budget := units (2*F)}

def final (h : Fin 94 → Word) (p F delta : ℕ) :=
  verdict {work := h, quota := units p} (2*F) (p*(2*delta))

theorem final_answer (h : Fin 94 → Word) (p F delta : ℕ) :
    (final h p F delta).answer = [flag (decide (F < p*delta))] := by
  have eq : 2*F < p*(2*delta) ↔ F < p*delta := by rw [mul_left_comm p]; omega
  simp only [final,verdict,eq]

def cost (t p m d before after : ℕ) :=
  (before+1+(before+1)) + t + (after+1+(after+1)) +
    (2*m+(2*d*(2*p+3)+1)) + (p*(2*d)+1)

noncomputable def trial {n : ℕ} (p F : ℕ) (H J : List (Arc n)) (d : ℕ)
    (delta : J.length = H.length+d) (g h : Fin 94 → Word)
    (old : g 8 = rows H) (new : h 8 = rows J) {t : ℕ}
    (buy : EvalsToInTime (TM2.step W.code) ⟨some W.entry,W.init,g⟩ (some ⟨none,W.init,h⟩) t) :
    Run W (.scan false) (initial g p F) none (final h p F d)
      (cost t p H.length d (rows H).length (rows J).length) := by
  let prev := initial g p F
  let curr : Frame := {work := h, old := units (2*H.length), quota := units p, budget := units (2*F)}
  let s : Frame := {work := h, budget := units (2*F)}
  have scan := countRun W prev false (rows H) old rfl rfl
  rw [fields_rows] at scan
  have step := buyRun W curr buy
  have after := countRun W curr true (rows J) new rfl rfl
  rw [fields_rows,delta,Nat.mul_add] at after
  have cancel := cancelRun W s p (2*H.length) (2*d)
  have compareStep := compare W {work := h,quota := units p} (2*F) (p*(2*d))
  exact chain (chain (chain (chain scan step) after) cancel) compareStep

end OnlineReachabilityPreservers.AssignmentTrial

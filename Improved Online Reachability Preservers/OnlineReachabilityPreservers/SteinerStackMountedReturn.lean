import OnlineReachabilityPreservers.SteinerStackFrame
import OnlineReachabilityPreservers.SteinerStackReturn

/-! Mount a returning subroutine and describe its singleton input and output tapes. -/

namespace OnlineReachabilityPreservers.StackIndexEmbedding

open StateTransition Turing
open StackMachineTag (Program)

variable {K H A B L M S T : Type} [DecidableEq K] [DecidableEq H]

/-- The subroutine owns the embedded tapes and the remaining tapes stay with the host. -/
noncomputable def mountedReturn (slot : K ↪ H) (tag : StackMachineTag A B L M S T) (returnTo : M)
    (extra : H → List B) (cfg : TM2.Cfg (fun _ : K => A) L S) : TM2.Cfg (fun _ : H => B) M T :=
  configuration slot extra (tag.returningConfiguration returnTo cfg)

/-- Each subroutine transition is one host transition, including return. -/
noncomputable def mountedReturn_run (slot : K ↪ H) (tag : StackMachineTag A B L M S T) (returnTo : M)
    (extra : H → List B) {base : L → Program K A L S} {host : M → Program H B M T}
    (on : ∀ label, host (tag.writeLabel label) = statement slot (tag.returningStatement returnTo (base label)))
    {first last : TM2.Cfg (fun _ : K => A) L S} {bound : ℕ}
    (run : EvalsToInTime (TM2.step base) first (some last) bound) :
    EvalsToInTime (TM2.step host) (mountedReturn slot tag returnTo extra first)
      (some (mountedReturn slot tag returnTo extra last)) bound := by
  have move {a b : TM2.Cfg (fun _ : K => A) L S} (step : TM2.step base a = some b) :
      TM2.step host (mountedReturn slot tag returnTo extra a) =
        some (mountedReturn slot tag returnTo extra b) := by
    rcases a with ⟨label,register,tapes⟩
    cases label with
    | none => contradiction
    | some l =>
      let childCode : M → Program K B M T := fun _ => tag.returningStatement returnTo (base l)
      have stepNow : TM2.step (fun _ => base l) ⟨some l,register,tapes⟩ = some b := step
      have returned := tag.step_embedded_return (base := fun _ => base l) (host := childCode)
        returnTo (fun _ => rfl) stepNow
      have lifted := step_on slot (base := childCode) extra
        (tag.returningConfiguration returnTo ⟨some l,register,tapes⟩)
      rw [returned] at lifted
      change some (TM2.stepAux (statement slot (childCode (tag.writeLabel l))) _ _) = _ at lifted
      change some (TM2.stepAux (host (tag.writeLabel l)) _ _) = _
      rw [on]
      exact lifted
  exact ⟨⟨run.steps,iterate_map_some _ move run.steps run.evals_in_steps⟩,run.steps_le_m⟩

/-- At a singleton boundary the host sees one tape of translated symbols.
All other tapes retain their supplied contents. -/
theorem mountedReturn_mappedSingleton (slot : K ↪ H) (tag : StackMachineTag A B L M S T) (returnTo : M)
    (extra : H → List B) (unoccupied : ∀ k, extra (slot k) = [])
    (cfg : TM2.Cfg (fun _ : K => A) L S) (port : K) (word : List A) (label : M) (register : T)
    (labelEq : (tag.returningConfiguration returnTo cfg).l = some label) (registerEq : tag.writeRegister cfg.var = register)
    (tapes : ∀ k, cfg.stk k = if k = port then word else []) :
    mountedReturn slot tag returnTo extra cfg =
      ⟨some label,register,Function.update extra (slot port) (word.map tag.writeSymbol)⟩ := by
  change (⟨(tag.returningConfiguration returnTo cfg).l,tag.writeRegister cfg.var,
    tapesAt slot (fun k => (cfg.stk k).map tag.writeSymbol) extra⟩ : TM2.Cfg (fun _ : H => B) M T) = _
  rw [labelEq,registerEq]
  congr 1
  funext i
  by_cases used : ∃ k, slot k = i
  · obtain ⟨k,rfl⟩ := used
    rw [tapesAt_image,tapes]
    by_cases same : k = port
    · subst k; simp
    · rw [ite_eq_right same,List.map_nil,Function.update_of_ne (slot.injective.ne same),unoccupied]
  · have outside : ∀ k, slot k ≠ i := fun k eq => used ⟨k,eq⟩
    rw [tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

/-- With a shared alphabet, the lone live tape is copied without translation. -/
theorem mountedReturn_singleton (slot : K ↪ H) (tag : StackMachineTag A A L M S T) (returnTo : M)
    (extra : H → List A) (unoccupied : ∀ k, extra (slot k) = []) (write : tag.writeSymbol = id)
    (cfg : TM2.Cfg (fun _ : K => A) L S) (port : K) (word : List A) (label : M) (register : T)
    (labelEq : (tag.returningConfiguration returnTo cfg).l = some label) (registerEq : tag.writeRegister cfg.var = register)
    (tapes : ∀ k, cfg.stk k = if k = port then word else []) :
    mountedReturn slot tag returnTo extra cfg = ⟨some label,register,Function.update extra (slot port) word⟩ := by
  simpa only [write,List.map_id] using
    mountedReturn_mappedSingleton slot tag returnTo extra unoccupied cfg port word label register labelEq registerEq tapes

end OnlineReachabilityPreservers.StackIndexEmbedding

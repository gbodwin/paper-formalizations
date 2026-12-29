prelude
import Batch
namespace Batch
open JointCover Fabric Pad
variable {V E : Type} [DecidableEq V] [DecidableEq E] {phys : E → V × V}
  {h D L C r : Nat} {G : List E}

theorem scale (host : AllShort phys G h D L C) (r : Nat) :
    AllShort phys G h (r*D) L (2*r*C) := by
  classical
  intro A g xs nd near hl
  obtain ⟨f,hf,hc⟩ := assign nd hl
  have job (i : Nat) : ∃ p, Embeds g phys (bucket xs f i) G L C p :=
    host _ _ _ (nd.filter _) (fun a ha => near a (List.mem_filter.mp ha).1) (hc i)
  obtain ⟨p,hp⟩ := Classical.skolem.mp job
  refine ⟨fun a => p (f a) a,fun a ha => (hp (f a)).1 a
    (List.mem_filter.mpr ⟨ha,by simp⟩),?_⟩
  intro e
  let w := fun i a => if decide (f a = i) then mass (p i a) (hit e) else 0
  rw [mjoin]
  apply Nat.le_trans (mono (z := fun a => mass (List.range (2*r)) (fun i => w i a))
    (fun a ha => by simpa [w] using summand (hf a ha) (fun i => w i a)))
  rw [← swapMass (List.range (2*r)) xs w,show 2*r*C=mass (List.range (2*r)) (fun _ => C) by rw [mconst,List.length_range]]
  apply mono
  intro i _
  have he := (hp i).2 e
  rw [mjoin,bucket,Moving.portion] at he
  exact he

theorem at_budget {q a W : Nat} (host : AllShort phys G h W L C) :
    AllShort phys G h (q*(a*(56*W))) L (112*q*a*C) := by
  rw [show q*(a*(56*W))=56*q*a*W by ac_rfl,
    show 112*q*a=2*(56*q*a) by rw [show 112=2*56 by rfl];ac_rfl]
  exact scale host _
end Batch

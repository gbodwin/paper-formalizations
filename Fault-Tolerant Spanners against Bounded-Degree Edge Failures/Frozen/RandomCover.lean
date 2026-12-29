prelude
import PathSupport
namespace Rounding
open JointCover Sample Corrected Host
variable {V E A I J : Type} [DecidableEq V] [DecidableEq E] [DecidableEq A]
    {phys : E → V × V} {virt : A → V × V} {G input K : List E} {vs : List V}
    {js : List J} {B : J → List A} {S : J → V → Bool} {owner : A → J}
    {q r h k R c C L m u f j : Nat} {seeds : List I} {paths : A → I → List E}

def result (phys : E → V × V) (input H : List E) (f ell price : Nat) :=
  H.Nodup ∧ FaultSpanner phys input H f ell ∧ H.length ≤ price

theorem transfer (hv : ∀ v, v ∈ vs) (nd : input.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e') (split : Split input K G)
    (cov : Cover phys virt G js S B owner q r h k R c)
    (hm : 1 < m) (hn : vs.length ≤ m^(20*u))
    (hk : f*(m*(C*c)) ≤ k) (hf : 1 ≤ f) (hc : 0 < C*c) (hl : 1 ≤ R*L)
    {path : A → List E} (he : Embeds virt phys (js.flatMap B) G L C path) :
    result phys input (unite input K ((js.flatMap B).flatMap path))
      f ((R*L)^(40*u+2)) (K.length + vs.length*(q*r)*L) := by
  have rig := finite_rigidity (phys := phys) (simple_size hv inj) hl (stopping hm hc hn)
  have sub : (js.flatMap B).flatMap path ⊆ G := by
    intro e h
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp h
    exact (he.1 a ha).2.2 e hp
  have sp := fault_transfer hf (Nat.mul_pos (by omega : 0 < m) hc)
    (Nat.pow_pos hl) (fun _ h => sub h) (fun D hs hb => by
      obtain ⟨p,hp⟩ := route_cover cov hb hk hs
      exact ⟨_,lift_routes he hp⟩) rig
  rw [Nat.mul_comm,← Nat.pow_succ] at sp
  obtain ⟨nd',ok,cost⟩ := join_output split nd sp (Nat.pow_pos hl)
  have hb := JointCover.budget cov.overlap cov.degree
  exact ⟨nd',ok,Nat.le_trans cost (Nat.add_le_add_left
    (Nat.le_trans (length_budget fun a ha => (he.1 a ha).2.1)
      (Nat.mul_le_mul_right L (supply_bound hv hb))) _)⟩

theorem random_cover (d : I) (hv : ∀ v, v ∈ vs) (nd : input.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e') (split : Split input K G)
    (cov : Cover phys virt G js S B owner q r h k R c)
    (hm : 1 < m) (hn : vs.length ≤ m^(20*u))
    (hk : f*(m*(11*C/10*c)) ≤ k) (hf : 1 ≤ f) (hc : 0 < C*c) (hl : 1 ≤ R*L)
    (hj : 400*j ≤ C)
    (opt : Options virt phys (js.flatMap B) G L C seeds paths) :
    count (draw d seeds (js.flatMap B)) (fun t =>
      ¬ result phys input (unite input K ((js.flatMap B).flatMap (pick paths t)))
        f ((R*L)^(40*u+2)) (K.length + vs.length*(q*r)*L))*2^j ≤
      vs.length*vs.length*(draw d seeds (js.flatMap B)).length := by
  have cp : 0 < C := Nat.pos_of_mul_pos_right hc
  have sub : G ⊆ input := fun _ he => (split _).mpr (List.mem_append_right _ he)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (simple_size hv inj input nd))
  apply consequence sub cov.unique cp hj opt
  exact fun _ he => transfer hv nd inj split cov hm hn hk hf
    (Nat.mul_pos (by omega) (Nat.pos_of_mul_pos_left hc)) hl he

end Rounding

prelude
import Tagged
namespace WalkMix
open LocalGraph JointCover Corrected Lottery
variable {U F J : Type} [DecidableEq F] [DecidableEq U] [DecidableEq J]
  {n W t Q N L C q h a d ell m u fault : Nat}
  {phys : F → U × U} {input G K : List F} {nodes : List U}
  {v : J → V n → U} {js : List J} {S : J → U → Bool} {law : List (State n)}

def Joint (phys : F → U × U) (input K G : List F) (js : List J) (v : J → V n → U)
    (W t Q L C : Nat) (out : State n → List F) :=
  ∀ f, Certificate W t Q f → ∃ p,
    Embeds (ends v) phys (js.flatMap (wires f)) G L C p ∧
    out f = unite input K ((js.flatMap (wires f)).flatMap p)

theorem selected (hn : 0 < n) (geo : Geometry phys G js v S q h a)
    (host : Pad.AllShort phys G h (q*(a*W)) L C) :
    ∃ out, Joint phys input K G js v W t Q L C out := by
  classical
  have he (f : State n) : ∃ p, Certificate W t Q f →
      Embeds (ends v) phys (js.flatMap (wires f)) G L C p := by
    by_cases hc : Certificate W t Q f
    · have cov := cover geo hn hc
      have hs : ∀ z ∈ js.flatMap (wires f), AtMost phys G h (ends v z) := by
        intro z hz
        obtain ⟨j,hj,hz⟩ := List.mem_flatMap.mp hz
        exact cov.short j hj z hz
      obtain ⟨p,hp⟩ := host _ _ _ cov.unique hs (JointCover.budget cov.overlap cov.degree)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨fun _ => [],fun h => False.elim (hc h)⟩
  exact ⟨fun f => unite input K ((js.flatMap (wires f)).flatMap (Classical.choose (he f))),
    fun f hf => ⟨_,Classical.choose_spec (he f) hf,rfl⟩⟩

variable {out : State n → List F}

theorem joint (hn : 0 < n) (geo : Geometry phys G js v S q h a)
    (hlaw : safe law (Certificate W t Q) (N^6))
    (hv : ∀ x, x ∈ nodes) (nd : input.Nodup) (split : Host.Split input K G)
    (hk : fault*d ≤ W) (hf : 1 ≤ fault) (hd : 1 ≤ d) (hr : 1 ≤ (t+t)*L)
    (hell : 1 ≤ ell) (rig : Rigidity phys d ((t+t)*L) (C*costLimit n t Q) ell)
    (ho : Joint phys input K G js v W t Q L C out) :
    safe (law.map out) (fun H => Rounding.result phys input H fault ((t+t)*L*ell)
      (K.length + nodes.length*(q*(a*W))*L)) (N^6) := by
  apply hlaw.map
  intro f hc
  have cov := cover geo hn hc
  obtain ⟨path,he,eq⟩ := ho f hc
  rw [eq]
  have sub : (js.flatMap (wires f)).flatMap path ⊆ G := by
    intro e h
    obtain ⟨z,hz,hp⟩ := List.mem_flatMap.mp h
    exact (he.1 z hz).2.2 e hp
  have sp := fault_transfer hf hd hell (fun _ h => sub h) (fun D hs hb => by
    obtain ⟨p,hp⟩ := route_cover cov hb hk hs
    exact ⟨_,lift_routes he hp⟩) rig
  obtain ⟨nd',ok,cost⟩ := join_output split nd sp (Nat.mul_pos hr hell)
  have hb := JointCover.budget cov.overlap cov.degree
  exact ⟨nd',ok,Nat.le_trans cost (Nat.add_le_add_left
    (Nat.le_trans (length_budget fun z hz => (he.1 z hz).2.1)
      (Nat.mul_le_mul_right L (supply_bound hv hb))) _)⟩

theorem finite_joint (hn : 0 < n) (geo : Geometry phys G js v S q h a)
    (hlaw : safe law (Certificate W t Q) (N^6))
    (hv : ∀ x, x ∈ nodes) (nd : input.Nodup) (split : Host.Split input K G)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (hm : 1 < m) (hs : nodes.length ≤ m^(20*u))
    (hk : fault*(m*(C*costLimit n t Q)) ≤ W) (hf : 1 ≤ fault)
    (hc : 0 < C*costLimit n t Q) (hr : 1 ≤ (t+t)*L)
    (ho : Joint phys input K G js v W t Q L C out) :
    safe (law.map out) (fun H => Rounding.result phys input H fault (((t+t)*L)^(40*u+2))
      (K.length + nodes.length*(q*(a*W))*L)) (N^6) := by
  have rig := finite_rigidity (phys := phys) (simple_size hv inj) hr (stopping hm hc hs)
  rw [Nat.pow_succ,Nat.mul_comm _ ((t+t)*L)]
  exact joint hn geo hlaw hv nd split hk hf (Nat.mul_pos (by omega) hc) hr
    (Nat.pow_pos hr) rig ho
end WalkMix

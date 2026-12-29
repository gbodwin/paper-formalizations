prelude
import ClusterTags
namespace ClusterLaw
open LocalGraph JointCover Corrected Lottery TraceBound
variable {U F J : Type} [DecidableEq F] [DecidableEq U] [DecidableEq J]
  {n : J → Nat} {W T N L C q h a m u fault : Nat}
  {phys : F → U × U} {input G K : List F} {nodes : List U}
  {v : ∀ j, V (n j) → U} {js : List J} {S : J → U → Bool}

def Algorithm (phys : F → U × U) (input K G : List F) (js : List J) (v : ∀ j, V (n j) → U)
    (W T L C : Nat) (out : Draw n → List F) :=
  ∀ f, Pass W T js f → ∃ p,
    Embeds (ends v) phys (js.flatMap (wires f)) G L C p ∧
    out f = unite input K ((js.flatMap (wires f)).flatMap p)

theorem selected (geo : Geometry phys G js v S q h a)
    (r : ∀ j ∈ js, LogRange (n j) N W T)
    (host : Pad.AllShort phys G h (q*(a*W)) L C) :
    ∃ out, Algorithm phys input K G js v W T L C out := by
  classical
  have he (f : Draw n) : ∃ p, Pass W T js f →
      Embeds (ends v) phys (js.flatMap (wires f)) G L C p := by
    by_cases hc : Pass W T js f
    · have cov := cover geo r hc
      have hs : ∀ z ∈ js.flatMap (wires f), AtMost phys G h (ends v z) := by
        intro z hz
        obtain ⟨j,hj,hz⟩ := List.mem_flatMap.mp hz
        exact cov.short j hj z hz
      obtain ⟨p,hp⟩ := host _ _ _ cov.unique hs (JointCover.budget cov.overlap cov.degree)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨fun _ => [],fun h => False.elim (hc h)⟩
  exact ⟨fun f => unite input K ((js.flatMap (wires f)).flatMap (Classical.choose (he f))),
    fun f hf => ⟨_,Classical.choose_spec (he f) hf,rfl⟩⟩

theorem fdspanner (geo : Geometry phys G js v S q h a)
    (r : ∀ j ∈ js, LogRange (n j) N W T) (hp : 0 < N) (hj : js.length ≤ N*N)
    (host : Pad.AllShort phys G h (q*(a*W)) L C)
    (hv : ∀ x, x ∈ nodes) (nd : input.Nodup) (split : Host.Split input K G)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (hm : 1 < m) (hs : nodes.length ≤ m^(20*u))
    (hk : fault*(m*(C*WalkMix.costLimit N (20*T) 32)) ≤ W) (hf : 1 ≤ fault)
    (hc : 0 < C*WalkMix.costLimit N (20*T) 32) (hr : 1 ≤ (20*T+20*T)*L) :
    (∃ out, Algorithm phys input K G js v W T L C out) ∧
    ∀ out, Algorithm phys input K G js v W T L C out →
      safe ((draws n W js).map out) (fun H =>
        Rounding.result phys input H fault (((20*T+20*T)*L)^(40*u+2))
          (K.length + nodes.length*(q*(a*W))*L)) (N^4) := by
  refine ⟨selected geo r host,?_⟩
  intro out ho
  apply (all r hp hj).map
  intro f h
  obtain ⟨p,he,eq⟩ := ho f h
  rw [eq]
  exact Rounding.transfer hv nd inj split (cover geo r h) hm hs hk hf hc hr he
end ClusterLaw

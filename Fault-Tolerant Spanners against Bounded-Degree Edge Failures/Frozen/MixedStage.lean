prelude
import MixedCover
namespace Mixed
open LocalGraph JointCover Corrected Lottery TraceBound
variable {U F J : Type} [DecidableEq F] [DecidableEq U] [DecidableEq J]
  {n : J → Nat} {W T N L C D q h a m u fault : Nat}
  {phys : F → U × U} {input G K : List F} {nodes : List U}
  {v : ∀ j, V (n j) → U} {js : List J} {S : J → U → Bool}

def Algorithm (phys : F → U × U) (input K G : List F) (js : List J) (v : ∀ j, V (n j) → U)
    (W T L C : Nat) (out : ClusterLaw.Draw n → List F) :=
  ∀ f, Pass W T js f → ∃ p,
    Embeds (ends v) phys (js.flatMap (wires W f)) G L C p ∧
    out f = unite input K ((js.flatMap (wires W f)).flatMap p)

omit [DecidableEq J] in
theorem selected (geo : ClusterLaw.Geometry phys G js v S q h a)
    (r : ∀ j ∈ js, Eligible (n j) N W T)
    (hw : 0 < W) (ht : 0 < T) (host : Pad.AllShort phys G h D L C)
    (capacity : q*(a*(56*W)) ≤ D) :
    ∃ out, Algorithm phys input K G js v W T L C out := by
  classical
  have he (f : ClusterLaw.Draw n) : ∃ p, Pass W T js f →
      Embeds (ends v) phys (js.flatMap (wires W f)) G L C p := by
    by_cases hc : Pass W T js f
    · have cov := cover geo hw ht r hc
      have hs : ∀ z ∈ js.flatMap (wires W f), AtMost phys G h (ends v z) := by
        intro z hz
        obtain ⟨j,hj,hz⟩ := List.mem_flatMap.mp hz
        exact cov.short j hj z hz
      obtain ⟨p,hp⟩ := host _ _ _ cov.unique hs (fun x => Nat.le_trans
        (JointCover.budget cov.overlap cov.degree x) capacity)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨fun _ => [],fun h => False.elim (hc h)⟩
  exact ⟨fun f => unite input K ((js.flatMap (wires W f)).flatMap (Classical.choose (he f))),
    fun f hf => ⟨_,Classical.choose_spec (he f) hf,rfl⟩⟩

theorem fdspanner (geo : ClusterLaw.Geometry phys G js v S q h a)
    (r : ∀ j ∈ js, Eligible (n j) N W T) (hp : 0 < N) (hj : js.length ≤ N*N)
    (hw : 0 < W) (ht : 0 < T) (host : Pad.AllShort phys G h D L C)
    (capacity : q*(a*(56*W)) ≤ D)
    (hv : ∀ x, x ∈ nodes) (nd : input.Nodup) (split : Host.Split input K G)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (hm : 1 < m) (hs : nodes.length ≤ m^(20*u))
    (hk : fault*(m*(C*WalkMix.costLimit N (40*T) 32)) ≤ W) (hf : 1 ≤ fault)
    (hc : 0 < C*WalkMix.costLimit N (40*T) 32) (hr : 1 ≤ (40*T+40*T)*L) :
    (∃ out, Algorithm phys input K G js v W T L C out) ∧
    ∀ out, Algorithm phys input K G js v W T L C out →
      safe ((draws n W js).map out) (fun H =>
        Rounding.result phys input H fault (((40*T+40*T)*L)^(40*u+2))
          (K.length + nodes.length*(q*(a*(56*W)))*L)) (N^4) := by
  refine ⟨selected geo r hw ht host capacity,?_⟩
  intro out ho
  apply (all r hp hj).map
  intro f h
  obtain ⟨p,he,eq⟩ := ho f h
  rw [eq]
  exact Rounding.transfer hv nd inj split (cover geo hw ht r h) hm hs hk hf hc hr he
end Mixed

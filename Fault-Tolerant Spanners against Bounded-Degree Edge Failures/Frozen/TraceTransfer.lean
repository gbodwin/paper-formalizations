prelude
import LogRange
namespace TraceBound
open LocalGraph JointCover Lottery
variable {n N W T L C : Nat} {U F J : Type} [DecidableEq U] [DecidableEq F] [DecidableEq J]
  {phys : F → U × U} {v : V n → U} {G K input : List F}

def IncidentHost (phys : F → U × U) (v : V n → U) (G : List F) (W L C : Nat) :=
  ∀ ds : List (E n), ds.Nodup → (∀ e ∈ ds, e.1.val < e.2.val) →
    (∀ x, load id ds x ≤ W) → ∃ p, Embeds (Pad.via v id) phys ds G L C p

omit [DecidableEq U] in
theorem incident (host : IncidentHost phys v G W L C) :
    ∃ out, Algorithm phys v G W L C out := by
  classical
  have he (f : State n) : ∃ p, Fits f W → Mapped phys v G f L C p := by
    by_cases h : Fits f W
    · obtain ⟨p,hp⟩ := host _ (simple f) (fun _ h => (edge_order h).1) h
      exact ⟨p,fun _ => hp⟩
    · exact ⟨fun _ => [],fun e => False.elim (h e)⟩
  exact ⟨fun f => union G f (Classical.choose (he f)),fun f hf => ⟨_,Classical.choose_spec (he f) hf,rfl⟩⟩

theorem local_call (r : LogRange n N W T) (nd : G.Nodup)
    (inj : ∀ x y, v x = v y → x = y) (host : IncidentHost phys v G W L C) :
    (∃ out, Algorithm phys v G W L C out) ∧
    ∀ out, Algorithm phys v G W L C out →
      safe ((samples n (sampler n W)).map out)
        (fun H => WalkMix.Quality phys v G H W L C (20*T) 32) (N^6) := by
  refine ⟨incident host,?_⟩
  intro out ho
  apply (log_supply r).map
  rintro f ⟨_,_,reg,s,a⟩
  obtain ⟨p,hp,eq⟩ := ho f (WalkMix.fits reg)
  rw [eq]
  obtain ⟨q,w,_⟩ := r.setup
  exact WalkMix.quality (by have := w.low;omega) reg s a nd inj hp

variable {nodes : List U} {v' : J → V n → U} {js : List J} {S : J → U → Bool}
  {q h a m u fault : Nat}

theorem fdspanner (r : LogRange n N W T)
    (geo : WalkMix.Geometry phys G js v' S q h a)
    (host : Pad.AllShort phys G h (q*(a*W)) L C)
    (hv : ∀ x, x ∈ nodes) (nd : input.Nodup) (split : Host.Split input K G)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (hm : 1 < m) (hs : nodes.length ≤ m^(20*u))
    (hk : fault*(m*(C*WalkMix.costLimit n (20*T) 32)) ≤ W) (hf : 1 ≤ fault)
    (hc : 0 < C*WalkMix.costLimit n (20*T) 32) (hr : 1 ≤ (20*T+20*T)*L) :
    (∃ out, WalkMix.Joint phys input K G js v' W (20*T) 32 L C out) ∧
    ∀ out, WalkMix.Joint phys input K G js v' W (20*T) 32 L C out →
      safe ((samples n (sampler n W)).map out) (fun H =>
        Rounding.result phys input H fault (((20*T+20*T)*L)^(40*u+2))
          (K.length + nodes.length*(q*(a*W))*L)) (N^6) := by
  obtain ⟨z,w,_⟩ := r.setup
  have hn : 0 < n := by have := w.low;omega
  exact ⟨WalkMix.selected hn geo host,fun _ ho =>
    WalkMix.finite_joint hn geo (log_supply r) hv nd split inj hm hs hk hf hc hr ho⟩
end TraceBound

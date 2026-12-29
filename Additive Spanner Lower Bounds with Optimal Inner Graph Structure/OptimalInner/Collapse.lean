import OptimalInner.Reduced
import OptimalInner.Clique

/-! Lift a pruned outer graph to a bundle. A completed crossing fixes
both ports when its ordered pair of outer endpoints is known. -/
namespace OptimalInner.Pipe
open Outer

variable {V : Type} {a r : ℤ} {D : Finset (ℤ × ℤ)}
variable {m n l : ℕ} {x z : V} {B : Bundle V} {R : V → V → Prop}

theorem single_of_ports
    (outgoing : Set.InjOn B.tail (B.active : Set Arc))
    (incoming : Set.InjOn B.head (B.active : Set Arc))
    (sep : ∀ e ∈ B.active, ∀ f ∈ B.active, B.tail e ≠ B.head f) : Single B := by
  rintro x y z ⟨e,he,eq⟩ ⟨f,hf,eq'⟩
  rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases eq' with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · exact (sep f hf e he h.symm).elim
  · rw [incoming he hf h]
  · rw [outgoing he hf h]
  · exact (sep e he f hf h).elim

structure Over (B : Bundle V) (π : V → Vertex) (a r : ℤ) (D : Finset (ℤ × ℤ)) : Prop where
  arcsEq : B.active = arcs a r D
  left : ∀ e, π (B.tail e) = e.1
  right : ∀ e, π (B.head e) = advance e.1 e.2
  unique : Single B

namespace Over
variable {π : V → Vertex}

theorem collapse (g : Over B π a r D) (p : Cross B x z) : Edge a r D (π x) (π z) := by
  obtain ⟨⟨v,w⟩,he,eq⟩ := p
  rw [g.arcsEq] at he
  rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [g.left,g.right]; exact Or.inl ⟨_,he,rfl⟩
  · rw [g.right,g.left]; exact Or.inr ⟨_,he,rfl⟩

theorem recover (g : Over B π a r D) (hr : 0 < r) (ha : 8*r ≤ a) (hd : Valid r D)
    (p : Cross B x z) {e : Arc} (active : e ∈ B.active)
    (hx : π x = e.1) (hz : π z = advance e.1 e.2) :
    x = B.tail e ∧ z = B.head e := by
  obtain ⟨f,hf,eq⟩ := p
  rw [g.arcsEq] at active hf
  have inj : Set.InjOn endpointsOf (arcs a r D : Set Arc) :=
    Finset.card_image_iff.mp (count_undirected hr ha hd)
  rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [g.left] at hx
    rw [g.right] at hz
    have ef : f = e := inj hf active (by unfold endpointsOf; rw [hz,hx])
    subst f
    exact ⟨rfl,rfl⟩
  · rw [g.right] at hx
    rw [g.left] at hz
    have hf' : f.1.z < (advance f.1 f.2).z := z_inc hr (arc_info hr ha hd hf).2.2
    have he' : e.1.z < (advance e.1 e.2).z := z_inc hr (arc_info hr ha hd active).2.2
    rw [hx] at hf'
    rw [← hz] at he'
    exact (lt_asymm hf' he').elim

theorem flat (same : ∀ u v, R u v → π u = π v)
    (w : Travel R x z n) : π x = π z := by
  induction n generalizing x with
  | zero => obtain ⟨_,rfl,rfl,-⟩ := w; rfl
  | succ n ih =>
    obtain ⟨_,e,t⟩ := Travel.cons_iff.mp w
    exact (same _ _ e).trans (ih t)

theorem projected (g : Over B π a r D) (same : ∀ u v, R u v → π u = π v)
    (s : Sections B R x z m l n) :
    Runs (Edge a r D) (fun i => π (s.enter i)) m ∧
    π (s.enter 0) = π x ∧ π (s.enter m) = π z := by
  refine ⟨?_,by rw [s.first],(flat same (s.inner m le_rfl)).trans (congrArg π s.last)⟩
  intro i hi
  dsimp only
  rw [flat same (s.inner i hi.le)]
  exact g.collapse (s.cross i hi)

theorem discounted {K : Type} [DecidableEq K] {F : V → V → K → Prop}
    (g : Over B π a r D) (same : ∀ x y k, F x y k → π x = π y)
    {support : Finset K} (w : Log B F (.inl x) (.inl z) n support) :
    ∃ q, Travel (Edge a r D) (π x) (π z) q ∧ B.ψ*q+support.card ≤ n := by
  let P := fun u k => ∃ j, Travel (Edge a r D) (π u) (π z) j ∧ B.ψ*j ≤ k
  have cl : B.Closed P := by
    constructor
    · rintro u k k' le ⟨j,t,h⟩
      exact ⟨j,t,h.trans le⟩
    · rintro e he b ⟨j,t,h⟩
      exact ⟨j+1,Travel.prepend (g.collapse ⟨e,he,Or.inr ⟨rfl,rfl⟩⟩) t,
        by rw [Nat.mul_succ]; omega⟩
    · rintro e he b ⟨j,t,h⟩
      exact ⟨j+1,Travel.prepend (g.collapse ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩) t,
        by rw [Nat.mul_succ]; omega⟩
  have free : ∀ u v k, F u v k → ∀ b, P v b → P u b := by
    intro u v k e b h
    unfold P at *
    rwa [same _ _ _ e]
  have start : P z 0 := ⟨0,Travel.stay _ _,by simp⟩
  obtain ⟨b,reach,le⟩ := Log.discount cl free w start
  change P x b at reach
  obtain ⟨j,t,h⟩ := reach
  exact ⟨j,t,by omega⟩

end Over
end OptimalInner.Pipe

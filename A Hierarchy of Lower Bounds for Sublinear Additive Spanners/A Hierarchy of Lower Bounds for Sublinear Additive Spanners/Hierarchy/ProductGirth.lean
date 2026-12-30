import Hierarchy.WireGirth
set_option autoImplicit false
namespace Hierarchy.High
open scoped Classical
open Upper Product
noncomputable section
variable {P Q V S X : Type} {d t r γ : ℕ}
variable {B : Block P Q V d t} {F : Track B.ask S X (r+1)} {hp : 0 < r*t}
variable {W : Finset (Node P V X r t)} 

def slot (P : Type) (t : ℕ) (i : Fin (r+2)) (x : X) (a : V) : Node P V X r t :=
  .inl (i,x,some a)

theorem inside {a b : Stage X V r} (len : 2 ≤ r*t)
    (e : edges B F (.inl a) (.inl b)) :
    ∃ i : Fin (r+2), ∃ x u v, a = (i,x,some u) ∧ b = (i,x,some v) ∧
      (B.masked (fun _ => True)).adj u v := by
  generalize h : (Sum.inl a : Node P V X r t) = z at e
  generalize k : (Sum.inl b : Node P V X r t) = y at e
  cases e with
  | @inner i hi x u v g =>
    refine ⟨index r i,x,u,v,Sum.inl.inj h,Sum.inl.inj k,?_⟩
    unfold Block.orient at g
    split at g
    · exact Or.inl ⟨g,fun _ _ => trivial⟩
    · exact Or.inr ⟨g,fun _ _ => trivial⟩
  | @bridge w _ j hj =>
    by_cases e : j = 0
    · subst j;simp [along,show 1 < r*t by omega] at k
    simp [along,e,hj] at h

theorem both {a b : Stage X V r} (len : 2 ≤ r*t)
    (e : (net B F hp).adj (.inl a) (.inl b)) :
    ∃ i : Fin (r+2), ∃ x u v, a = (i,x,some u) ∧ b = (i,x,some v) ∧
      (B.masked (fun _ => True)).adj u v := by
  rcases e with e|e
  · exact inside (B := B) (F := F) len e.1
  obtain ⟨i,x,u,v,ha,hb,p⟩ := inside (B := B) (F := F) len e.1
  exact ⟨i,x,v,u,hb,ha,(B.masked _).symm p⟩

theorem product_high [Fintype V] (g : Girth (B.masked (fun _ => True)) γ)
    (F : Track B.ask S X (r+1)) (hp : 0 < r*t) (len : 2*γ+2 ≤ r*t) :
    Girth (net B F hp) γ := by
  apply high_of_lower
  intro W h m
  by_contra! small
  have stage (z : Node P V X r t) (u : z ∈ W) : ∃ a, z = .inl a := by
    rcases z with a|⟨w,j⟩
    · exact ⟨_,rfl⟩
    have := wire_size h u
    omega
  obtain ⟨z,mz⟩ := m
  obtain ⟨a,rfl⟩ := stage _ mz
  obtain ⟨y,my,e,_⟩ := h _ mz (.inl a)
  obtain ⟨b,rfl⟩ := stage _ my
  obtain ⟨i,x,u,v,rfl,rfl,_⟩ := both (by omega) e
  let f := slot (V := V) P t i x
  let U := Finset.univ.filter fun a => f a ∈ W
  have inj : Function.Injective f := by intro a b eq;simpa [f,slot] using eq
  have inc : U.image f ⊆ W := by
    intro z hz
    obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp m).2
  have hc := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ inj] at hc
  have ne : U.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mz⟩⟩
  have thick : Thick (B.masked (fun _ => True)) U := by
    intro a ma b
    obtain ⟨c,mc,e,z⟩ := h (f a) (Finset.mem_filter.mp ma).2 (f b)
    obtain ⟨c,rfl⟩ := stage _ mc
    obtain ⟨j,w,a',b',he,rfl,k⟩ := both (by omega) e
    change (i,x,some a) = (j,w,some a') at he
    obtain ⟨rfl,h'⟩ := Prod.mk.inj he
    have ee : a = a' := Option.some.inj (Prod.mk.inj h').2
    have ew := (Prod.mk.inj h').1
    subst w
    subst a'
    exact ⟨b',Finset.mem_filter.mpr ⟨Finset.mem_univ _,mc⟩,k,fun eq => z (congrArg f eq)⟩
  exact small.not_ge ((lower g thick ne).trans hc)
end
end Hierarchy.High

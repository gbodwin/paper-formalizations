import Through
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Hierarchy.High Finset
variable {G : Graph (Expanded F J t V)} {W : Finset (Expanded F J t V)}
  {E : Local F J V}
  (sub : ∀ x y, G.adj x y → graph F J P t E x y)

include sub in
theorem inheritGirth [Fintype V] (ht : 2≤t) (size : 2*γ+1≤t)
    {H : Graph V} (g : Upper.Girth H γ)
    (lim : ∀ i x u v, u≠v → E i x u v → H.adj u v) : Upper.Girth G γ := by
  apply high_of_lower
  intro W h m
  by_contra! sm
  have obs {u v : Expanded F J t V} := inside F J P sub h (by omega) ht (u:=u) (v:=v)
  obtain ⟨z,mz⟩ := m
  obtain ⟨y,my,e,_⟩ := h _ mz z
  obtain ⟨i,x,u,v,rfl,rfl,_⟩ := obs mz my e
  let f := cell F J (t:=t) (V:=V) i x
  let U := Finset.univ.filter fun a => f a ∈ W
  have inj : Function.Injective f := by intro a b eq;simpa [f,cell] using eq
  have inc : U.image f ⊆ W := by
    intro z hz
    obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp m).2
  have hc := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ inj] at hc
  have ne : U.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mz⟩⟩
  have thick : Thick H U := by
    intro a ma b
    obtain ⟨c,mc,e,z⟩ := h (f a) (Finset.mem_filter.mp ma).2 (f b)
    obtain ⟨j,w,a',b',he,rfl,k⟩ := obs (Finset.mem_filter.mp ma).2 mc e
    simp only [f,cell,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    have p : a≠b' := fun eq => G.noLoop _ (by simpa [f,eq] using e)
    refine ⟨b',Finset.mem_filter.mpr ⟨Finset.mem_univ _,mc⟩,?_,fun eq => z (congrArg f eq)⟩
    exact k.elim (lim _ _ _ _ p) (fun y => H.symm (lim _ _ _ _ p.symm y))
  exact sm.not_ge ((High.lower g thick ne).trans hc)

variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (p : Label F ≃ X) (s : Label J ≃ Y)
  (B : Basis V left right A d r)

variable [Inhabited V] (L : Floor B h)
  (a : ∀ x, P.left x = left (p x)) (b : ∀ y, P.right y = right (s y))
  (hl : 2≤l) (ht : 0<t) (lo : h ≤ d) (slack : (2*l-1)*(d+2*r-h)≤2*t)

include L lo slack a b hl ht in
theorem promoteHigh [Fintype V] (g : Upper.Girth (masked B (fun _ => True)) γ)
    (t1 : 2≤t) (t2 : 2*γ+1≤t) :
    Upper.Girth (masked (promote F J P p s B L lo slack a b hl ht) (fun _ => True)) γ := by
  refine inheritGirth F J P (E:=inner F J p s B (fun _ => True)) (fun _ _ z => z.1) t1 t2 g ?_
  intro i x u v ne e
  exact ⟨B.mono (gate F J p s (fun _ => True) i x) _ (fun _ _ => trivial) u v e,ne⟩
end Tower
end

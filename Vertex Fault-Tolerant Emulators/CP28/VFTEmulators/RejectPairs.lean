import VFTEmulators.RejectPrior
namespace VFTEmulators.Reject
open Finset VFTEmulators.Inter Chrono FilterFan
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] {S : Graph V}
  {d f τ : ℕ} {x y u v z : V}

variable (D : View V S 3)
structure triple (x u v y : V) : Prop where
  a : Adj D.G x u
  c : Adj D.G u v
  b : Adj D.G v y
  la : D.rank s(x,u) < D.rank s(u,v)
  lb : D.rank s(v,y) < D.rank s(u,v)
  dist : [D.π x,D.π u,D.π v,D.π y].Nodup
  avoid : ∀ e ∈ [s(x,u),s(u,v),s(v,y)], Disjoint {D.π x,D.π u,D.π v,D.π y} (D.F e)

variable [Fintype V]
theorem old (τ : ℕ) (W A : Finset V) (sep : Disjoint W A)
    (prev : ∀ w ∈ W, ∀ a ∈ A, triple D x w a y ∧ D.rank s(w,a) < D.rank s(u,v)) :
    W.card * A.card ≤ (earlier D τ 2 s(u,v) (D.π x,D.π y)).card := by
  let key := fun z : V × V => D.rank s(z.1,z.2)
  have inj : Set.InjOn key ↑(W ×ˢ A) := by
    rintro ⟨w,a⟩ h ⟨w',a'⟩ h' eq
    obtain ⟨hw,ha⟩ := mem_product.mp h
    obtain ⟨hw',ha'⟩ := mem_product.mp h'
    have e : s(w,a) = s(w',a') := D.inj (prev w hw a ha).1.c.2
      (prev w' hw' a' ha').1.c.2 eq
    rcases Sym2.eq_iff.mp e with t|t
    · exact Prod.ext t.1 t.2
    exact (disjoint_left.mp sep hw (t.1.symm ▸ ha')).elim
  rw [← card_product,← card_image_of_injOn inj]
  apply le_trans _ (card_image_le (f := time D))
  apply card_le_card
  intro r hr
  obtain ⟨⟨w,a⟩,m,rfl⟩ := mem_image.mp hr
  obtain ⟨hw,ha⟩ := mem_product.mp m
  obtain ⟨t,lt⟩ := prev w hw a ha
  obtain ⟨p,hp⟩ := (mem_filter.mp (entered D τ t.a t.c t.b t.la t.lb t.dist t.avoid)).2
  obtain ⟨hm,eq⟩ := mem_filter.mp hp
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hm,eq.trans_lt lt⟩,eq⟩

theorem violation {X Y W : Finset V} {A : V → Finset V}
    (idπ : D.π = id) (mx : d ≤ 2*X.card) (my : d ≤ 2*Y.card) (pos : 0 < d)
    (sep : ∀ y ∈ Y, Disjoint W (A y))
    (many : ∀ y ∈ Y, τ ≤ W.card * (A y).card)
    (prev : ∀ x ∈ X, ∀ y ∈ Y, ∀ w ∈ W, ∀ a ∈ A y,
      triple D x w a y ∧ D.rank s(w,a) < D.rank s(u,v))
    (final : ∀ x ∈ X, ∀ y ∈ Y, triple D x u v y) :
    d^2 < 4*3*(∑ uv ∈ psi D τ 2 s(u,v), (rejected D τ 2 s(u,v) uv).card) := by
  have one (x) (hx : x ∈ X) (y) (hy : y ∈ Y) :
      (x,y) ∈ psi D τ 2 s(u,v) ∧ 1 ≤ (rejected D τ 2 s(u,v) (x,y)).card := by
    have t := final x hx y hy
    have h := entered D τ t.a t.c t.b t.la t.lb t.dist t.avoid
    have q := (many y hy).trans (old D τ W (A y) (sep y hy) (prev x hx y hy))
    rw [idπ] at h q
    obtain ⟨p,m⟩ := (mem_filter.mp h).2
    exact ⟨h,card_pos.mpr ⟨p,lost D m q⟩⟩
  have sub : X ×ˢ Y ⊆ psi D τ 2 s(u,v) := by
    rintro ⟨x,y⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    exact (one x a y b).1
  have n : X.card*Y.card ≤ ∑ uv ∈ psi D τ 2 s(u,v), (rejected D τ 2 s(u,v) uv).card := by
    rw [← card_product]
    apply le_trans _ (sum_le_sum_of_subset sub)
    rw [← mul_one (X ×ˢ Y).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    rintro ⟨x,y⟩ m
    obtain ⟨a,b⟩ := mem_product.mp m
    exact (one x a y b).2
  nlinarith only [Nat.mul_le_mul mx my,n,Nat.mul_pos pos pos]

end
end VFTEmulators.Reject

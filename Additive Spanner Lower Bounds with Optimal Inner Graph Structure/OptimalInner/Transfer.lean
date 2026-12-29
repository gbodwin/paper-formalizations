import OptimalInner.PrivateProduct

/-! Pages 29–30. Transfer the private-edge budget to stretch for an
arbitrary finite set of retained undirected edges. The changed-crossing
case is separated as an explicit obligation. -/
namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe

variable {m ν f d ψ k δ C : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {p : Label} {s : Saved m ν}

def Kept (G : Graph (Point (Base m ν))) (s : Saved m ν) (u v : Point (Base m ν)) :=
  G.adj u v ∧ ({u,v} : Finset (Point (Base m ν))) ∈ s

theorem free_pipes (g : Good m ν f d ψ a r c h) {n : ℕ} {x y : Base m ν}
    (w : Travel (Kept (graph A g) s) (.inl x) (.inl y) n) :
    Travel ((pipes A a r d g.pipe).Edge (Allowed A a r f d s)) (.inl x) (.inl y) n := by
  refine Travel.map (R := Kept (graph A g) s) id ?_ w
  rintro u v ⟨cross | ⟨x,y,rfl,rfl,e⟩,mem⟩
  · exact Or.inl cross
  · exact Or.inr ⟨x,y,rfl,rfl,e,mem⟩

theorem many_missing (g : Good m ν f d ψ a r c h)
    (ec : c = 4*(m : ℤ)^3) (eh : h+1 = ν) (lg : d*m^3 ≤ ν)
    (ep : (m : ℤ)^2*ψ = (ν : ℤ)^3) (hk : a ≤ 8*r*k) (budget : 1319141376*C ≤ m)
    (few : s.card ≤ C*(graph A g).nodes.card) :
    ∃ p ∈ family a r (labels c h), k ≤ 2*(broken s (privateEdge (k := k) (f := f) A) p).card := by
  have hm : 0 < (m : ℤ) := by exact_mod_cast g.inner.mpos
  have hn : 0 < (ν : ℤ) := by exact_mod_cast Attach.nu_pos g.inner
  have hl := core_lower hm hn ec eh g.hp g.rad g.large (Attach.square g.inner) hk
  have hu := order_upper A g ec eh lg ep
  have hb : 1319141376*(C : ℤ) ≤ m := by exact_mod_cast budget
  have bp := twice_budget hm (Int.natCast_nonneg _) hb hu hl
  have card : 2*(C*(graph A g).nodes.card) ≤ (family a r (labels c h)).card*k*f := by
    rw [← Nat.mul_assoc]
    exact_mod_cast bp
  have hf : 0 < f := by
    have hz := Attach.square g.inner
    have := sq_pos_of_pos hn
    by_contra! fail
    rw [show f = 0 by omega,Nat.cast_zero,mul_zero] at hz
    omega
  have nonempty : (family a r (labels c h)).Nonempty := by
    apply Finset.card_pos.mp
    have ha : 0 < a := by have := g.large; have := g.rp; omega
    have hpos := mul_pos (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos g.rp))
      (mul_pos g.cp (sq_pos_of_pos (show 0 < h+1 by have := g.hp; omega)))
    have := (path_bounds g.cp g.hp g.rad g.large).1
    omega
  exact private_budget _ _ _ nonempty hf (private_product A g)
    ((Nat.mul_le_mul_left 2 few).trans card)

def Rigid (g : Good m ν f d ψ a r c h) (k δ : ℕ) :=
  ∀ s : Saved m ν, ∀ p ∈ family a r (labels c h), ∀ b l n : ℕ,
    ∀ t : SectionsOf A g s p k b l n,
      n ≤ k*(Attach.length m ν f d+ψ)+δ →
        b = k ∧ ∀ i ≤ b, (t.enter i).1 = atV p (i+1)

theorem transfer (g : Good m ν f d ψ a r c h)
    (ec : c = 4*(m : ℤ)^3) (eh : h+1 = ν) (lg : d*m^3 ≤ ν)
    (ep : (m : ℤ)^2*ψ = (ν : ℤ)^3)
    (hk : a ≤ 8*r*k) (fit : 4*r*((k : ℤ)+1) ≤ a) (budget : 1319141376*C ≤ m)
    (gap : 2*δ < k) (rigid : Rigid A g k δ)
    (few : s.card ≤ C*(graph A g).nodes.card) :
    ∃ x y L, Travel (graph A g).adj x y L ∧
      ∀ n, Travel (Kept (graph A g) s) x y n → L+δ < n := by
  obtain ⟨p,hd,lost⟩ := many_missing A g ec eh lg ep hk budget few
  have le : k+1 ≤ steps a r p := by
    have h' := le_of_mul_le_mul_left (fit.trans (family_iff.mp hd).2)
      (show 0 < 4*r by have := g.rp; omega)
    omega
  have ref := segment A g hd 1 k (by decide) (by omega)
  rw [Nat.add_comm 1 k] at ref
  refine ⟨_,_,_,ref,?_⟩
  intro n w
  by_contra! short
  have h := free_pipes A g w
  obtain ⟨b,l,u,cost,plan⟩ := Pipe.reduce (over A a r d g.pipe).unique
    (allowed_sym A s) h
  obtain ⟨t⟩ := pack plan
  obtain ⟨rfl',path⟩ := rigid s p hd b l u t (cost.trans short)
  subst b
  have := same_cost A g hd le t path
  omega

end OptimalInner.Obstacle

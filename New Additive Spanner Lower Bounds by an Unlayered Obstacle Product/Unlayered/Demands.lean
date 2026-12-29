import Unlayered.Grid

namespace Unlayered.Grid
open SimpleGraph Base Finset
noncomputable section
open scoped Classical

variable {w h r : ℕ} {W : Finset Vec}
abbrev Source (w h r : ℕ) := {s : Cell w h // Start r s}
abbrev Index (w h r : ℕ) (W : Finset Vec) := Source w h r × ↥W

def sourceEquiv (hw : 4*(r : ℤ) ≤ w) :
    Source w h r ≃ Fin (r/2) × Fin (h/2) where
  toFun s :=
    (⟨s.val.1.val,by have := s.property.1; unfold x at this; omega⟩,
     ⟨s.val.2.val,by have := s.property.2; unfold y at this; omega⟩)
  invFun s := ⟨(⟨s.1.val,by omega⟩,⟨s.2.val,by omega⟩),by
    simp only [Start,x,y]
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count (hg : Conditions w h r W) :
    Fintype.card (Index w h r W) = (r/2)*(h/2)*W.card := by
  rw [Fintype.card_prod,Fintype.card_congr (sourceEquiv (h := h) hg.wide)]
  simp [Fintype.card_prod]

variable (hg : Conditions w h r W)
def len (a : Index w h r W) : ℕ :=
  Classical.choose (canonical hg a.1.property a.2.property)

def target (a : Index w h r W) : Cell w h :=
  Classical.choose (Classical.choose_spec (canonical hg a.1.property a.2.property))

theorem spec (a : Index w h r W) :
    ∃ p : (graph w h r W).Walk a.1.val (target hg a),
      OnRay a.1.val a.2.val (len hg a) (target hg a) ∧ p.length = len hg a ∧
      0 < len hg a ∧ (w : ℤ)-r ≤ x (target hg a) ∧ (w : ℤ) < x (target hg a) + a.2.val.1 ∧
      (w : ℤ) ≤ 2*(len hg a : ℤ)*r ∧ (len hg a : ℤ)*r ≤ 2*w ∧
      ∀ q : (graph w h r W).Walk a.1.val (target hg a), q.length ≤ len hg a → q = p :=
  Classical.choose_spec (Classical.choose_spec (canonical hg a.1.property a.2.property))

def demand (a : Index w h r W) := (a.1.val, target hg a)

theorem demand_injective : Function.Injective (demand hg) := by
  rintro ⟨s,u⟩ ⟨t,v⟩ he
  have hs : s.val = t.val := congrArg Prod.fst he
  have ht : target hg (s,u) = target hg (t,v) := congrArg Prod.snd he
  have heq := Subtype.ext hs
  subst t
  obtain ⟨p,⟨hx,hy⟩,hp,hp',_,_,_,_,hmin⟩ := spec hg (s,u)
  obtain ⟨q,⟨hx',hy'⟩,hq,_,_,_,_,_,hmin'⟩ := spec hg (s,v)
  have eq : len hg (s,u) = len hg (s,v) := by
    have hne : ∀ {z : Cell w h} (f : (graph w h r W).Walk s.val z) (k : ℕ),
        f.length = k → (∀ g : (graph w h r W).Walk s.val z, g.length ≤ k → g = f) →
        (graph w h r W).dist s.val z = k := by
      intro z f k hf hh
      have hr : (graph w h r W).Reachable s.val z := ⟨f⟩
      obtain ⟨g,hg'⟩ := hr.exists_walk_length_eq_dist
      have hge := hh g (hg'.le.trans ((dist_le f).trans hf.le))
      rw [← hg',hge,hf]
    rw [← hne p _ hp hmin,← hne q _ hq hmin',ht]
  rw [ht,eq] at hx hy
  have hk : (len hg (s,v) : ℤ) ≠ 0 := by omega
  have h₁ : u.val.1 = v.val.1 :=
    mul_left_cancel₀ hk (add_left_cancel (hx.symm.trans hx'))
  have h₂ : u.val.2 = v.val.2 :=
    mul_left_cancel₀ hk (add_left_cancel (hy.symm.trans hy'))
  exact Prod.ext rfl (Subtype.ext (Prod.ext h₁ h₂))

def pairs := Finset.univ.image (demand hg)

theorem pair_count : (pairs hg).card = (r/2)*(h/2)*W.card := by
  rw [pairs,card_image_of_injective _ (demand_injective hg),card_univ,count hg]

end
end Unlayered.Grid

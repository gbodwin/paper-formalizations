import Unlayered.GridEdges

namespace Unlayered.InnerGrid
open Inner Base Grid Finset
noncomputable section
open scoped Classical
variable {c w h : ℕ}

def vec (c : ℕ) (i : Fin c) : Vec :=
  (X ((c : ℤ)^102) c (i.val+1),Y c (i.val+1))

def W (c : ℕ) : Finset Vec := univ.image (vec c)

theorem vec_inj (c : ℕ) : Function.Injective (vec c) := by
  intro i j he
  have hx := congrArg Prod.fst he
  simp only [vec,X] at hx
  apply Fin.ext
  omega

theorem card (c : ℕ) : (W c).card = c := by
  rw [W,card_image_of_injective _ (vec_inj c),card_univ,Fintype.card_fin]

theorem exact_set (c : ℕ) : (W c : Set Vec) = innerSet (c^102 : ℤ) c := by
  ext u
  change u ∈ W c ↔ _
  rw [W,mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨i.val+1,by unfold Valid; omega,rfl⟩
  · rintro ⟨j,⟨ha,hb⟩,rfl⟩
    refine ⟨⟨(j-1).toNat,by omega⟩,mem_univ _,?_⟩
    simp only [vec,show ((j-1).toNat : ℤ)+1 = j by omega]

theorem cond (hc : 2 ≤ c) (hw : 4*c^102 ≤ w) (hh : 4*w ≤ h*c^100) :
    Conditions w h (c^102 : ℕ) (W c) := by
  rw [exact_set,Nat.cast_pow]
  have hc' : 2 ≤ (c : ℤ) := by omega
  have hr := radius hc'
  have hr' : 2*(c : ℤ) ≤ (c : ℤ)^102 := by linarith [sq_nonneg (c : ℤ)]
  refine ⟨by exact_mod_cast hw,?_,Unlayered.Base.strong_of_exposed ?_⟩
  · rintro _ ⟨j,hj,rfl⟩
    obtain ⟨h₁,h₂⟩ := X_bounds hj hr'
    obtain ⟨h₃,h₄⟩ := Y_bounds hj
    refine ⟨h₁,h₂,h₃,?_⟩
    dsimp only
    have ha : 4*(w : ℤ) ≤ (h : ℤ)*(c : ℤ)^100 := by exact_mod_cast hh
    have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg (c : ℤ))
    rw [mul_assoc (h : ℤ),← pow_add,show 100 + 2 = 102 by rfl] at hb
    have hd := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg h)
    have he := mul_le_mul_of_nonneg_left h₄ (Int.natCast_nonneg w)
    linarith only [hb,hd,he]
  · rintro _ ⟨j,hj,rfl⟩
    exact ⟨_,_,innerExposes hr' hj⟩

theorem generated_inner :
    Uses (graph w h (c^102 : ℕ) (W c)) x y ((c : ℤ)^102) c := by
  intro u v e
  have hh := Grid.generated e
  rw [exact_set] at hh
  rcases hh with ⟨j,hj,he⟩|⟨j,hj,he⟩
  · exact ⟨j,hj,.inl (Prod.mk.inj he)⟩
  · obtain ⟨ha,hb⟩ := Prod.mk.inj he
    exact ⟨j,hj,.inr ⟨by omega,by omega⟩⟩

variable (hg : Conditions w h (c^102 : ℕ) (W c))

theorem count_pairs : (pairs hg).card = (c^102/2)*(h/2)*c := by
  rw [pair_count,card]

theorem equal_x (hd : ∀ v ∈ W c, v.1 ∣ (w : ℤ) - (c : ℤ)^102/2)
    (a : Index w h (c^102) (W c)) :
    x (target hg a) - x a.1.val = (w : ℤ) - (c : ℤ)^102/2 := by
  obtain ⟨_,⟨hx,_⟩,_,_,_,hm,_⟩ := spec hg a
  have hw : x (target hg a) ≤ w := by unfold x; omega
  have hs : 1 ≤ x a.1.val := by unfold x; omega
  have he := horizontal (w := w) (k := len hg a) hs a.1.property.1
    (hg.shape _ a.2.property).1 (by rw [Nat.cast_pow]; exact hd _ a.2.property)
    (by omega) (by linarith only [hm,hx])
  rw [Nat.cast_pow] at he
  omega

/-- For the same direction, equal horizontal displacement forces the
same number of steps and hence equal vertical displacement. -/
theorem translate (hd : ∀ v ∈ W c, v.1 ∣ (w : ℤ) - (c : ℤ)^102/2)
    (a b : Index w h (c^102) (W c)) (he : a.2 = b.2) :
    len hg a = len hg b ∧
    x (target hg a)-x a.1.val = x (target hg b)-x b.1.val ∧
    y (target hg a)-y a.1.val = y (target hg b)-y b.1.val := by
  have hx := (equal_x hg hd a).trans (equal_x hg hd b).symm
  obtain ⟨_,⟨ha,ha'⟩,_⟩ := spec hg a
  obtain ⟨_,⟨hb,hb'⟩,_⟩ := spec hg b
  have hp : 0 < b.2.val.1 := by
    have := (hg.shape _ b.2.property).1
    have := b.1.property.1
    have : 1 ≤ x b.1.val := by unfold x; omega
    omega
  rw [he] at ha ha'
  have hk : (len hg a : ℤ) = len hg b := mul_right_cancel₀ hp.ne' (by omega)
  rw [hk] at ha'
  exact ⟨by omega,hx,by omega⟩

end
end Unlayered.InnerGrid

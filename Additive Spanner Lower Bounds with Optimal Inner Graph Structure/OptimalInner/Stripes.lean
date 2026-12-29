import OptimalInner.Graph

/-! Pages 15–17. Literal closed intervals on the integral subfamily
r = 16 c³ h. Each stripe therefore has h+1 points. The interstripe
separation is at least 7r/(16c), with the original left endpoints. -/
namespace OptimalInner.Stripe

open OptimalInner.Outer

def radius (c h : ℤ) := 16*c^3*h
def stride (c h : ℤ) := 8*c^2*h
def entry (c h i j : ℤ) := 8*c^3*h + stride c h*i + j
def rows (c : ℤ) := Finset.Ico 0 c
def cols (h : ℤ) := Finset.Icc 0 h
def letters (c h : ℤ) : Finset ℤ :=
  (rows c ×ˢ cols h).image (fun p => entry c h p.1 p.2)
def labels (c h : ℤ) : Finset (ℤ × ℤ) :=
  (rows c ×ˢ (cols h ×ˢ cols h)).image (fun p =>
    (entry c h p.1 p.2.1,entry c h p.1 p.2.2))

variable {c h i j k l a : ℤ}

theorem row_mem : i ∈ rows c ↔ 0 ≤ i ∧ i < c := Finset.mem_Ico
theorem col_mem : j ∈ cols h ↔ 0 ≤ j ∧ j ≤ h := Finset.mem_Icc

theorem stride_large (hc : 0 < c) (hh : 0 < h) :
    8*h ≤ stride c h := by
  unfold stride
  have hp : 1 ≤ c^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hp hh.le]

theorem range_ok (hc : 0 < c) (hh : 0 < h)
    (hi : i ∈ rows c) (hj : j ∈ cols h) : allowed (radius c h) (entry c h i j) := by
  obtain ⟨hi,hi'⟩ := row_mem.mp hi
  obtain ⟨hj,hj'⟩ := col_mem.mp hj
  have hs := stride_large hc hh
  have sp : 0 ≤ stride c h := by omega
  have he : stride c h*c = 8*c^3*h := by unfold stride; ring
  unfold allowed radius entry
  constructor
  · linarith [mul_nonneg sp hi]
  · linarith [mul_le_mul_of_nonneg_left (show i+1 ≤ c by omega) sp]

theorem separation (hc : 0 < c) (hh : 0 < h)
    (hj : j ∈ cols h) (hl : l ∈ cols h) (hik : i < k) :
    7*c^2*h ≤ entry c h k l - entry c h i j := by
  have hs := stride_large hc hh
  have hp : 0 ≤ stride c h := by omega
  have he := mul_le_mul_of_nonneg_left (show i+1 ≤ k by omega) hp
  rw [mul_add,mul_one] at he
  unfold entry
  have hst : stride c h = 8*c^2*h := rfl
  linarith [(col_mem.mp hj).2,(col_mem.mp hl).1]

theorem entry_inj (hc : 0 < c) (hh : 0 < h)
    (hj : j ∈ cols h) (hl : l ∈ cols h) (eq : entry c h i j = entry c h k l) :
    i = k ∧ j = l := by
  have hp := stride_large hc hh
  unfold stride at hp
  rcases lt_trichotomy i k with e | e | e
  · linarith [separation hc hh hj hl e]
  · subst k
    exact ⟨rfl,add_left_cancel eq⟩
  · linarith [separation hc hh hl hj e]

theorem counts (hc : 0 < c) (hh : 0 < h) :
    ((letters c h).card : ℤ) = c*(h+1) ∧
    ((labels c h).card : ℤ) = c*(h+1)^2 := by
  have hr : ((rows c).card : ℤ) = c := by
    rw [rows,Int.card_Ico]; omega
  have hs : ((cols h).card : ℤ) = h+1 := by
    rw [cols,Int.card_Icc]; omega
  constructor
  · have eq : (letters c h).card = (rows c ×ˢ cols h).card := by
      apply Finset.card_image_iff.mpr
      intro p hp q hq e
      obtain ⟨e₁,e₂⟩ := entry_inj hc hh (Finset.mem_product.mp hp).2
        (Finset.mem_product.mp hq).2 e
      exact Prod.ext e₁ e₂
    rw [eq,Finset.card_product,Nat.cast_mul,hr,hs]
  · have eq : (labels c h).card = (rows c ×ˢ (cols h ×ˢ cols h)).card := by
      apply Finset.card_image_iff.mpr
      intro p hp q hq e
      obtain ⟨p₁,p₂⟩ := Finset.mem_product.mp (Finset.mem_product.mp hp).2
      obtain ⟨q₁,q₂⟩ := Finset.mem_product.mp (Finset.mem_product.mp hq).2
      have h₁ := entry_inj hc hh p₁ q₁ (Prod.mk.inj e).1
      have h₂ := entry_inj hc hh p₂ q₂ (Prod.mk.inj e).2
      exact Prod.ext h₁.1 (Prod.ext h₁.2 h₂.2)
    rw [eq,Finset.card_product,Finset.card_product,Nat.cast_mul,Nat.cast_mul,hr,hs,sq]

theorem valid (hc : 0 < c) (hh : 0 < h) : Valid (radius c h) (labels c h) := by
  rintro z hz
  obtain ⟨⟨i,j,k⟩,mem,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hi,mem⟩ := Finset.mem_product.mp mem
  obtain ⟨hj,hk⟩ := Finset.mem_product.mp mem
  exact ⟨range_ok hc hh hi hj,range_ok hc hh hi hk⟩

theorem alpha (c h : ℤ) : Alphabet (letters c h) (labels c h) := by
  rintro z hz
  obtain ⟨⟨i,j,k⟩,mem,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hi,mem⟩ := Finset.mem_product.mp mem
  obtain ⟨hj,hk⟩ := Finset.mem_product.mp mem
  exact ⟨Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,rfl⟩,
    Finset.mem_image.mpr ⟨(i,k),Finset.mem_product.mpr ⟨hi,hk⟩,rfl⟩⟩

theorem residue (hc : 0 < c) (hh : 0 < h) (i : ℤ) (hj : j ∈ cols h) :
    entry c h i j % stride c h = j := by
  have eq : entry c h i j = j + stride c h*(c+i) := by unfold entry stride; ring
  rw [eq,Int.add_mul_emod_self_left]
  obtain ⟨h₁,h₂⟩ := col_mem.mp hj
  exact Int.emod_eq_of_lt h₁ (by have := stride_large hc hh; omega)

def stripeCode (hc : 0 < c) (hh : 0 < h) : Code (labels c h) (cols h) where
  tag b z := (coord z.1 z.2 (!b)) % stride c h
  bound b z hz := by
    obtain ⟨⟨i,j,k⟩,mem,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hj,hk⟩ := Finset.mem_product.mp (Finset.mem_product.mp mem).2
    cases b
    · change entry c h i k % stride c h ∈ cols h
      rwa [residue hc hh _ hk]
    · change entry c h i j % stride c h ∈ cols h
      rwa [residue hc hh _ hj]
  separate b z z' hz hz' e f := by
    obtain ⟨⟨i,j,k⟩,mem,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨i',j',k'⟩,mem',rfl⟩ := Finset.mem_image.mp hz'
    obtain ⟨hj,hk⟩ := Finset.mem_product.mp (Finset.mem_product.mp mem).2
    obtain ⟨hj',hk'⟩ := Finset.mem_product.mp (Finset.mem_product.mp mem').2
    cases b
    · obtain ⟨rfl,rfl⟩ := entry_inj hc hh hj hj' e
      change entry c h i k % stride c h = entry c h i k' % stride c h at f
      rw [residue hc hh _ hk,residue hc hh _ hk'] at f
      rw [f]
    · obtain ⟨rfl,rfl⟩ := entry_inj hc hh hk hk' e
      change entry c h i j % stride c h = entry c h i j' % stride c h at f
      rw [residue hc hh _ hj,residue hc hh _ hj'] at f
      rw [f]

end OptimalInner.Stripe

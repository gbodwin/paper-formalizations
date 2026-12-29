import PublicGoods.TightLog
set_option autoImplicit false
noncomputable section
open Set Real
namespace PublicGoods.Scale
variable {ι : Type} [Fintype ι] [Nonempty ι] {E : Economy ι} {x z b : Vec ι} {d : ℝ}

omit [Fintype ι] [Nonempty ι] in
theorem mix {w : Vec ι} (hb : ∀ j, b j = x j*(1-w j)) (hp : ∀ j, 0 < x j)
    {i : ι} (hd : 0 < d) (hw : d < w i)
    (h : ∀ j, w i / exp (z i) ≤ w j / exp (z j)) :
    let y := (d/w i) • b + (1-d/w i) • x
    y ≤ row x d z i ∧ y i = row x d z i i := by
  have hi := hd.trans hw
  dsimp
  constructor
  · intro j
    have hj := (div_le_div_iff₀ (exp_pos _) (exp_pos _)).mp (h j)
    have he : d*exp (z j-z i) ≤ d/w i*w j := by
      rw [exp_sub]
      field_simp
      nlinarith
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hb j,row]
    linarith only [mul_le_mul_of_nonneg_left he (hp j).le]
  simp only [hb i,row,sub_self,exp_zero]
  field_simp
  ring

theorem safe (hx : x ∈ Box) (hp : ∀ i, 0 < x i)
    (hn : ∀ y ∈ Icc 0 x, ¬ ∀ i, E.u x i < E.u y i)
    (hd : 0 < d) (hz : Best E x d z) (k : ι) (hk : ∀ i, z i ≤ z k)
    (hb : b ∈ Icc 0 x) (hg : ∀ i, 0 < b i → E.u x i < E.u b i)
    (hs : ∀ i, d < 1-b i/x i) : b k = 0 := by
  by_contra hh
  have hb' : 0 < b k := lt_of_le_of_ne (hb.1 k) (Ne.symm hh)
  obtain ⟨y,hy,he⟩ := hz.shift k hk
  let w : Vec ι := fun j => 1-b j/x j
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset ι)
    (fun j => w j/exp (y j)) Finset.univ_nonempty
  have hm (j) := hi j (Finset.mem_univ _)
  have hl : w i < exp (y i) := by
    have h : w i/exp (y i) < 1 := by
      refine (hm k).trans_lt ?_
      rw [he,exp_zero,div_one]
      exact sub_lt_self _ (div_pos hb' (hp k))
    exact (div_lt_one (exp_pos _)).mp h
  have hw : d < w i := hs i
  have ht : log d < y i := (log_lt_iff_lt_exp hd).mpr (hw.trans hl)
  have hbpos : 0 < b i := by
    have h : 1-b i/x i < 1 := hl.trans_le (levels hd hy.1 i).2
    exact (div_pos_iff_of_pos_right (hp i)).mp (by linarith : 0 < b i/x i)
  have hrep (j : ι) : b j = x j*(1-w j) := by
    dsimp [w]
    rw [sub_sub_cancel,mul_div_cancel₀ _ (hp j).ne']
  obtain ⟨h1,h2⟩ := mix hrep hp hd hw hm
  have hpos := div_pos hd (hd.trans hw)
  have hle := ((div_lt_one (hd.trans hw)).mpr hw).le
  have hbox : b ∈ Box := ⟨hb.1,hb.2.trans hx.2⟩
  have h3 := E.own_mono ((convex_Icc _ _) hbox hx hpos.le
    (sub_nonneg.mpr hle) (by ring)) (row_box hx hd hy.1 i) h1 i h2
  have h4 := (E.conc i).2 hbox hx hpos.le (sub_nonneg.mpr hle) (by ring)
  have h5 : E.u (row x d y i) i ≤ E.u x i :=
    sub_nonpos.mp ((hy.tight hx hp hd i ht).trans (nonpos hx hd hy.1 hn))
  simp only [smul_eq_mul] at h4
  linarith only [h3,h4,h5,mul_lt_mul_of_pos_left (hg i hbpos) hpos]

end PublicGoods.Scale

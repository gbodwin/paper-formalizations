import OpponentIndifference.Basic
noncomputable section
open Set
namespace OpponentIndifference.System
variable {R : System} {S : Set ℝ} {f g : ℝ → ℝ}

theorem Bis.lemma7 (h : R.Bis S f) (k : R.Bis S g) :
    ∃ c, ∀ x ∈ S, g x = f x + c := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · exact ⟨0, by simp⟩
  exact ⟨g a - f a, fun x hx => by linarith [h x hx a ha,k x hx a ha]⟩

theorem Bis.continuous (h : R.Bis S f) : ContinuousOn f S := by
  intro x hx
  have c : Continuous (fun t => R.d t x + f x) :=
    (R.dc.comp (continuous_id.prodMk continuous_const)).add continuous_const
  exact c.continuousWithinAt.congr (fun t ht => by rw [h t ht x hx,sub_add_cancel])
    (by simp)

theorem Bis.bounded (h : R.Bis S f) :
    ∃ c : ℝ, MapsTo f S (Icc c (c+1/2)) := by
  refine ⟨sInf (f '' S), fun x hx => ?_⟩
  have b : ∀ y ∈ f '' S, f x - 1/2 ≤ y := by
    rintro _ ⟨y,hy,rfl⟩
    linarith [h x hx y hy,R.bound x y]
  have u : f x ∈ f '' S := mem_image_of_mem _ hx
  exact ⟨csInf_le ⟨_,b⟩ u, by linarith [le_csInf ⟨_,u⟩ b]⟩

theorem OI.lemma8 (h : R.OI S) : R.Sep S ∧ ∀ b, R.Bis S b → ContinuousOn b S := by
  refine ⟨?_, fun _ hb => hb.continuous⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · exact ⟨fun _ => 0,0, by simp [MapsTo], by simp [Bis]⟩
  have e : R.Bis S (fun x => R.d x a) := fun _ hx _ hy => h.lemma6 hx hy ha
  obtain ⟨c,hc⟩ := e.bounded
  exact ⟨_,c,hc,e⟩

theorem lemma9 (k : R.KConst S) (s : R.Sep S) : R.OI S := by
  obtain ⟨c,hc⟩ := k
  obtain ⟨b,_,_,hb⟩ := s
  refine ⟨fun x u => c*(b u-b x),fun x hx u hu y hy => ?_⟩
  rw [R.lemma1,hc x hx y hy,hb u hu y hy,hb x hx y hy]
  ring

theorem theorem4 (h : R.OI univ) : ¬ R.FullScale := by
  rintro ⟨p,hp,r,_,hr⟩
  have step (n : ℕ) : n * (p-1/2) ≤ R.d (r n) (r 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have q : p - 1/2 ≤ R.d (r (n+1)) (r n) := sub_le_sub (hr n) le_rfl
      have e := h.lemma6 (mem_univ (r (n+1))) (mem_univ (r n)) (mem_univ (r 0))
      rw [Nat.cast_succ]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((1/2)/(p-1/2))
  linarith [(div_lt_iff₀ (sub_pos.mpr hp)).mp hn,step n,R.bound (r n) (r 0)]

theorem theorem1 (R : System) : ¬ (R.OI univ ∧ R.FullScale) :=
  fun h => theorem4 h.1 h.2

theorem Strong.shift (h : R.Strong S) {x y z w : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (e : x - y = z - w) : R.d x y = R.d z w := by
  by_cases t : R.Trivial S
  · rw [t x hx y hy,t z hz w hw]
  obtain ⟨c,hc⟩ := h.oi.lemma5 t
  have r := h.oi.lemma6 hy hw hz
  obtain ⟨g,hg⟩ := h
  have a := hg y hy y hy y hy (x-y) (by simpa)
  have b := hg y hy y hy w hw (x-y) (by rw [e,add_sub_cancel]; exact hz)
  have eq := a.trans b.symm
  rw [add_sub_cancel, show w+(x-y)=z by linarith, R.lemma1,R.lemma1,
    ← show R.K y y = R.K y w from (hc y hy y hy).trans (hc y hy w hw).symm] at eq
  linarith [mul_left_cancel₀ (R.kp y y).ne' eq,R.sym x y,R.sym z w,R.diag y]

theorem theorem5 (h : R.Strong S) : R.TI S := by
  classical
  let T (t : ℝ) := {p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1-p.2 = t}
  let q (t : ℝ) := if u : (T t).Nonempty then u.choose else (0,0)
  refine ⟨fun t => R.σ (q t).1 (q t).2,fun _ => R.prob _ _,fun x hx y hy => ?_⟩
  have u : (T (x-y)).Nonempty := ⟨(x,y),hx,hy,rfl⟩
  have v : q (x-y) ∈ T (x-y) := by simpa [q,u] using u.choose_spec
  have r := h.shift hx hy v.1 v.2.1 v.2.2.symm
  unfold d at r
  exact sub_left_inj.mp r

theorem lemma13 {m : ℝ} (k : R.KConst S) (b : R.Bis S (fun x => m*x)) :
    R.Strong S := by
  obtain ⟨c,hc⟩ := k
  refine ⟨fun x u δ => c*m*(u-x-δ),fun x hx u hu y hy δ hv => ?_⟩
  rw [R.lemma1,hc x hx y hy,b u hu _ hv,b x hx y hy]
  ring

end OpponentIndifference.System

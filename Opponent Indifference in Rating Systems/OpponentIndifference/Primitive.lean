import OpponentIndifference.Local
noncomputable section
open Set Filter Topology
namespace OpponentIndifference.System
variable {R : System} {P a b c x y : ℝ} {f g : ℝ → ℝ}

def Chart (R : System) (P a b : ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → R.Close P x y → R.d x y = f x - f y

theorem Chart.patch (p : 0 < P) (h : R.LocalOI P)
    (l : R.Chart P a b f) (r : R.Chart P b c g) :
    R.Chart P a c (fun t => if t ≤ b then f t else g t - g b + f b) := by
  intro x hx y hy le cl
  dsimp only
  by_cases ey : y ≤ b
  · rw [ite_eq_left ey,ite_eq_left (le.trans ey)]
    exact l x ⟨hx.1,le.trans ey⟩ y ⟨hy.1,ey⟩ le cl
  rw [ite_eq_right ey]
  by_cases ex : x ≤ b
  · rw [ite_eq_left ex]
    have t : b ∈ Icc x y := ⟨ex,le_of_not_ge ey⟩
    have xb := box cl.1 (left_mem_Icc.mpr le) t
    have by' := box cl.1 t (right_mem_Icc.mpr le)
    obtain ⟨u,v,uv,k,m,n,o⟩ := triple p xb cl by'
    linarith [(h u v uv k).lemma6 m n o,l x ⟨hx.1,ex⟩ b ⟨hx.1.trans ex,le_rfl⟩ ex xb,
      r b ⟨le_rfl,t.2.trans hy.2⟩ y ⟨t.2,hy.2⟩ t.2 by']
  rw [ite_eq_right ex]
  have bx := le_of_not_ge ex
  linarith [r x ⟨bx,hx.2⟩ y ⟨bx.trans le,hy.2⟩ le cl]

theorem charts (p : 0 < P) (h : R.LocalOI P) (ab : a ≤ b) :
    ∃ f, R.Chart P a b f := by
  apply R.chain p (Q := fun u v => ∃ f, R.Chart P u v f) _ _ ab
  · intro x y e t
    obtain ⟨u,v,ux,yv,k⟩ := widen t.1
    have i := h u v (ux.trans_le e |>.trans yv) k
    have sub : Icc x y ⊆ Ioo u v := fun _ hm => ⟨ux.trans_le hm.1,hm.2.trans_lt yv⟩
    exact ⟨fun z => R.d z x,fun _ hm _ hn _ _ =>
      i.lemma6 (sub hm) (sub hn) (sub (left_mem_Icc.mpr e))⟩
  · rintro _ _ _ _ _ ⟨f,l⟩ ⟨g,r⟩
    exact ⟨_,l.patch p h r⟩

theorem Chart.unique (p : 0 < P) (l : R.Chart P a b f) (r : R.Chart P a b g)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (e : x ≤ y) :
    f x - f y = g x - g y := by
  exact (R.chain p (Q := fun i j => i ∈ Icc a b → j ∈ Icc a b → f i - f j = g i - g j)
    (fun i j ij cl hi hj => (l i hi j hj ij cl).symm.trans (r i hi j hj ij cl))
    (fun i j k ij jk u v hi hk => by
      have hj : j ∈ Icc a b := ⟨hi.1.trans ij,jk.trans hk.2⟩
      linarith [u hi hj,v hj hk]) e) hx hy

theorem Chart.normalize (p : 0 < P) (l : R.Chart P (-a) a f)
    (r : R.Chart P (-b) b g) (hx : |x| ≤ a) (hy : |x| ≤ b) :
    f x - f 0 = g x - g 0 := by
  have i : Icc (-(min a b)) (min a b) ⊆ Icc (-a) a :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have j : Icc (-(min a b)) (min a b) ⊆ Icc (-b) b :=
    Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have u : R.Chart P (-(min a b)) (min a b) f := fun _ m _ n => l _ (i m) _ (i n)
  have v : R.Chart P (-(min a b)) (min a b) g := fun _ m _ n => r _ (j m) _ (j n)
  have t := le_min hx hy
  have m : x ∈ Icc (-(min a b)) (min a b) := abs_le.mp t
  have n : (0:ℝ) ∈ Icc (-(min a b)) (min a b) := abs_le.mp (by simpa using (abs_nonneg x).trans t)
  rcases le_total x 0 with e|e
  · exact u.unique p v m n e
  · linarith [u.unique p v n m e]

theorem primitive (p : 0 < P) (h : R.LocalOI P) : ∃ f, R.PBis P f := by
  choose F hf using fun t : ℝ => charts p h (neg_le_self (abs_nonneg t))
  let f := fun x => F x x - F x 0
  have ord (x y : ℝ) (e : x ≤ y) (cl : R.Close P x y) : R.d x y = f x - f y := by
    let t := max |x| |y|
    have hx : |x| ≤ |t| := (le_max_left ..).trans (le_abs_self t)
    have hy : |y| ≤ |t| := (le_max_right ..).trans (le_abs_self t)
    unfold f
    rw [(hf x).normalize p (hf t) le_rfl hx, (hf y).normalize p (hf t) le_rfl hy,
      hf t x (abs_le.mp hx) y (abs_le.mp hy) e cl]
    ring
  refine ⟨f,fun x y cl => ?_⟩
  rcases le_total x y with e|e
  · exact ord x y e cl
  · rw [R.sym, ord y x e cl.flip]; ring

theorem PBis.mono (p : 0 < P) (h : R.PBis P f) : Monotone f := by
  intro a b e
  exact R.chain p (Q := fun x y => f x ≤ f y) (fun x y xy cl => by
    have t : R.d x y ≤ R.d y y := R.inc y xy
    linarith [R.diag y,h x y cl]) (fun _ _ _ _ _ => le_trans) e

theorem PBis.cont (p : 0 < P) (h : R.PBis P f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨u,v,m,t⟩ := R.cover p x
  have b : R.Bis (Ioo u v) f := fun a ha b hb =>
    h a b (box t (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb))
  exact (b.continuous x m).continuousAt (isOpen_Ioo.mem_nhds m)

theorem lemma11 (p : 0 < P) (h : R.LocalOI P) :
    ∃ f, Monotone f ∧ R.PBis P f ∧ Continuous f := by
  obtain ⟨f,hf⟩ := primitive p h
  exact ⟨f,hf.mono p,hf,hf.cont p⟩

end OpponentIndifference.System

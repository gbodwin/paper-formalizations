import Mathlib.Analysis.Calculus.Deriv.Basic
import OpponentIndifference.Paper
noncomputable section
open Set Filter Topology
namespace OpponentIndifference.System
variable {R : System} {P a b x y u m s : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

/-- At every admissible radius there is a strictly larger admissible one. -/
theorem larger_radius (h : -P < R.d (x-a) (x+a)) :
    ∃ r : ℝ, a < r ∧ -P < R.d (x-r) (x+r) := by
  obtain ⟨l,u,hl,hu,e⟩ := widen h
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (show a < x-l by linarith)
    (show a < u-x by linarith))
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp hr'
  exact ⟨r,hr,(e.trans_le (R.inc u (show l ≤ x-r by linarith))).trans_le
    (R.dec (x-r) (show x+r ≤ u by linarith))⟩

theorem endpoint_eq (e : a < b) (h : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, R.d x y = m*x-m*y)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : R.d x y = m*x-m*y := by
  have eq : EqOn (fun t : ℝ × ℝ => R.d t.1 t.2) (fun t => m*t.1-m*t.2)
      ((Ioo a b) ×ˢ (Ioo a b)) := fun _ ht => h _ ht.1 _ ht.2
  have k := eq.closure R.dc ((continuous_const.mul continuous_fst).sub
    (continuous_const.mul continuous_snd))
  rw [closure_prod_eq,closure_Ioo e.ne] at k
  exact k (show (x,y) ∈ Icc a b ×ˢ Icc a b from ⟨hx,hy⟩)

theorem flat_enlargement (p : 0 < P) (h : R.LocalOI P) (nt : ¬ R.Trivial univ)
    (e : a < b) (t : R.Trivial (Ioo a b)) :
    R.d a b = 0 ∧ ∃ l u, l < a ∧ b < u ∧ -P < R.d l u ∧ R.d l u < 0 ∧
      ¬ R.Trivial (Ioo l u) := by
  have tie : R.d a b = 0 := by
    simpa using endpoint_eq (R := R) (m := 0) e (fun x hx y hy => by simp [t x hx y hy])
      (left_mem_Icc.mpr e.le) (right_mem_Icc.mpr e.le)
  obtain ⟨z,az,bz,n⟩ := h.witness p nt tie
  obtain ⟨l,u,_,c,ha,hb,hz⟩ := triple p (show R.Close P a b by simp [Close,tie,p]) az bz
  refine ⟨tie,l,u,ha.1,hb.2,c,?_,fun t' => n ⟨t' a ha z hz,t' b hb z hz⟩⟩
  by_contra! neg
  have zed (v w : ℝ) (hv : v ∈ Ioo l u) (hw : w ∈ Ioo l u) : R.d v w = 0 := by
    have low (i j : ℝ) (mi : i ∈ Ioo l u) (mj : j ∈ Ioo l u) : 0 ≤ R.d i j :=
      (neg.trans (R.inc u mi.1.le)).trans (R.dec i mj.2.le)
    linarith [low v w hv hw,low w v hw hv,R.sym v w]
  exact n ⟨zed a z ha hz,zed b z hb hz⟩

theorem diagonal_derivative (p : 0 < P) (h : R.LocalOI P) (nt : ¬ R.Trivial univ) (x : ℝ) :
    HasDerivAt (fun t => R.K t t) 0 x := by
  obtain ⟨k,hk⟩ := h.constant p nt
  have e : (fun t => R.K t t) = fun _ => k := funext (fun t => hk t t (R.reflClose p t))
  rw [e]
  exact hasDerivAt_const _ _

theorem endpoint_slope (e : a < b) (h : R.Bis (Ioo a b) (fun t => m*t)) :
    m = (R.σ b a - 1/2)/(b-a) := by
  apply (eq_div_iff (sub_pos.mpr e).ne').mpr
  rw [mul_sub]
  exact (endpoint_eq e h (right_mem_Icc.mpr e.le) (left_mem_Icc.mpr e.le)).symm

theorem positive_interval (p : 0 < P) (h : R.LocalS P) (nt : ¬ R.Trivial univ) (x : ℝ) :
    ∃ r : ℝ, 0 < r ∧ -P < R.d (x-r) (x+r) ∧ R.d (x-r) (x+r) < 0 ∧
      R.Strong (Ioo (x-r) (x+r)) ∧ ¬ R.Trivial (Ioo (x-r) (x+r)) := by
  obtain ⟨r,hr,c⟩ := larger_radius (R := R) (P := P) (x := x) (a := 0) (by simp [p])
  obtain ⟨m,t⟩ := h.linear p
  have pos := mul_pos (slope_pos p nt t) hr
  have s' := h _ _ (show x-r < x+r by linarith) c
  have eq := t _ _ (box c (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)))
  have neg : R.d (x-r) (x+r) < 0 := by linarith
  refine ⟨r,hr,c,neg,s',fun f' => ?_⟩
  have e := endpoint_eq (R := R) (m := 0) (show x-r < x+r by linarith)
    (fun a ha b hb => by simp [f' a ha b hb])
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  linarith

/-- All translates of the same short interval work. Its right endpoint
is unique once its left endpoint and target probability are specified. -/
theorem overlap_step (p : 0 < P) (h : R.LocalS P) (nt : ¬ R.Trivial univ)
    (hs : 0 < s) (c : -P < R.d (a-s) (a+s)) (x : ℝ) :
    R.Strong (Ioo x (x+2*s)) ∧ ∀ y, R.d x y = R.d (a-s) (a+s) ↔ y = x+2*s := by
  obtain ⟨m,r,t,e⟩ := ((corollary2_nontrivial p nt).mp h).1
  have l : a-s < a+s := by linarith
  have cl : R.Close (m*r) (a-s) (a+s) := e.symm ▸
    box c (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le)
  have gap := (t.close_iff ..).mp cl
  have q : |x-(x+2*s)| < r := by rw [show x-(x+2*s) = a-s-(a+s) by ring]; exact gap
  have eq : R.d x (x+2*s) = R.d (a-s) (a+s) := by
    rw [t.2.2 _ _ q.le,t.2.2 _ _ gap.le]
    ring
  refine ⟨h _ _ (by linarith) (by rw [eq];exact c),fun y => ⟨fun hy => ?_,by rintro rfl;exact eq⟩⟩
  have cy : R.Close (m*r) x y := by unfold Close; rw [hy]; exact cl
  rw [t.band le_rfl x y cy,t.band le_rfl _ _ cl] at hy
  apply mul_left_cancel₀ t.1.ne'
  linarith

theorem plateau_interior :
    quarter.d 1 0 = 1/4 ∧ |(1/2:ℝ)-0| < 1 ∧ quarter.d (1/2) 0 ≠ 1*(1/2)-1*0 := by
  norm_num [quarter_d,clip,min_def,max_def]

theorem cauchy_scales {A : ℝ} (c : ContinuousOn f (Ioo (-A) A))
    (h : ∀ x ∈ Ioo (-A) A, ∀ y ∈ Ioo (-A) A, x+y ∈ Ioo (-A) A → f (x+y) = f x + f y)
    (hx : x ∈ Ioo (-A) A) (r : ℝ) (hr : r*x ∈ Ioo (-A) A) : f (r*x) = r*f x := by
  obtain ⟨m,t⟩ := lemma15 c h
  rw [t _ hr,t _ hx]
  ring


/-- Restrict any global P-bisector to any OI interval, even an interval
which does not satisfy the endpoint test. -/
theorem PBis.on_oi (p : 0 < P) (g : R.PBis P f) (s' : S.OrdConnected)
    (h : R.OI S) : R.Bis S f := by
  have step (a b : ℝ) (e : a ≤ b) : a ∈ S → b ∈ S → R.d a b = f a - f b := by
    refine R.chain p (Q := fun a b => a ∈ S → b ∈ S → R.d a b = f a - f b)
      (fun i j _ c _ _ => g i j c) ?_ e
    intro i j k ij jk l r hi hk
    have hj := s'.out hi hk ⟨ij,jk⟩
    linarith [l hi hj,r hj hk,h.lemma6 hi hj hk]
  intro i hi j hj
  rcases le_total i j with e|e
  · exact step i j e hi hj
  linarith [step j i e hj hi,R.sym i j]

theorem common_slope (p : 0 < P) (h : R.LocalS P) (g : R.PBis P f) :
    ∃ m k : ℝ, (∀ x, f x = m*x+k) ∧
      ∀ a b, a < b → R.Strong (Ioo a b) → m = (R.σ b a - 1/2)/(b-a) := by
  obtain ⟨m,t⟩ := h.linear p
  have ord (i j : ℝ) (ij : i ≤ j) : f i-f j = m*i-m*j :=
    R.chain p (Q := fun x y => f x - f y = m*x - m*y)
      (fun x y _ c => (g x y c).symm.trans (t x y c))
      (fun _ _ _ _ _ l r => by linarith) ij
  refine ⟨m,f 0,fun x => ?_,fun a b e i => endpoint_slope e (t.on_oi p ordConnected_Ioo i.oi)⟩
  rcases le_total x 0 with e|e
  · linarith [ord x 0 e]
  linarith [ord 0 x e]

end OpponentIndifference.System

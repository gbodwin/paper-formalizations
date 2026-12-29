import OpponentIndifference.Strong
noncomputable section
open Set
namespace OpponentIndifference.System
variable {R : System} {P m s : ℝ}

theorem Sonas.band (h : R.Sonas m s) (p : P ≤ m*s) : R.PBis P (fun x => m*x) := by
  have bound (x y : ℝ) (t : R.Close P x y) : x-y ≤ s := by
    by_contra! e
    have k := h.2.2 (y+s) y (by rw [add_sub_cancel_left,abs_of_pos h.2.1])
    have j : R.d (y+s) y ≤ R.d x y := R.inc y (by linarith)
    linarith [t.2]
  exact fun x y t => h.2.2 x y (abs_le.mpr ⟨by linarith [bound y x t.flip],bound x y t⟩)

theorem Sonas.endpoint (h : R.Sonas m s) : R.d s 0 = m*s := by
  simpa using h.2.2 s 0 (by simp [abs_of_pos h.2.1])

/-- The linear identity inside the open band extends to its boundary. -/
theorem toSonas (hm : 0 < m) (hs : 0 < s) (p : m*s ≤ P)
    (b : R.PBis P (fun x => m*x)) : R.Sonas m s := by
  have pos := (mul_pos hm hs).trans_le p
  have line (y : ℝ) : EqOn (fun t => R.d t y) (fun t => m*t-m*y) (Icc y (y+s)) := by
    have c : Continuous (fun t => R.d t y) := R.dc.comp (continuous_id.prodMk continuous_const)
    have e : EqOn (fun t => R.d t y) (fun t => m*t-m*y) (Ico y (y+s)) := by
      intro t ht
      have mt : m*t-m*y < P := by linarith [mul_lt_mul_of_pos_left ht.2 hm]
      have ty : R.d y y ≤ R.d t y := R.inc y ht.1
      apply b t y
      refine ⟨by linarith [R.diag y],?_⟩
      by_contra! ge
      obtain ⟨q,l,r⟩ := exists_between mt
      have nn : 0 ≤ m*t-m*y := sub_nonneg.mpr (mul_le_mul_of_nonneg_left ht.1 hm.le)
      have mem : q ∈ Icc (R.d y y) (R.d t y) := ⟨by linarith [R.diag y],by linarith⟩
      obtain ⟨w,hw,ew⟩ := intermediate_value_Icc ht.1 c.continuousOn mem
      change R.d w y = q at ew
      have eq := b w y ⟨by linarith,by linarith⟩
      linarith [mul_le_mul_of_nonneg_left hw.2 hm.le]
    rw [← closure_Ico (ne_of_lt (lt_add_of_pos_right y hs))]
    exact e.closure c ((continuous_const.mul continuous_id).sub continuous_const)
  refine ⟨hm,hs,fun x y t => ?_⟩
  obtain ⟨l,r⟩ := abs_le.mp t
  rcases le_total y x with e|e
  · exact line y (show x ∈ Icc y (y+s) from ⟨e,by linarith⟩)
  have q : R.d y x = m*y-m*x := line x (show y ∈ Icc x (x+s) from ⟨e,by linarith⟩)
  linarith [R.sym x y]

/-- Lemma 14 with exact parameter matching. -/
theorem lemma14 (hm : 0 < m) (hs : 0 < s) :
    R.Sonas m s ↔ R.d s 0 = m*s ∧ R.PBis (R.d s 0) (fun x => m*x) := by
  exact ⟨fun h => ⟨h.endpoint,h.band h.endpoint.le⟩,
    fun h => toSonas hm hs h.1.ge h.2⟩

def Matched (R : System) (P : ℝ) := ∃ m s, R.Sonas m s ∧ m*s = P
def SonasLike (R : System) := ∃ m s, R.Sonas m s

theorem Matched.nontrivial (h : R.Matched P) : ¬ R.Trivial univ := by
  obtain ⟨m,s,r,_⟩ := h
  exact fun t => (mul_pos r.1 r.2.1).ne' (r.endpoint.symm.trans (t s trivial 0 trivial))

theorem matched_iff (p : 0 < P) :
    R.Matched P ↔ ∃ m : ℝ, 0 < m ∧ R.PBis P (fun x => m*x) := by
  constructor
  · rintro ⟨m,s,h,e⟩
    exact ⟨m,h.1,h.band e.ge⟩
  rintro ⟨m,hm,b⟩
  have e := mul_div_cancel₀ P hm.ne'
  exact ⟨m,P/m,toSonas hm (div_pos p hm) e.le b,e⟩

theorem matched_range (p : 0 < P) :
    R.Matched P ↔ ∃ m s, R.Sonas m s ∧ P ≤ m*s := by
  constructor
  · rintro ⟨m,s,h,e⟩
    exact ⟨m,s,h,e.ge⟩
  rintro ⟨m,s,h,e⟩
  exact (matched_iff p).mpr ⟨m,h.1,h.band e⟩

theorem corollary2_nontrivial (p : 0 < P) (nt : ¬ R.Trivial univ) :
    R.LocalS P ↔ R.Matched P ∧ R.PK P := by
  rw [theorem8 p nt,matched_iff p]
  exact ⟨fun ⟨⟨m,b⟩,k⟩ => ⟨⟨m,slope_pos p nt b,b⟩,k⟩,
    fun ⟨⟨m,_,b⟩,k⟩ => ⟨⟨m,b⟩,k⟩⟩

theorem corollary2 (p : 0 < P) :
    R.LocalS P ↔ R.Trivial univ ∨ (R.Matched P ∧ R.PK P) := by
  by_cases t : R.Trivial univ
  · exact ⟨fun _ => Or.inl t,fun _ => (t.ps P).localS⟩
  rw [or_iff_right t,corollary2_nontrivial p t]

theorem theorem3 (p : 0 < P) :
    R.PS P ↔ R.Trivial univ ∨ (R.Matched P ∧ R.PK P) :=
  (lemma17 p).trans (corollary2 p)

theorem sonas_some_threshold (R : System) (k : R.KConst univ) :
    R.SonasLike ↔ ¬ R.Trivial univ ∧ ∃ P : ℝ, 0 < P ∧ P ≤ 1/2 ∧ R.PS P := by
  constructor
  · rintro ⟨m,s,h⟩
    have a : R.Matched (m*s) := ⟨m,s,h,rfl⟩
    have p := mul_pos h.1 h.2.1
    obtain ⟨c,hc⟩ := k
    exact ⟨a.nontrivial,m*s,p,h.endpoint ▸ R.bound s 0,(theorem3 p).mpr
      (Or.inr ⟨a,⟨c,fun x y _ => hc x trivial y trivial⟩⟩)⟩
  rintro ⟨nt,P,p,_,h⟩
  obtain ⟨m,s,r,_⟩ := ((corollary2_nontrivial p nt).mp h.localS).1
  exact ⟨m,s,r⟩
end OpponentIndifference.System

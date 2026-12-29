import OpponentIndifference.Sonas
noncomputable section
open Set
namespace OpponentIndifference.System

/-- Build a fair system directly from a centered skill curve and a symmetric stake. -/
def make (D k : ℝ → ℝ → ℝ)
    (c : Continuous (fun p : ℝ × ℝ => D p.1 p.2))
    (m : ∀ y, Monotone (fun x => D x y))
    (b : ∀ x y, D x y ≤ 1/2)
    (s : ∀ x y, D x y = -D y x)
    (e : ∀ x y, k x y = k y x)
    (p : ∀ x y, 0 < k x y) : System where
  σ x y := D x y + 1/2
  α x y := k x y * (1/2-D x y)
  prob x y := ⟨by linarith [b y x,s x y],by linarith [b x y]⟩
  cont := c.add continuous_const
  mono y := fun _ _ h => add_le_add (m y h) le_rfl
  anti x := fun a z h => by
    have t : D a x ≤ D z x := m x h
    linarith [s x a,s x z]
  draw x y := by linarith [s x y]
  nonneg x y := mul_nonneg (p x y).le (sub_nonneg.mpr (b x y))
  pos x y := by
    rw [e y x,s y x]
    linarith [p x y]
  fair x y := by rw [e y x,s y x]; ring

theorem make_d {D k : ℝ → ℝ → ℝ} {c m b s e p} (x y : ℝ) :
    (make D k c m b s e p).d x y = D x y := add_sub_cancel_right _ _

theorem make_K {D k : ℝ → ℝ → ℝ} {c m b s e p} (x y : ℝ) :
    (make D k c m b s e p).K x y = k x y := by
  simp only [K,make]
  rw [e y x,s y x]
  ring

def flatVariable := make (fun _ _ => 0) (fun x y => 1+x^2+y^2)
  continuous_const (fun _ => monotone_const) (fun _ _ => by norm_num)
  (fun _ _ => by simp) (fun _ _ => by ring) (fun x y => by linarith [sq_nonneg x,sq_nonneg y])

theorem flat_trivial : flatVariable.Trivial univ :=
  fun x _ y _ => make_d x y

theorem flat_counterexample {P : ℝ} (p : 0 < P) :
    flatVariable.PS P ∧ flatVariable.LocalS P ∧ ¬ flatVariable.SonasLike ∧
      ¬ flatVariable.PK P := by
  refine ⟨flat_trivial.ps P,(flat_trivial.ps P).localS,?_,?_⟩
  · rintro ⟨m,s,h⟩
    exact (Matched.nontrivial (R := flatVariable) (P := m*s) ⟨m,s,h,rfl⟩) flat_trivial
  · rintro ⟨k,hk⟩
    have r := (hk 0 0 (flatVariable.reflClose p _)).trans
      (hk 1 1 (flatVariable.reflClose p _)).symm
    norm_num [flatVariable,make_K] at r

def clip (P x : ℝ) : ℝ := min P (max (-P) x)

theorem clip_mono (P : ℝ) : Monotone (clip P) :=
  fun _ _ e => min_le_min le_rfl (max_le_max le_rfl e)

theorem clip_eq {P x : ℝ} (h : |x| ≤ P) : clip P x = x := by
  rw [clip,max_eq_right (abs_le.mp h).1,min_eq_right (abs_le.mp h).2]

theorem clip_neg {P : ℝ} (p : 0 < P) (x : ℝ) : clip P (-x) = -clip P x := by
  by_cases high : P ≤ x
  · rw [clip,clip,max_eq_left (neg_le_neg high),min_eq_right (by linarith),
      max_eq_right (by linarith),min_eq_left high]
  by_cases low : x ≤ -P
  · rw [clip,clip,max_eq_right (by linarith),min_eq_left (by linarith),
      max_eq_left low,min_eq_right (by linarith),neg_neg]
  have e : |x| ≤ P := abs_le.mpr ⟨le_of_not_ge low,le_of_not_ge high⟩
  rw [clip_eq e,clip_eq (by simpa using e : |-x| ≤ P)]

theorem clip_cont (P : ℝ) : Continuous (clip P) :=
  continuous_const.min (continuous_const.max continuous_id)

def capped (P : ℝ) (p : 0 < P) (q : P ≤ 1/2) : System :=
  make (fun x y => clip P (x-y)) (fun _ _ => 1)
    ((clip_cont P).comp (continuous_fst.sub continuous_snd))
    (fun _ _ _ e => clip_mono P (sub_le_sub e le_rfl))
    (fun _ _ => (min_le_left ..).trans q)
    (fun x y => by simpa using clip_neg p (y-x))
    (fun _ _ => rfl) (fun _ _ => one_pos)

variable {P : ℝ}
theorem capped_sonas (p : 0 < P) (q : P ≤ 1/2) : (capped P p q).Sonas 1 P := by
  refine ⟨one_pos,p,fun x y h => ?_⟩
  have e : (capped P p q).d x y = clip P (x-y) := make_d x y
  rw [e,clip_eq h,one_mul,one_mul]

theorem capped_PK (p : 0 < P) (q : P ≤ 1/2) (Q : ℝ) : (capped P p q).PK Q :=
  ⟨1,fun x y _ => make_K x y⟩

theorem capped_full (p : 0 < P) (q : P ≤ 1/2) : (capped P p q).FullScale := by
  refine ⟨P+1/2,by linarith, fun n => n*P, ?_,fun n => ?_⟩
  · exact fun i j e => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr e) p
  have t : ((n+1 : ℕ) : ℝ)*P - n*P = P := by rw [Nat.cast_succ]; ring
  have r := (capped_sonas p q).2.2 ((n+1 : ℕ)*P) (n*P) (by rw [t,abs_of_pos p])
  unfold d at r
  linarith

theorem viable (p : 0 < P) (q : P ≤ 1/2) :
    ∃ R : System, R.FullScale ∧ R.PS P ∧ R.POI P := by
  have h : (capped P p q).PS P :=
    (theorem3 p).mpr (Or.inr ⟨⟨1,P,capped_sonas p q,one_mul P⟩,capped_PK p q P⟩)
  exact ⟨_,capped_full p q,h,h.oi⟩
end OpponentIndifference.System

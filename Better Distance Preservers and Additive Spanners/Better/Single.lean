import Better.Exponents
namespace Better.Balls
open Real
universe u
variable {n E r q a b ε : ℝ}

def Single (a b : ℝ) (K : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (P : Finset (V × V)),
    ∃ H ≤ G, (∀ p ∈ P, H.edist p.1 p.2 = G.edist p.1 p.2) ∧
      (H.edgeSet.ncard:ℝ) ≤ K*((Fintype.card V:ℝ)+(Fintype.card V:ℝ)^a*(P.card:ℝ)^b)

theorem single_local {p m : ℝ} (mp : 0 < m) (pp : 0 < p) (rp : 0 < r)
    (ep : 0 < E) (qp : 0 < q) (ha : a ≤ 1) (hab : 1 ≤ a+b)
    (limit : (2*b+a-1)*log q ≤ (1-a)*log r + log E)
    (lin : p*r ≤ m*q) (cap : p ≤ q^2) : m^a*p^b ≤ m*E := by
  have h := (log_le_log_iff (by positivity) (by positivity)).mpr lin
  rw [log_mul pp.ne' rp.ne',log_mul mp.ne' qp.ne'] at h
  have c := (log_le_log_iff pp (by positivity)).mpr cap
  rw [log_pow] at c
  push_cast at c
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul mp.ne' ep.ne',log_rpow mp,log_rpow pp]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hab),limit]

theorem single_batch {K B Q k : ℕ} (pres : Single.{u} a b K) (ha : a ≤ 1) (hab : 1 ≤ a+b)
    (hr : 1 ≤ r) (he : 1 ≤ E) (hq : 1 ≤ q)
    (limit : (2*b+a-1)*log q ≤ (1-a)*log r + log E)
    (br : 8*r ≤ (B:ℝ)^3) (lq : (Q:ℝ) ≤ q) (ek : E ≤ k) :
    Batch.{u} (2*K) k B Q := by
  intro V inst G P _ cap lin
  by_cases pos : 0 < P.card
  case neg =>
    have e : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos pos)
    exact ⟨⊥,by simp [e]⟩
  let m := Fintype.card V
  have mp : 0 < m := by
    obtain ⟨p,_⟩ := Finset.card_pos.mp pos
    exact Fintype.card_pos_iff.mpr ⟨p.1⟩
  have cap' : (P.card:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast cap
  have lin' : (P.card:ℝ)*(B:ℝ)^3 ≤ 8*m*(Q:ℝ) := by exact_mod_cast lin
  have loc : (P.card:ℝ)*r ≤ m*q := by
    have s := (mul_le_mul_of_nonneg_left br (Nat.cast_nonneg (α := ℝ) P.card)).trans
      (lin'.trans (mul_le_mul_of_nonneg_left lq (by positivity)))
    linarith only [s]
  have bd := single_local (m := m) (p := P.card) (by positivity) (by positivity)
    (by linarith) (by linarith) (by linarith) ha hab limit loc
    (cap'.trans (pow_le_pow_left₀ (by positivity) lq 2))
  obtain ⟨H,sub,dist,size⟩ := pres G P
  refine ⟨H,sub,dist,?_⟩
  have cost : (H.edgeSet.ncard:ℝ) ≤ 2*(K:ℝ)*k*m := by
    apply size.trans
    calc
      _ ≤ (K:ℝ)*(m+(m:ℝ)*E) := mul_le_mul_of_nonneg_left (add_le_add_right bd _) (by positivity)
      _ ≤ _ := by
        have u := mul_le_mul_of_nonneg_left (he.trans ek) (show 0 ≤ (K:ℝ)*m by positivity)
        have v := mul_le_mul_of_nonneg_left ek (show 0 ≤ (K:ℝ)*m by positivity)
        linarith only [u,v]
  exact_mod_cast cost

theorem formula_large (hn : 1 ≤ n) (he : 1 ≤ E) (upper : E ≤ n^(1/3:ℝ))
    (ha : a ≤ 1) (hb : 0 < b) (strong : 2 ≤ a+2*b) : 1 ≤ formula a b n E := by
  have np : 0 < n := by linarith
  have ep : 0 < E := by linarith
  have den : 0 < 3*b-a+1 := by linarith
  have l := (log_le_log_iff ep (by positivity)).mpr upper
  rw [log_rpow np] at l
  unfold formula
  rw [one_le_div (by positivity)]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow ep,log_rpow np,show 6*b-2*a+2=2*(3*b-a+1) by ring]
  field_simp
  apply (div_le_div_iff_of_pos_right (by linarith : 0 < b*3-a+1)).mpr
  linarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ 2*b+a+4 by linarith),
    mul_le_mul_of_nonneg_right strong (log_nonneg hn)]

/-- Section 3.4 for nonnegative vertex exponent at most one and a
positive pair exponent, subject to the complete-graph scaling constraint. -/
theorem single_real (hε : 0 < ε) (ha₀ : 0 ≤ a) (ha : a ≤ 1) (hb : 0 < b)
    (strong : 2 ≤ a+2*b) {K : ℕ} (pres : Single.{u} a b K) :
    ∃ C : ℝ, 0 < C ∧ Tradeoff.{u} ε C (formula a b) := by
  apply tradeoff _ hε (2*K)
  intro n E hn he upper
  have hr := formula_large hn he upper ha hb strong
  obtain ⟨hq,bal⟩ := width_good hn he hr
  have hab : 1 ≤ a+b := by linarith
  have limit := width_limit hn he hr ha hb hab le_rfl
  refine ⟨hr,_,hq,bal,?_⟩
  intro B Q k _ br lq ek
  exact single_batch pres ha hab hr he hq limit br lq ek

theorem crossing (hn : 0 < n) (he : 0 < E) :
    n^(2/3:ℝ)/E^(17/6:ℝ) ≤ n^(3/7:ℝ)/E^(9/7:ℝ) ↔ n^(2/13:ℝ) ≤ E := by
  rw [← log_le_log_iff (by positivity) (by positivity),
      ← log_le_log_iff (show 0 < n^(2/13:ℝ) by positivity) he,
      log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_rpow hn,log_rpow he,log_rpow hn,log_rpow he,log_rpow hn]
  constructor <;> intro h <;> linarith
end Better.Balls

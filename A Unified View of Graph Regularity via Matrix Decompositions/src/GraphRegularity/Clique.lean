import GraphRegularity.Threshold
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Clique
variable {V : Type} [Fintype V]
abbrev Rel (V : Type) := V → V → Bool

def complete (e : Rel V) (S : Finset V) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → e i j = true

def penalty (V : Type) [Fintype V] := (Fintype.card V : ℝ)^2 + 1
def cost (V : Type) [Fintype V] := penalty V ^ 2
def boost (V : Type) [Fintype V] := 4 * cost V
def off (e : Rel V) : Mat V :=
  fun p => if p.1 = p.2 then 0 else if e p.1 p.2 then 1 else -penalty V
def hard (e : Rel V) : Mat V :=
  fun p => (if p.1 = p.2 then boost V else 0) + off e p

def sub (X : Mat V) (S T : Finset V) := ∑ p ∈ S ×ˢ T, X p
def val (X : Mat V) (S T : Finset V) :=
  |sub X S T| / Real.sqrt ((S.card:ℝ)*T.card)

theorem pen : 1 ≤ penalty V := by unfold penalty; nlinarith
theorem pos : 0 < cost V := by unfold cost penalty; positivity
theorem boost_pos : 0 < boost V := mul_pos (by norm_num) pos

theorem off_le (e : Rel V) (p) : |off e p| ≤ penalty V := by
  have hh : 1 ≤ penalty V := pen
  unfold off
  split_ifs <;> simp [abs_of_pos (zero_lt_one.trans_le hh),hh,zero_le_one.trans hh]

theorem off_bound (e : Rel V) (S T : Finset V) : |sub (off e) S T| ≤ cost V := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := S ×ˢ T) (fun p _ => off_le e p)).trans
  rw [sum_const,nsmul_eq_mul,cost,sq]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans pen)
  have hh : ((S ×ˢ T).card:ℝ) ≤ Fintype.card (V × V) := by exact_mod_cast card_le_univ _
  rw [Fintype.card_prod,Nat.cast_mul] at hh
  unfold penalty
  nlinarith

theorem calc_sub (e : Rel V) (S T : Finset V) :
    sub (hard e) S T = ((S ∩ T).card:ℝ)*boost V + sub (off e) S T := by
  unfold sub hard
  rw [sum_add_distrib]
  congr 1
  rw [sum_product]
  simp only [sum_ite_eq]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [show S.filter (fun i => i ∈ T) = S ∩ T by ext; simp]

theorem at_clique (e : Rel V) (S : Finset V) (hs : S.Nonempty) (hc : complete e S) :
    val (hard e) S S = boost V + S.card - 1 := by
  have hp : 1 ≤ (S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have he : sub (hard e) S S = S.card * (boost V + S.card - 1) := by
    rw [sub,sum_product]
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, ((if i = j then boost V - 1 else 0) + 1) := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        by_cases h : i=j
        · simp [hard,off,h]
        · simp [hard,off,h,hc i hi j hj h]
      _ = _ := by
        simp [sum_add_distrib,sum_ite_eq]
        ring
  have hn : 0 < (S.card:ℝ) := by linarith
  rw [val,he,Real.sqrt_mul_self hn.le,abs_of_nonneg
    (mul_nonneg hn.le (by linarith [boost_pos (V := V)])),mul_div_cancel_left₀ _ hn.ne']

theorem broken (e : Rel V) (S : Finset V) (hn : ¬complete e S) :
    sub (off e) S S < 0 := by
  unfold complete at hn
  push Not at hn
  obtain ⟨i,hi,j,hj,hd,hm⟩ := hn
  let f (p : V × V) := 1-off e p
  have hp (p : V × V) : 0 ≤ f p := by
    have h : 1 ≤ penalty V := pen
    unfold f off
    split_ifs <;> linarith
  have h := single_le_sum (f := f) (fun p _ => hp p)
    (mem_product.mpr ⟨hi,hj⟩ : (i,j) ∈ S ×ˢ S)
  have he : f (i,j) = 1+penalty V := by simp [f,off,hd,hm]
  rw [he] at h
  unfold f at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  have hh : ((S ×ˢ S).card:ℝ) ≤ Fintype.card (V × V) := by exact_mod_cast card_le_univ _
  rw [Fintype.card_prod,Nat.cast_mul] at hh
  unfold penalty at h
  unfold sub
  nlinarith

theorem gap {s t m : ℕ} (hs : 0 < s) (ht : 0 < t) (ha : m < s) (hb : m ≤ t) :
    (m:ℝ) + 1/3 ≤ Real.sqrt ((s:ℝ)*t) := by
  apply Real.le_sqrt_of_sq_le
  have h1 : (m:ℝ)+1 ≤ s := by exact_mod_cast ha
  have h2 : (m:ℝ) ≤ t := by exact_mod_cast hb
  have h3 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have h4 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  by_cases hz : m = 0
  · subst m
    push_cast
    nlinarith
  · have h5 : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)]

theorem equal_sides (e : Rel V) (S T : Finset V)
    (h : boost V ≤ val (hard e) S T) : S = T := by
  have hp : 0 < boost V := boost_pos
  have hs : 0 < S.card := by
    by_contra! hh
    simp [val,Nat.eq_zero_of_le_zero hh] at h
    exact not_lt_of_ge h hp
  have ht : 0 < T.card := by
    by_contra! hh
    simp [val,Nat.eq_zero_of_le_zero hh] at h
    exact not_lt_of_ge h hp
  by_contra hn
  have hl : (S ∩ T).card ≤ S.card := card_le_card inter_subset_left
  have hr : (S ∩ T).card ≤ T.card := card_le_card inter_subset_right
  have hg : ((S ∩ T).card:ℝ) + 1/3 ≤ Real.sqrt ((S.card:ℝ)*T.card) := by
    rcases hl.eq_or_lt with he|he
    · rw [mul_comm]
      refine gap ht hs (hr.lt_of_ne ?_) hl
      intro he'
      exact hn ((eq_of_subset_of_card_le inter_subset_left he.ge).symm.trans
        (eq_of_subset_of_card_le inter_subset_right he'.ge))
    · exact gap hs ht he hr
  have hu := (le_div_iff₀ (by positivity : 0 < Real.sqrt ((S.card:ℝ)*T.card))).mp h
  rw [calc_sub] at hu
  have h1 := (hu.trans (abs_add_le _ _)).trans (add_le_add le_rfl (off_bound e S T))
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.le)] at h1
  have h2 := mul_le_mul_of_nonneg_left hg hp.le
  unfold boost at h1 h2
  linarith only [h1,h2,pos (V:=V)]

theorem reduction (e : Rel V) (v : V) (S T : Finset V)
    (best : ∀ U W, val (hard e) U W ≤ val (hard e) S T) :
    S = T ∧ complete e S ∧ ∀ U, complete e U → U.card ≤ S.card := by
  have h0 : complete e {v} := by simp [complete]
  have hb := best {v} {v}
  rw [at_clique e _ (singleton_nonempty _) h0] at hb
  simp at hb
  have hst := equal_sides e S T hb
  subst T
  have hp := boost_pos (V:=V)
  have hs : S.Nonempty := by
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn,val] at hb
    linarith
  have hc : complete e S := by
    by_contra hn
    have h1 := broken e S hn
    have h2 := (abs_le.mp (off_bound e S S)).1
    have hh : 1 ≤ (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
    rw [val,calc_sub,inter_self,Real.sqrt_mul_self (by positivity)] at hb
    have h3 := (le_div_iff₀ (by linarith : 0 < (S.card:ℝ))).mp hb
    have h4 := mul_le_mul_of_nonneg_right hh hp.le
    unfold boost at h3 h4
    rcases le_total 0 ((S.card:ℝ)*(4*cost V)+sub (off e) S S) with h|h
    · rw [abs_of_nonneg h] at h3
      linarith
    · rw [abs_of_nonpos h] at h3
      linarith [pos (V:=V)]
  refine ⟨rfl,hc,fun U hu => ?_⟩
  rcases U.eq_empty_or_nonempty with he|he
  · simp [he]
  have h := best U U
  rw [at_clique e _ he hu,at_clique e _ hs hc] at h
  exact_mod_cast (show (U.card:ℝ) ≤ S.card by linarith)

end GraphRegularity.Clique

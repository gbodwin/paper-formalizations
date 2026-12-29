import Notes.Regularity

noncomputable section
namespace Notes
open Finset
open scoped Classical

variable {V : Type*}

def Refines (Q P : Parts V) := ∀ U ∈ Q, ∃ W ∈ P, U ⊆ W

theorem flat_refinement {Q P : Parts V} {B : Mat V V} {c : Pair V → ℝ}
    (hb : OnBlocks B P c) (hr : Refines Q P) : ∃ b, OnBlocks B Q b := by
  unfold Refines at hr
  choose! parent hm hs using hr
  refine ⟨fun p => c (parent p.1,parent p.2),?_⟩
  intro U hu W hw x hx y hy
  exact hb _ (hm U hu) _ (hm W hw) _ (hs U hu hx) _ (hs W hw hy)

def Uniform (Q : Parts V) (d : ℕ) := ∀ U ∈ Q, U.card = d

theorem uniform_mass (A : Mat V V) (Q : Parts V) {d : ℕ} (hd : Uniform Q d) (e : ℝ) :
    e * ((irregular A Q e).card : ℝ) * (d : ℝ)^2 ≤ total A Q := by
  have heq : ∑ p ∈ irregular A Q e, area p = ((irregular A Q e).card : ℝ) * (d : ℝ)^2 := by
    calc
      _ = ∑ _p ∈ irregular A Q e, (d : ℝ)^2 := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
        rw [area,hd _ h₁,hd _ h₂,sq]
      _ = _ := by simp
  rw [mul_assoc, ← heq]
  exact mass _ _ _

variable [Fintype V]

def leftover (Q : Parts V) := (Q.biUnion id)ᶜ

theorem packing (P : Parts V) {d : ℕ} (hd : 0 < d) :
    ∃ Q : Parts V, Proper Q ∧ Uniform Q d ∧ Refines Q P ∧
      ∀ U ∈ P, (U ∩ leftover Q).card < d := by
  let good (Q : Parts V) := Proper Q ∧ Uniform Q d ∧ Refines Q P
  have he : (univ.filter good).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [good,Proper,Separated,Uniform,Refines]⟩⟩
  obtain ⟨Q,hQ,hmax⟩ := exists_max_image (univ.filter good) card he
  obtain ⟨hq,hu,hr⟩ := (mem_filter.mp hQ).2
  refine ⟨Q,hq,hu,hr,?_⟩
  intro U hU
  by_contra! bad
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq bad
  have hs' : S.Nonempty := card_pos.mp (hc.symm ▸ hd)
  have dis (W : Finset V) (hw : W ∈ Q) : Disjoint S W := by
    apply disjoint_left.mpr
    intro x hx hy
    exact mem_compl.mp (mem_inter.mp (hs hx)).2 (mem_biUnion.mpr ⟨W,hw,hy⟩)
  have hn : S ∉ Q := by
    obtain ⟨x,hx⟩ := hs'
    exact fun h => disjoint_left.mp (dis S h) hx hx
  have ins : good (insert S Q) := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · rw [Separated,coe_insert,Set.pairwiseDisjoint_insert]
      exact ⟨hq.1,fun W hw _ => dis W hw⟩
    · intro W hw
      rcases mem_insert.mp hw with rfl | h
      · assumption
      · exact hq.2 W h
    · intro W hw
      rcases mem_insert.mp hw with rfl | h
      · assumption
      · exact hu W h
    · intro W hw
      rcases mem_insert.mp hw with rfl | h
      · exact ⟨U,hU,hs.trans inter_subset_left⟩
      · exact hr W h
  have hle := hmax (insert S Q) (mem_filter.mpr ⟨mem_univ _,ins⟩)
  rw [card_insert_of_notMem hn] at hle
  omega

theorem count_uniform (Q : Parts V) (hq : Separated Q) {d : ℕ} (hu : Uniform Q d) :
    (leftover Q).card + Q.card * d = Fintype.card V := by
  have h := card_compl_add_card (Q.biUnion id)
  rw [card_biUnion hq, sum_congr rfl (show ∀ U ∈ Q, (id U).card = d from hu)] at h
  simpa [leftover] using h

theorem equitable {P : Parts V} (hp : Partition P) {K m : ℕ} (hc : P.card ≤ K)
    (hk : 0 < K) (hm : 0 < m) :
    ∃ (Q : Parts V) (d : ℕ), Proper Q ∧ Uniform Q d ∧ 0 < d ∧ Refines Q P ∧
      Q.card ≤ m*K ∧ (leftover Q).card * m ≤ Fintype.card V := by
  let t := Fintype.card V / (m*K)
  obtain ⟨Q,hq,hu,hr,hl⟩ := packing P (Nat.succ_pos t)
  refine ⟨Q,t+1,hq,hu,Nat.succ_pos _,hr,?_,?_⟩
  · have hb : Fintype.card V < (t+1)*(m*K) :=
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos hm hk)).mp (Nat.lt_succ_self t)
    have hn := count_uniform Q hq.1 hu
    by_contra! bad
    have hle := Nat.mul_le_mul_right (t+1) bad.le
    rw [mul_comm (m*K)] at hle
    exact (not_le_of_gt hb) (hle.trans ((Nat.le_add_left _ _).trans_eq hn))
  · have hsum : (leftover Q).card = ∑ U ∈ P, (U ∩ leftover Q).card := by
      have h := sum_parts hp (leftover Q) (fun _ => (1:ℝ))
      simp only [sum_const,nsmul_eq_mul,mul_one] at h
      exact_mod_cast h.symm
    rw [hsum]
    calc
      _ ≤ (∑ _U ∈ P, t) * m :=
        Nat.mul_le_mul_right _ (sum_le_sum fun U hU => Nat.le_of_lt_succ (hl U hU))
      _ = P.card * t * m := by simp
      _ ≤ K * t * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      _ = t * (m*K) := by ring
      _ ≤ _ := Nat.div_mul_le_self _ _

def equalRounds (e : ℝ) := rounds (e^2 / 4)

theorem multiplier {e : ℝ} (he : 0 < e) :
    1 < e * ((equalRounds e + 2 : ℕ) : ℝ) := by
  have hf : 1 / (e^2/4)^2 < (equalRounds e : ℝ) + 1 := Nat.lt_floor_add_one _
  push_cast
  by_cases h : e ≤ 1
  · have hle : (e^2/4)^2 ≤ e := by
      have h1 : e^2 ≤ e := by nlinarith
      have h2 : 0 ≤ e^2 / 4 := by positivity
      nlinarith
    have hdiv : 1 / e ≤ 1 / (e^2/4)^2 := one_div_le_one_div_of_le (by positivity) hle
    rw [mul_comm,← div_lt_iff₀ he]
    linarith
  · nlinarith [show 0 ≤ (equalRounds e : ℝ) by positivity]

theorem theorem11 (G : SimpleGraph V) [Nonempty V] {e : ℝ} (he : 0 < e) :
    ∃ (Q : Parts V) (d : ℕ), Proper Q ∧ Uniform Q d ∧ 0 < d ∧ 0 < Q.card ∧
      Q.card ≤ tower (5 * equalRounds e + 1) ∧
      ((leftover Q).card : ℝ) < e * Fintype.card V ∧
      ((irregular (adj G) Q e).card : ℝ) ≤ e * (Q.card : ℝ)^2 := by
  let r := equalRounds e
  let m := r + 2
  have hm : 0 < m := by omega
  have he' : 0 < e^2 / 4 := by positivity
  obtain ⟨k,hk,B,hB,h⟩ := theorem6 (adj G) he' (demand m)
  obtain ⟨P,hp,hc,c,hb⟩ := refine_cut hB
  obtain ⟨Q,d,hq,hu,hd,hr,hn,hl⟩ := equitable hp hc (by positivity) hm
  have hcount := count_uniform Q hq.1 hu
  have hN := Fintype.card_pos (α := V)
  have hhalf : Fintype.card V ≤ 2 * (Q.card*d) := by
    have h2 := Nat.mul_le_mul_left (leftover Q).card (show 2 ≤ m by omega)
    omega
  have hqpos : 0 < Q.card := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,zero_mul] at hhalf
    omega
  refine ⟨Q,d,hq,hu,hd,hqpos,?_,?_,?_⟩
  · have hs : m ≤ tower (r+1) := tower_start (r+1)
    have hs' := tower_steps hs r
    rw [show 5 * equalRounds e + 1 = r + 1 + 4*r by unfold r; omega]
    exact hn.trans ((Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide) hk)).trans hs')
  · apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ m by positivity)
    calc
      _ ≤ (Fintype.card V : ℝ) := by exact_mod_cast hl
      _ < _ := by
        have ht := mul_lt_mul_of_pos_right (multiplier he) (show (0:ℝ) < Fintype.card V by positivity)
        change 1 * _ < e * (m:ℝ) * _ at ht
        linarith
  · obtain ⟨b,hb'⟩ := flat_refinement hb hr
    have ht := discrepancy_bound G hq.1 hb' he' (Nat.pow_le_pow_left hn 2) h
    have hs : (Fintype.card V : ℝ) ≤ 2 * ((Q.card:ℝ)*d) := by exact_mod_cast hhalf
    apply le_of_mul_le_mul_right _ (show 0 < (d : ℝ)^2 by positivity)
    apply le_of_mul_le_mul_left _ he
    rw [← mul_assoc e _ ((d:ℝ)^2)]
    calc
      _ ≤ total (adj G) Q := uniform_mass _ _ hu _
      _ ≤ e^2/4 * (Fintype.card V : ℝ)^2 := ht.le
      _ ≤ e^2/4 * (2 * ((Q.card:ℝ)*d))^2 := by gcongr
      _ = _ := by ring
end Notes

import SparseCut

noncomputable section
namespace Directed.Accepted
open Finset

theorem harmonic_pos {m : ℕ} (h : 0 < m) : 0 < harmonic m := by
  exact sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr h.ne')

theorem harmonicThreshold {I : Type} {P : Finset I} {δ : I → ℝ}
    (nn : ∀ j ∈ P, 0 ≤ δ j) (unit : ∑ j ∈ P, δ j = 1) :
    ∃ t : ℝ, 0 < t ∧ 1 / harmonic P.card ≤ t * (top P δ t).card := by
  have p : P.Nonempty := by
    by_contra e
    norm_num [not_nonempty_iff_eq_empty.mp e] at unit
  obtain ⟨i,hi,m⟩ := exists_max_image P (fun j => δ j * (top P δ (δ j)).card) p
  have u := nn i hi
  have h := unit.ge.trans (integrate P δ _ (mul_nonneg u (by positivity)) m)
  exact ⟨δ i,lt_of_le_of_ne u (fun e => by rw [←e] at h; norm_num at h),
    (div_le_iff₀ (harmonic_pos (card_pos.mpr p))).mpr h⟩

/-- Uniform absorption of the additional harmonic loss, for any subset of ordered pairs. -/
theorem harmonic_subpoly {m n : ℕ} (hm : m ≤ n^2) (k : ℕ)
    (hn : 2^((772*(2*k)+1)^2) < n) : (harmonic m * slack n : ℝ)^k ≤ n := by
  let d := depth n
  have logb : m.log2 ≤ d^2*2 := by
    by_cases z : m = 0
    · simp [z]
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact (Nat.log2_self_le z).trans (hm.trans (Nat.pow_le_pow_left (depth_le n) _))
  have hd : 1 ≤ d := depth_pos n
  have hb : m.log2 + 2 ≤ 2^(193*d) := by
    have e : d+1 ≤ 2^d := Nat.lt_two_pow_self
    calc
      _ ≤ 2*(d+1)^2 := by nlinarith
      _ ≤ 2*(2^d)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
      _ = 2^(d*2+1) := by rw [pow_succ' 2 (d*2),pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : harmonic m ≤ (slack n:ℝ) := (harmonic_le m).trans (by
    unfold slack
    exact_mod_cast hb)
  have hn' : (0:ℝ) ≤ harmonic m := sum_nonneg fun _ _ => by positivity
  have hp : (0:ℝ) ≤ slack n := zero_le_one.trans (slack_one n)
  apply le_trans _ (subpolynomial (K:=ℝ) (2*k) n hn)
  rw [pow_mul,sq]
  gcongr

variable {V E : Type} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E]
  {g : Edge.Graph V E} {P : Finset (V × V)} {c ℓ : E → ℝ} {δ : V × V → ℝ}

def separated (g : Edge.Graph V E) (P : Finset (V × V)) (X : Finset E) :=
  P.filter fun j => ¬ Edge.Walk g (univ \ X) j.1 j.2

def minimumCover (g : Edge.Graph V E) (D : Finset (V × V)) (c u : E → ℝ) : Prop :=
  (∀ e, 0 ≤ u e) ∧ Covers (Edge.rows g D) u ∧
    ∀ v, (∀ e, 0 ≤ v e) → Covers (Edge.rows g D) v → bill c u ≤ bill c v

/-- Corrected Corollary 7. Every qualifying threshold works. The same cut works
for every minimum-cost fractional multicut on its superlevel demands. -/
theorem roundAt (hc : ∀ e, 0 ≤ c e) (hl : ∀ e, 0 ≤ ℓ e)
    (unit : ∑ j ∈ P, δ j = 1)
    (path : ∀ j ∈ P, ∀ S, Edge.Walk g S j.1 j.2 → δ j ≤ ∑ e ∈ S, ℓ e)
    {t : ℝ} (ht : 0 < t) (score : 1 / harmonic P.card ≤ t * (top P δ t).card) :
    let D := top P δ t
    D.Nonempty ∧ D ⊆ P ∧ Covers (Edge.rows g D) (fun e => ℓ e/t) ∧
      (∃ u, minimumCover g D c u) ∧
      ∃ X : Finset E, D ⊆ separated g P X ∧ (separated g P X).Nonempty ∧
        ∀ u, minimumCover g D c u →
          ∀ r s : ℝ, 1 ≤ r → (Fintype.card V:ℝ) ≤ r^3 → 0 ≤ s → ∑ e, u e ≤ s^2 →
            (∑ e ∈ X, c e) / (separated g P X).card ≤
            bill c ℓ * (harmonic P.card * slack (Fintype.card V)) * min r s := by
  have pp : P.Nonempty := by
    by_contra e
    norm_num [not_nonempty_iff_eq_empty.mp e] at unit
  have hh := harmonic_pos (card_pos.mpr pp)
  let D := top P δ t
  have z : 1 ≤ t * D.card * harmonic P.card := (div_le_iff₀ hh).mp score
  have live : D.Nonempty := by
    by_contra e
    norm_num [not_nonempty_iff_eq_empty.mp e] at z
  let w := fun e => ℓ e/t
  have hw : ∀ e, 0 ≤ w e := fun i => div_nonneg (hl i) ht.le
  have cov : Covers (Edge.rows g D) w := by
    apply Edge.covers_iff.mpr
    intro j hj S a
    obtain ⟨jp,hi⟩ := mem_filter.mp hj
    unfold w
    rw [show (∑ e ∈ S, ℓ e / t) = (∑ e ∈ S, ℓ e) / t from by
      simp only [div_eq_mul_inv, sum_mul],le_div_iff₀ ht,one_mul]
    exact hi.trans (path j jp S a)
  obtain ⟨f,u,o⟩ := strong hc cov.no_empty
  obtain ⟨X,x⟩ := (winners_iff (c:=c)).mpr cov.no_empty
  have hx : Hits (Edge.rows g D) X := (mem_winners.mp x).1
  have sx : D ⊆ separated g P X := by
    intro j hj
    refine mem_filter.mpr ⟨(mem_filter.mp hj).1,?_⟩
    intro walk
    obtain ⟨e,a,b⟩ := hx _ (Edge.mem_rows.mpr ⟨j,hj,walk⟩)
    exact (mem_sdiff.mp a).2 b
  refine ⟨live,filter_subset ..,cov,⟨u,o.2.1,o.2.2.1,o.bounds.2⟩,X,sx,live.mono sx,?_⟩
  intro v q r s hr hn hs hW
  have opt : Optimal c v f := ⟨o.1,q.1,q.2.1,o.2.2.2.trans
    (le_antisymm (o.bounds.2 v q.1 q.2.1) (q.2.2 u o.2.1 o.2.2.1))⟩
  have le := (edge_gap hc hr hn hs hW opt x).2.2.1
  have cost := weak opt.1 hw cov
  have e : bill c w = bill c ℓ / t := by
    unfold bill w
    simp only [div_eq_mul_inv,sum_mul,mul_assoc]
  rw [e] at cost
  have p : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr live)
  have b : 0 ≤ bill c ℓ := sum_nonneg fun i _ => mul_nonneg (hc i) (hl i)
  have sc : 0 ≤ (slack (Fintype.card V):ℝ)*min r s := mul_nonneg (zero_le_one.trans (slack_one _))
    (le_min (zero_le_one.trans hr) hs)
  apply le_trans (div_le_div_of_nonneg_left (sum_nonneg fun i _ => hc i) p
    (Nat.cast_le.mpr (card_le_card sx)))
  apply (div_le_iff₀ p).mpr
  apply le.trans
  apply le_trans (mul_le_mul_of_nonneg_right cost sc)
  rw [div_mul_eq_mul_div,div_le_iff₀ ht]
  exact (le_mul_of_one_le_right (mul_nonneg b sc) z).trans_eq (by ring)

/-- Ratio form at positive sparse LP value. Applies to every normalized feasible
solution, in particular to the chosen optimal one. The uniform eventual estimate
is independent of all costs, lengths, ties and thresholds. -/
theorem corollary7 (hc : ∀ e, 0 ≤ c e) (hl : ∀ e, 0 ≤ ℓ e)
    (nn : ∀ j ∈ P, 0 ≤ δ j) (unit : ∑ j ∈ P, δ j = 1)
    (path : ∀ j ∈ P, ∀ S, Edge.Walk g S j.1 j.2 → δ j ≤ ∑ e ∈ S, ℓ e)
    (pos : 0 < bill c ℓ) :
    let n := Fintype.card V
    let F := harmonic P.card * (slack n : ℝ)
    (∀ k : ℕ, 2^((772*(2*k)+1)^2) < n → F^k ≤ n) ∧
    ∃ t : ℝ, 0 < t ∧ 1 / harmonic P.card ≤ t * (top P δ t).card ∧
      let D := top P δ t
      D.Nonempty ∧ D ⊆ P ∧ Covers (Edge.rows g D) (fun e => ℓ e/t) ∧
        (∃ u, minimumCover g D c u) ∧
        ∃ X : Finset E, D ⊆ separated g P X ∧ (separated g P X).Nonempty ∧
          ∀ u, minimumCover g D c u →
            ∀ r s : ℝ, 1 ≤ r → (n:ℝ) ≤ r^3 → 0 ≤ s → ∑ e, u e ≤ s^2 →
              ((∑ e ∈ X, c e) / (separated g P X).card) / bill c ℓ ≤ F * min r s := by
  have hP : P.card ≤ (Fintype.card V)^2 := by
    simpa only [Fintype.card_prod,sq] using card_le_univ P
  obtain ⟨t,ht,score⟩ := harmonicThreshold nn unit
  obtain ⟨a,b,d,e,X,x,y,h⟩ := roundAt hc hl unit path ht score
  refine ⟨harmonic_subpoly hP,t,ht,score,a,b,d,e,X,x,y,?_⟩
  intro u hu r s hr hn hs hw
  exact (div_le_iff₀ pos).mpr ((h u hu r s hr hn hs hw).trans_eq (by ring))
end Directed.Accepted

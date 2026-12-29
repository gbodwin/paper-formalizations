import BodwinFlics.StatementCheck
import BodwinFlics.GeneralConstruction
import BodwinFlics.Cutoff
import BodwinFlics.Expected

/-! Additional interfaces for arXiv:2406.04459v3. All constants and
finite parameter restrictions occur explicitly in these statements. -/
namespace BodwinFlics
open SimpleGraph LightSpanners VFTSpanners Finset
attribute [local instance] Classical.propDecidable
variable {n N k s c r d D : ℕ}

/-- §1.1, immediately after Theorem 6. Compare the sets of upper bounds
without assuming either extremum is attained. -/
theorem girth_spanner_equivalence (n : ℕ) {t : ℝ} (ht : 1 ≤ t) (L : ℝ) :
    (∀ X : Input n, ∃ H, IsSpanner X.G H X.w t ∧ X.ratio H ≤ L) ↔
    (∀ Y : Input n, Above Y (t+1) → Y.ratio Y.G ≤ L) := by
  constructor
  · intro h Y hg
    obtain ⟨H,hs,hL⟩ := h Y
    rwa [theorem6_rigid Y.nonneg hg hs] at hL
  · intro h X
    obtain ⟨hs,_,hg,T,ht',hT⟩ := greedyOutput_preliminaries X.G X.w t ht X.nonneg
      (X.mst.2.1.connected.mono X.mst.1)
    let Y : Input n := ⟨greedyOutput X.G X.w t,X.w,X.positive,T,
      ⟨ht',hT.2.1,fun U hU hu => hT.2.2 U (hU.trans hs.1) hu⟩⟩
    refine ⟨Y.G,hs,?_⟩
    rw [X.ratio_eq _ T hT]
    exact h Y hg

/-- §1, footnote 1. A connected unweighted high-girth instance keeps
every edge. The same density constant works after clearing roots. -/
theorem unit_lower_bound (hn : 2 ≤ n) (X : Input n) (hu : UnitWeight X)
    (hg : HighGirth X.G (2*k)) {A : ℝ}
    (hd : (n:ℝ)^(k+1) ≤ A*(X.G.edgeFinset.card:ℝ)^k)
    (H : SimpleGraph (Fin n)) (hs : IsSpanner X.G H X.w (2*(k:ℝ)-1)) :
    H = X.G ∧ (n:ℝ) ≤ A * X.ratio H ^ k := by
  have hw : WeightedGirthAbove X.G X.w (2*(k:ℝ)-1+1) := by
    intro a p hp e _
    rw [sub_add_cancel,hu e,mul_one,show X.w = fun _ => 1 from funext hu,unit_walk]
    exact_mod_cast hg a p hp
  have he := theorem6_rigid X.nonneg hw hs
  refine ⟨he,?_⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [he,unweighted_ratio X hu,div_pow,← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < (n:ℝ)-1) k)).mpr
  apply le_trans _ hd
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith) _) (Nat.cast_nonneg _)

/-- Corollary 5 as a family indexed by every positive order. Its
asymptotic estimate holds already from 2. At 1 the ratio is 0/0. -/
theorem corollary5_positive_orders (hk : 2 ≤ k) (hg : GC (k-1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ X : Input n, ∀ H, IsSpanner X.G H X.w (2*(k:ℝ)-1) →
        (n = 1 → X.ratio H = 0) ∧ (2 ≤ n → (n:ℝ)^2 ≤ C * X.ratio H ^ (2*k-1)) := by
  obtain ⟨C,hC,h⟩ := corollary5_all_nontrivial_orders hk hg
  refine ⟨C,hC,fun n hn => ?_⟩
  by_cases hn' : 2 ≤ n
  · obtain ⟨X,hX⟩ := h n hn'
    exact ⟨X,fun H hs => ⟨fun _ => by omega,fun _ => hX H hs⟩⟩
  obtain ⟨X,hu,_,_,hr⟩ := unit_tree n hn
  refine ⟨X,fun H hs => ⟨fun h1 => ?_,fun _ => by omega⟩⟩
  rw [hr _ _ hs,unweighted_ratio X hu]
  simp [h1]

set_option maxHeartbeats 900000 in
/-- Lemma 10 with a single constant for all c. Use the same vertex
splitting step with cap 2t², so the maximum degree raised to r is
at most the new order. This also retains the density lower bound. -/
theorem lemma10_uniform (hr : 1 ≤ r) (hg : GC r) :
    ∃ C : ℕ, 4 ≤ C ∧ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∃ m : ℕ, (C*t^2)^r ≤ m ∧ m ≤ (C+1)*(5*(C*t^2)^r) ∧
        ∃ G : SimpleGraph (Fin m), (∃ b, TwoColored G b) ∧ HighGirth G (2*r+1) ∧
          (∀ u, t^2 ≤ G.degree u ∧ G.degree u ≤ 2*t^2) ∧
          t^2*(C*t^2)^r ≤ G.edgeFinset.card ∧
          (∀ {u v : Fin m} (e : G.Adj u v) (c : ℕ), 1 ≤ c →
            (cyclesThrough e (2*r+2*c)).card ^ r ≤ m^(r+(2*c-1))) := by
  obtain ⟨C,hC,t₀,ht₀,h⟩ := lemma10_family hr hg
  refine ⟨C,hC,t₀,ht₀,fun t ht => ?_⟩
  obtain ⟨n,hn,F,⟨b,hb⟩,hf,hd,he,_,_⟩ := h t ht
  let d := 2*t^2
  have ht' : 0 < t := by omega
  have hd' : 0 < d := by unfold d; positivity
  let J := splitGraph F d
  let m := Fintype.card (Copies F d)
  have hJ : ∀ x, t^2 ≤ J.degree x ∧ J.degree x ≤ d :=
    split_degree F d hd' le_rfl (fun u => (hd u).1)
  have hmin : (C*t^2)^r ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hd'
    calc
      _ = 2*(t^2*(C*t^2)^r) := by unfold d; ring
      _ ≤ 2*J.edgeFinset.card := by unfold J; rw [split_edge_count]; exact Nat.mul_le_mul_left _ he
      _ ≤ m*d := by
        rw [← sum_degrees_eq_twice_card_edges]
        simpa [m] using sum_le_sum (s := univ) (fun x _ => (hJ x).2)
  have hmax : m ≤ (C+1)*(5*(C*t^2)^r) := by
    apply le_trans _ (Nat.mul_le_mul_left (C+1) hn)
    apply Nat.le_of_mul_le_mul_right _ hd'
    apply (copies_count F d).trans
    rw [Fintype.card_fin, ← sum_degrees_eq_twice_card_edges]
    have hi : ∑ u, F.degree u ≤ n*(C*d) := by
      have ha : C*t^2 ≤ C*d := Nat.mul_le_mul_left _ (by unfold d; omega)
      simpa using sum_le_sum (s := univ) (fun x _ => (hd x).2.trans ha)
    exact (Nat.add_le_add_right hi _).trans (le_of_eq (by ring))
  let G := J.overFin (show Fintype.card (Copies F d) = m from rfl)
  let i : J ≃g G := J.overFinIso rfl
  have hG : HighGirth G (2*r+1) := by
    intro a p hp
    simpa using split_girth F d hf (i.symm a) (p.map i.symm.toHom) (hp.map i.symm.injective)
  have hdeg : ∀ u, t^2 ≤ G.degree u ∧ G.degree u ≤ d := by
    intro u
    rw [← i.symm.degree_eq u]
    exact hJ _
  refine ⟨m,hmin,hmax,G,⟨fun x => b (i.symm x).1,?_⟩,hG,hdeg,?_,?_⟩
  · exact fun _ _ hxy => hb ((forgetCopy F d).map_rel (i.symm.map_rel_iff.mpr hxy))
  · rw [← i.card_edgeFinset_eq]
    unfold J
    rw [split_edge_count]
    exact he
  · intro u v e c hc
    have hi : HighGirth G (2*r) := fun x p hp => Nat.lt_of_succ_lt (hG x p hp)
    have hb' := lemma10_edge_count hi d (fun i => (hdeg i).2) e c hc
    rw [Fintype.card_fin] at hb'
    have hdlo : d^r ≤ m :=
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (show 2 ≤ C by omega)) _).trans hmin
    apply (Nat.pow_le_pow_left hb' r).trans
    rw [mul_pow,← pow_mul,Nat.mul_comm (2*c-1) r,pow_mul,pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdlo _)

/-- Lemma 14 with the degree hypothesis and the parameter inequality
in terms of the source order, without an intermediate factorial assumption. -/
theorem lemma14_from_regime {F : SimpleGraph (Fin n)} {u v : Fin n}
    (h : 4*(k*s)*n ≤ N) (hk : 2 ≤ k) (hs : 3 ≤ s) (hg : HighGirth F (2*k-1))
    (hd : ∀ i, F.degree i ≤ d) (e : F.Adj u v)
    (hD : 1 ≤ D) (hd' : d^(k-1) ≤ D^(k-1)*n) (hc : Regime k c n s D) :
    4^(c+1) * (∑ ω : Experiment n k s, (liftedCycles h ω e c).card) ≤
      Fintype.card (Experiment n k s) :=
  lemma14 h hk hs hg hd e (cutoff_of_regime hk hD hd' hc)

private theorem four_k_le (hk : 2 ≤ k) : 4*k ≤ 8^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-1 = k-1+1 by omega,pow_succ]
    omega

/-- Lemma 11 with a uniform constant. The factor B is the reciprocal
density constant and at least a 1/P fraction of the weight survives. -/
theorem lemma11_uniform {P B R M : ℝ} (hk : 2 ≤ k) (hs : 3 ≤ s)
    (hn : 1 ≤ n) (hP : 0 ≤ P) (hB : 0 ≤ B) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hden : (n:ℝ)^k ≤ B^(k-1)*M^(k-1))
    (hN : N = 4*(k*s)*n) (hL : M*s ≤ P*((N:ℝ)-1)*R) :
    (N:ℝ) ≤ (32*B*P*(k:ℝ))^(k-1) * s * R^(k-1) := by
  have hu : 4*(k:ℝ) ≤ 8^(k-1) := by exact_mod_cast four_k_le hk
  apply (lemma11_scale hk hs hn hP (pow_nonneg hB _) hR hM hden hN hL).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he : (4*(k:ℝ))^k = (4*(k:ℝ))^(k-1)*(4*(k:ℝ)) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [he]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ (4*(k:ℝ))^(k-1))) (by positivity)).trans
  rw [← mul_pow,← mul_pow,← mul_pow]
  exact le_of_eq (congrArg (fun x : ℝ => x^(k-1)) (by ring))

/-- §§2.2–2.4 for varying k. No asymptotic choice of c or factorial
condition remains. Use the output size in the displayed inequality. -/
theorem variable_parameters (F : SimpleGraph (Fin n))
    (hk : 2 ≤ k) (hs : 3 ≤ s) (hn : 1 ≤ n) (hg : HighGirth F (2*k-1))
    (hbip : ∃ b, TwoColored F b) (hd : ∀ i, F.degree i ≤ d)
    (hD : 1 ≤ D) (hd' : d^(k-1) ≤ D^(k-1)*n)
    {B : ℝ} (hB : 0 ≤ B) (hden : (n:ℝ)^k ≤ B^(k-1)*(F.edgeFinset.card:ℝ)^(k-1))
    (hN : N = 4*(k*s)*n) (hc : c = k/s)
    (hr : (64*D)^cutoffPower k c * N^(k+2*c) ≤
      4^(k+2*c) * (k*s)^(cutoffPower k c + (k+2*c))) :
    ∃ X : Input N, WeightedGirthAbove X.G X.w (threshold k s) ∧
      ∀ H, IsSpanner X.G H X.w (stretch k (s:ℝ)⁻¹) →
        (N:ℝ) ≤ (32*B*2*(k:ℝ))^(k-1) * s * X.ratio H^(k-1) := by
  have hreg : Regime k (k/s) n s D := by
    rw [← hc,regime_output hk hs,mul_assoc 4 k s,← hN]
    exact hr
  have hp : 0 < k*s := by positivity
  have hbig : 3*(k*s) < N := by
    rw [hN]
    have := Nat.mul_le_mul_left (4*(k*s)) hn
    omega
  have ht : threshold k s < N := by
    calc
      _ ≤ threshold k s * s := le_mul_of_one_le_right
        (by unfold threshold; positivity) (by exact_mod_cast (show 1 ≤ s by omega))
      _ ≤ 3*↑(k*s) := threshold_cap hs k
      _ < _ := by exact_mod_cast hbig
  obtain ⟨X,hX,hL⟩ := general_construction F hk hs hg hbip hd
    (all_cutoffs hk hn hD hd' hreg) (by omega : 3 ≤ N) ht hN.ge
  refine ⟨X,hX,fun H hH => ?_⟩
  rw [construction_rigid k (by positivity : 0 ≤ (s:ℝ)⁻¹) X.nonneg hX hH]
  exact lemma11_uniform hk hs hn (by norm_num) hB (X.ratio_nonneg _) (Nat.cast_nonneg _)
    hden hN hL

/-- §2.4, the denominator when collecting the powers of ε. -/
theorem cutoff_exponent (hk : 2 ≤ k) (c : ℕ) :
    cutoffPower k c + (k+2*c) = 2*k^2+2*k*c-k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  apply Nat.eq_sub_of_add_eq
  unfold cutoffPower
  rw [show 2+j-1 = j+1 by omega]
  ring

/-- The qualitative superconstant observation following Theorem 4.
One can let k tend to infinity slowly, staying below log₂ n. No uniform
rate or uniformity in the constants from the conjecture is assumed. -/
theorem slowly_growing (hg : ∀ j : ℕ, 1 ≤ j → GC j) :
    ∃ (K : ℕ → ℕ) (A B : ℕ → ℝ),
      (∀ j : ℕ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → j ≤ K n) ∧
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        2 ≤ K n ∧ 2^(K n) ≤ n ∧ 0 < A (K n) ∧ 0 < B (K n) ∧
        ∃ (ε : ℝ) (X : Input n), Scale (K n) n (A (K n)) ε ∧
          (K n : ℝ)*ε < 1 ∧
          ∀ H, IsSpanner X.G H X.w (stretch (K n) ε) →
            (n:ℝ) ≤ B (K n) * ε * X.ratio H ^ K n := by
  have all (j : ℕ) : LowerFamily (j+2) := theorem4 (by omega) (hg _ (by omega))
  unfold LowerFamily at all
  choose a b hab using all
  have witness (j : ℕ) := (hab j).2.2
  choose start hw using witness
  let P := fun n j : ℕ =>
    start j ≤ n ∧ 2^(j+2) ≤ n ∧ a j * ((j:ℝ)+2)^(2*(j+2)-1) < n
  have bound (j : ℕ) : ∃ m : ℕ, ∀ n, m ≤ n → j ≤ n ∧ P n j := by
    obtain ⟨s,hs⟩ := exists_nat_gt (a j * ((j:ℝ)+2)^(2*(j+2)-1))
    refine ⟨max (max j s) (max (start j) (2^(j+2))),fun n hn =>
      ⟨by omega,by omega,by omega,hs.trans_le (Nat.cast_le.mpr (by omega))⟩⟩
  let f (n : ℕ) := Nat.findGreatest (P n) n
  refine ⟨fun n => f n + 2,fun k => a (k-2),fun k => b (k-2),?_,?_⟩
  · intro j
    obtain ⟨m,h⟩ := bound j
    exact ⟨m,fun n hn => (Nat.le_findGreatest (h n hn).1 (h n hn).2).trans
      (Nat.le_add_right (f n) 2)⟩
  obtain ⟨m,hm⟩ := bound 0
  refine ⟨m,fun n hn => ?_⟩
  have hj : P n (f n) := Nat.findGreatest_spec (hm n hn).1 (hm n hn).2
  obtain ⟨ε,X,hε,hX⟩ := hw (f n) n hj.1
  simp only [Nat.add_sub_cancel]
  refine ⟨by omega,hj.2.1,(hab _).1,(hab _).2.1,ε,X,hε,?_,hX⟩
  have he := hε.2.2.2
  have hp := hε.1
  let j := f n
  have hsmall : (((j:ℝ)+2)*ε)^(2*(j+2)-1) < 1 := by
    apply (mul_lt_mul_iff_left₀ (by exact_mod_cast
      (show 0 < n from (by positivity : 0 < 2^(j+2)).trans_le hj.2.1) : 0 < (n:ℝ))).mp
    rw [mul_pow,mul_assoc,one_mul]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_lt
      (by rw [mul_comm]; exact hj.2.2)
  push_cast
  by_contra! h
  exact (not_le.mpr hsmall) (one_le_pow₀ h)

/-- A maximum-edge witness at a positive order can be used directly
for the comparison involving the weight of a spanning tree. -/
theorem connected_extremizer (hn : 1 ≤ n) (k : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ HighGirth G (2*k) ∧
        extremalEdges n (2*k) ≤ G.edgeFinset.card := by
  obtain ⟨G,hg,he⟩ := attaining_girth n k
  let ne : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨G,⟨?_⟩,hg,he⟩
  intro u v
  by_contra huv
  have hne : u ≠ v := by rintro rfl; exact huv Reachable.rfl
  let J := G ⊔ SimpleGraph.edge u v
  have hlt : G < J := lt_sup_edge G u v hne (fun h => huv h.reachable)
  have hbridge : J.IsBridge s(u,v) := by
    apply isBridge_iff.mpr
    intro h
    apply huv (h.mono _)
    apply edgeSet_subset_edgeSet.mp
    unfold J
    rw [edgeSet_deleteEdges,edgeSet_sup,edgeSet_edge]
    exact fun _ h => h.1.elim id (fun h' => (h.2 h'.1).elim)
  have hj : HighGirth J (2*k) := by
    intro a p hp
    have hin : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
      intro e he'
      have hm := p.edges_subset_edgeSet he'
      unfold J at hm
      rw [edgeSet_sup,edgeSet_edge] at hm
      rcases hm with h | h
      · exact h
      · have heq : e = s(u,v) := h.1
        exact (hbridge.notMem_edges_of_isCycle hp (heq ▸ he')).elim
    simpa only [Walk.length_transfer] using hg a (p.transfer G hin) (hp.transfer hin)
  apply (card_lt_card (edgeFinset_strict_mono hlt)).not_ge
  convert (edge_count_le_extremal J n _ (Fintype.card_fin n) hj).trans he using 1
  congr 2
  exact Subsingleton.elim _ _

/-- §1, the matching sparsity and lightness lower bounds on the same
unit instance, derived from the extremal form of Conjecture 2. -/
theorem unweighted_family (hg : GC k) :
    ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ X : Input n, UnitWeight X ∧ HighGirth X.G (2*k) ∧
      ∀ H, IsSpanner X.G H X.w (2*(k:ℝ)-1) →
        H = X.G ∧ (n:ℝ)^(k+1) ≤ A*(H.edgeFinset.card:ℝ)^k ∧
        (n:ℝ) ≤ A*X.ratio H ^ k := by
  obtain ⟨A,hA,m,hh⟩ := hg
  refine ⟨A,hA,max m 2,fun n hn => ?_⟩
  obtain ⟨G,hG,hg,he⟩ := connected_extremizer (by omega : 1 ≤ n) k
  obtain ⟨_,_,_,T,_,hT⟩ := greedyOutput_preliminaries G (fun _ => (1:ℝ)) 1
    le_rfl (fun _ => zero_le_one) hG
  let X : Input n := ⟨G,fun _ => 1,fun _ => zero_lt_one,T,hT⟩
  have hu : UnitWeight X := fun _ => rfl
  have hd : (n:ℝ)^(k+1) ≤ A*(X.G.edgeFinset.card:ℝ)^k :=
    (hh n (by omega)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (gamma_nonneg _ _) (Nat.cast_le.mpr he) _) hA.le)
  refine ⟨X,hu,hg,fun H hs => ?_⟩
  obtain ⟨he',hr⟩ := unit_lower_bound (by omega) X hu hg hd H hs
  exact ⟨he',by rw [he']; exact hd,hr⟩

/-- Consequence immediately following Theorem 4. No constant in an
O(n^(1/k)) estimate can be uniform in ε. Take k = 2 for GC(1). -/
theorem epsilon_necessary (hk : 2 ≤ k) (hg : GC (k-1)) (C : ℝ) (hC : 0 < C) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (ε : ℝ) (X : Input n), 0 < ε ∧ ε < 1/2 ∧
        ∀ H, IsSpanner X.G H X.w (stretch k ε) → C^k * n < X.ratio H ^ k := by
  obtain ⟨A,B,_,hB,m,h⟩ := theorem4 hk hg
  obtain ⟨z,hz⟩ := exists_nat_gt ((B*C^k)^(2*k-1)*A)
  refine ⟨max m (max 1 z),fun n hn => ?_⟩
  obtain ⟨ε,X,he,hX⟩ := h n (by omega)
  have hs := scale_small (by positivity : 0 < B*C^k) he
    (hz.trans_le (Nat.cast_le.mpr (by omega : z ≤ n)))
  refine ⟨ε,X,he.1,he.2.1,fun H hH => ?_⟩
  by_contra! hf
  exact (lt_irrefl (n:ℝ)) (calc
    _ ≤ B * ε * X.ratio H ^ k := hX H hH
    _ ≤ B * ε * (C^k * n) := mul_le_mul_of_nonneg_left hf (mul_pos hB he.1).le
    _ = (B*C^k) * ε * n := by ring
    _ < n := mul_lt_of_lt_one_left (by exact_mod_cast (by omega : 0 < n)) hs)

/-- §1.2, the tentative embedding calculation only. An MST of weight
at most Cn and M distinct heavy edges suffice for the displayed estimate.
This makes no assertion that such an embedding preserves high girth. -/
theorem embedding_weight (X : Input N) {M W A C : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hden : (n:ℝ)^(k+1) ≤ A*M^k)
    (hM : 0 ≤ M) (hwt : M*W ≤ totalWeight X.G X.w)
    (ht : 0 < totalWeight X.T X.w) (hc : totalWeight X.T X.w ≤ C*n) :
    W^k * n ≤ A * (C*X.ratio X.G)^k := by
  have hle : M*W ≤ (C*X.ratio X.G)*n := by
    calc
      _ ≤ totalWeight X.G X.w := hwt
      _ = X.ratio X.G * totalWeight X.T X.w := by
        unfold Input.ratio lightness
        rw [div_mul_cancel₀ _ ht.ne']
      _ ≤ X.ratio X.G * (C*n) := mul_le_mul_of_nonneg_left hc (X.ratio_nonneg _)
      _ = _ := by ring
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (n:ℝ)^k)).mp
  calc
    _ = W^k * (n:ℝ)^(k+1) := by rw [pow_succ]; ring
    _ ≤ W^k * (A*M^k) := mul_le_mul_of_nonneg_left hden (by positivity)
    _ = A*(M*W)^k := by rw [mul_pow]; ring
    _ ≤ A*((C*X.ratio X.G)*n)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) hA
    _ = _ := by rw [mul_pow,mul_assoc]

end BodwinFlics

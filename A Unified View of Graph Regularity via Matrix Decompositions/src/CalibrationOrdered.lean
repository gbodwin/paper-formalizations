import CalibrationPartitions
import ApprovedRational

noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Calibration
open Algorithmic Algorithmic.Arithmetic GraphRegularity.Positive Appendix
variable {V : Type} [Fintype V] (G : Graph V)

def emptyList (V : Type) : Output V := ⟨fun _ => 1,0,Fin.elim0,Fin.elim0⟩

/-- The same ordered search at tolerance 8aCεW, with an empty list on a
weightless input or for ε>1. No promise length or diagonal is supplied. -/
def ordered (Q : Mat V → Cut V) (κ : ℕ) (a C ε : ℝ) : Output V :=
  if 0 < W G ∧ ε ≤ 1 then Quad.decompose Q κ G.adj (2*tolerance G a C ε)
  else emptyList V

def SignedGuarantee (D : Output V) (κ : ℕ) (a C ε : ℝ) :=
  let η := tolerance G a C ε
  let M := sym D.F
  let f := membership D
  (Fintype.card (Bool × Fin D.len) : ℝ) ≤ 16 * (L κ:ℝ)^2 / ε^2 ∧
  (∀ p, M p = ∑ i, if inside (copyCut D i) p then half D i else 0) ∧
  (∀ i, |half D i| * vol D.e (copyCut D i).1 * vol D.e (copyCut D i).2 ≤ 4*a*C*W G) ∧
  (∀ p, M p.swap = M p) ∧
  (∀ B, |rect (G.adj - full D.e M) B| ≤ 4*κ*η) ∧
  (univ.image f).card ≤ min (Fintype.card V) (4^D.len) ∧
  ∃ hd : ∀ i, 0 < D.e i, ConstantOn f (G.coarse f hd) ∧
    ∀ B, |rect (G.adj - (G.coarse f hd).adj) B| ≤ 8*κ*η

variable {a C ε : ℝ} {s κ : ℕ} {Q : Mat V → Cut V}

theorem package {D : Output V}
    (hd : ∀ i, 0 < D.e i) (len : (D.len : ℝ) ≤ 8 * (L κ:ℝ)^2 / ε^2)
    (hm : D.Bounded (8*a*C*W G))
    (err : ∀ B, |rect (D.R G.adj) B| ≤ 4*κ*tolerance G a C ε) :
    SignedGuarantee G D κ a C ε := by
  refine ⟨?_,paired D,fun i => (half_mass hm i).trans_eq (by ring),?_,
    sym_error G D.e D.F err,occupied D,hd,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    push_cast
    exact (mul_le_mul_of_nonneg_left len (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · intro p
    simp [sym,add_comm]
  · obtain ⟨h,he⟩ := block_error G D hd err
    exact ⟨h,fun B => (he B).trans_eq (by ring)⟩

theorem abs_total : norm₁ G.adj ≤ 2 * W G := by
  have h := trivial_error G
  simpa only [norm₁,Pi.sub_apply,show (emptyGraph V).adj = 0 by
    funext p; simp [Graph.adj,full,emptyGraph],Pi.zero_apply,sub_zero] using h

theorem zero_list (he : 0 < ε) (ha : 1 ≤ a) (hc : 1 ≤ C)
    (hk : 0 < κ) (stop : ¬(0 < W G ∧ ε ≤ 1)) :
    SignedGuarantee G (emptyList V) κ a C ε := by
  apply package G (fun _ => zero_lt_one)
  · change ((0:ℕ) : ℝ) ≤ _
    rw [Nat.cast_zero]
    positivity
  · intro i
    exact Fin.elim0 i
  · intro B
    have h0 : (emptyList V).R G.adj = G.adj := by
      funext p
      simp [emptyList,Output.R,full,Output.F]
    rw [h0]
    apply (rect_bound G.adj B).trans
    apply (abs_total G).trans
    have hw := weight_nonneg G
    have hw' : W G ≤ tolerance G a C ε := by
      unfold tolerance
      by_cases hp : 0 < W G
      · have hu := le_of_not_ge (fun h => stop ⟨hp,h⟩)
        exact (le_mul_of_one_le_left hw hc).trans
          (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hc) hw)
            (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hu))
      · rw [le_antisymm (le_of_not_gt hp) hw]
        simp
    have hk' : (1:ℝ) ≤ κ := by exact_mod_cast hk
    exact mul_le_mul (by linarith only [hk'] : (2:ℝ) ≤ 4*κ) hw' hw (by positivity)

theorem usable_prefix (he : 0 < ε) (ha : 1 ≤ a) (hc : 1 ≤ C)
    (hs : 1 / ε^2 ≤ a * s) (hu : ε ≤ 1) :
    let r := min s (rounds ε)
    0 < r ∧ (r:ℝ) ≤ 2 / ε^2 ∧
      C * W G ≤ Real.sqrt r * (2*tolerance G a C ε) / 2 := by
  intro r
  have ha' := zero_le_one.trans ha
  have hr : 1 / ε^2 ≤ a * r := by
    rcases le_total s (rounds ε) with h|h
    · simpa only [r,min_eq_left h] using hs
    · rw [show r = rounds ε from min_eq_right h]
      exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ha)
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at hr
    exact (not_le_of_gt (by positivity : 0 < 1 / ε^2)) hr
  · apply (Nat.cast_le.mpr (min_le_right s (rounds ε)) : (r:ℝ) ≤ _).trans
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / ε^2)).le.trans
    have hu' : 1 ≤ 1 / ε^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    linarith only [hu',show 2 / ε^2 = 2 * (1 / ε^2) by ring]
  · have u : 1 ≤ Real.sqrt r * (4*a*ε) := scaled he ha (hr.trans (by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)))
    apply (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hc) (weight_nonneg G)) u).trans_eq
    unfold tolerance
    ring

variable [Nonempty V]

theorem ordered_signed (he : 0 < ε) (ha : 1 ≤ a) (hc : 1 ≤ C) (hs : 1 / ε^2 ≤ a * s)
    (pr : ∃ d, Pseudo G.adj d s (C * W G)) (hk : 0 < κ)
    (hq : Oracle.Guarantee Q κ) (vec : ∀ M : Mat V, Quad.VectorEstimate M) :
    SignedGuarantee G (ordered G Q κ a C ε) κ a C ε := by
  unfold ordered
  split
  next ok =>
    obtain ⟨hw,hu⟩ := ok
    obtain ⟨d,h⟩ := pr
    obtain ⟨hr,len,cal⟩ := usable_prefix G he ha hc hs hu
    have ha' := zero_lt_one.trans_le ha
    have hc' := zero_lt_one.trans_le hc
    have ht : 0 < 2*tolerance G a C ε := by unfold tolerance; positivity
    obtain ⟨hd,_,_,bound,err,_⟩ := Quad.output G.adj ht hq
    have short := short_list vec hk hq ht hr (pseudo_mono _ h (min_le_left _ _)) cal
    apply package G hd
    · apply (Nat.cast_le.mpr short).trans
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_left len
        (by positivity : (0:ℝ) ≤ 4 * (L κ:ℝ)^2)).trans_eq (by ring)
    · intro i
      apply (bound i).trans
      apply max_le
      · unfold tolerance
        calc
          _ = ε * (8*a*C*W G) := by ring
          _ ≤ _ := mul_le_of_le_one_left (by positivity) hu
      · apply (abs_total G).trans
        apply mul_le_mul_of_nonneg_right _ hw.le
        exact (show (2:ℝ) ≤ 8 by norm_num).trans
          ((le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 8) ha).trans
            (le_mul_of_one_le_right (by positivity) hc))
    · exact fun B => (err B).trans_eq (by ring)
  next h => exact zero_list G he ha hc hk h

theorem ordered_rational (he : 0 < ε) (ha : 1 ≤ a) (hc : 1 ≤ C) (hs : 1 / ε^2 ≤ a * s)
    (pr : ∃ d, Pseudo G.adj d s (C * W G)) (hk : 0 < κ)
    (hq : RationalGuarantee Q κ) (vec : ∀ M : Mat V, Quad.VectorEstimate M)
    (inputQ : RatVec G.adj) (ea : ε ∈ R) (aa : a ∈ R) (ca : C ∈ R) :
    let D := ordered G Q κ a C ε
    Valid D ∧ RatVec D.F ∧ RatVec (D.R G.adj) ∧ SignedGuarantee G D κ a C ε := by
  intro D
  have hw : W G ∈ R := R.div_mem
    (R.add_mem (R.sum_mem fun i _ => inputQ i) (R.sum_mem fun i _ => inputQ (i,i))) (by simp)
  have ht : 2*tolerance G a C ε ∈ R :=
    R.mul_mem (by simp) (R.mul_mem (R.mul_mem (R.mul_mem (by simp) aa) ea) (R.mul_mem ca hw))
  have valid : Valid D := by
    unfold D ordered
    split
    · exact (rational_output inputQ ht).1
    · exact ⟨fun _ => R.one_mem,fun i => Fin.elim0 i⟩
  refine ⟨valid,sums valid,Arithmetic.residual inputQ valid,?_⟩
  obtain ⟨Q',eq,oracle⟩ := extend hk hq
  have same : D = ordered G Q' κ a C ε := by
    unfold D ordered
    split
    · exact invariant inputQ ht eq
    · rfl
  rw [same]
  exact ordered_signed G he ha hc hs pr hk oracle vec

end GraphRegularity.Calibration

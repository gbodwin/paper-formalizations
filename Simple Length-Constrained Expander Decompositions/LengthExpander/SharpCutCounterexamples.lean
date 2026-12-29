import LengthExpander.BipartiteCounterexample
import LengthExpander.RealUnionSparsity

/-!
Counterexamples to the all-real reading of Theorems 4.1 and 5.1.
At h = 10 and s = 5/2 a three-edge detour of length 27 is too long.
Each edge of K_{a,a} starts at 9. Expansion forces each above 10.
-/
namespace LengthExpander.SharpCuts
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
noncomputable section
abbrev V (a : ℕ) := Fin a ⊕ Fin a
abbrev G (a : ℕ) := completeBipartiteGraph (Fin a) (Fin a)
def U (a : ℕ) : Sym2 (V a) → ℕ := fun _ => 1
def A (a : ℕ) : NodeWeight (V a) := fun _ => 1
def w (a : ℕ) : EdgeLength (V a) := fun _ => 9
variable {a : ℕ}

theorem mass (a : ℕ) : weightSize (A a) = 2*a := by
  simp [weightSize,A,Fintype.card_sum,two_mul]

theorem admissible (ha : 0 < a) (u : V a) : A a u ≤ (G a).degree u := by
  have hex : ∃ v, (G a).Adj u v := by
    cases u with
    | inl i => exact ⟨.inr ⟨0,ha⟩,by simp [G]⟩
    | inr i => exact ⟨.inl ⟨0,ha⟩,by simp [G]⟩
  exact ((G a).degree_pos_iff_exists_adj u).mpr hex

def singleCut (e : Sym2 (V a)) : EdgeLength (V a) :=
  fun f => if f = e then 1 else 0

theorem single_nonneg (e f : Sym2 (V a)) : 0 ≤ singleCut e f := by
  unfold singleCut
  split <;> norm_num

private theorem walk_nonneg {W : EdgeLength (V a)} (hw : ∀ e, 9 ≤ W e)
    {x y : V a} (p : (G a).Walk x y) : 0 ≤ walkLength W p := by
  induction p with
  | nil => simp
  | @cons x z y hxz p ih =>
    rw [walkLength_cons]
    exact add_nonneg (le_trans (by norm_num) (hw s(x,z))) ih

theorem far_single {u v : V a} (huv : (G a).Adj u v)
    {W : EdgeLength (V a)} (hw : ∀ e, 9 ≤ W e) :
    Far (G a) (applyCut W (singleCut s(u,v)) (10*(5/2))) (10*(5/2)) u v := by
  intro p
  let B := applyCut W (singleCut s(u,v)) (10*(5/2))
  have hb : ∀ e, 9 ≤ B e := fun e =>
    (hw e).trans (le_applyCut W _ (by norm_num) (single_nonneg s(u,v)) e)
  change (10:ℝ)*(5/2) < walkLength B p
  cases p with
  | nil => exact absurd huv (G a).irrefl
  | @cons u x v hux p =>
    cases p with
    | nil =>
      norm_num [B,applyCut,singleCut]
      linarith [hw s(u,v)]
    | @cons x y v hxy q =>
      cases q with
      | nil =>
        unfold G at huv hux hxy
        cases u <;> cases x <;> cases v <;> simp [completeBipartiteGraph_adj] at huv hux hxy
      | @cons y z v hyz r =>
        simp only [walkLength_cons]
        linarith [hb s(u,x),hb s(x,y),hb s(y,z),walk_nonneg hb r]

/-- A single ordered unit of demand suffices, irrespective of other edges' increases. -/
theorem sparse_single {u v : V a} (huv : (G a).Adj u v)
    {W : EdgeLength (V a)} (hw : ∀ e, 9 ≤ W e) (he : W s(u,v) ≤ 10) :
    SparseCut (G a) (U a) W (A a) 10 (5/2) 1 (singleCut s(u,v)) := by
  classical
  let D : Demand (V a) := fun i j => if i = u then (if j = v then 1 else 0) else 0
  have hsupp : ∀ i j, 0 < D i j → i = u ∧ j = v := by
    intro i j
    by_cases hi : i = u <;> by_cases hj : j = v <;> simp [D,hi,hj]
  have hd : CutWitness (G a) W (singleCut s(u,v)) (A a) 10 (5/2) D := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro i
      by_cases hi : i = u <;> simp [D,hi,A]
    · intro j
      by_cases hj : j = v <;> simp [D,hj,A]
    · intro i j hij
      obtain ⟨rfl,rfl⟩ := hsupp i j hij
      exact ⟨.cons huv .nil,by simpa using he⟩
    · intro i j hij
      obtain ⟨rfl,rfl⟩ := hsupp i j hij
      exact far_single huv hw
  have hsize : demandSize D = 1 := by simp [D,demandSize]
  have hv := witness_size_le_volume hd
  rw [hsize] at hv
  refine ⟨single_nonneg _,hv,?_⟩
  have hc : cutCost (G a) (U a) (singleCut s(u,v)) = 1 := by
    have hm : s(u,v) ∈ (G a).edgeFinset := by simpa using huv
    simp [cutCost,U,singleCut,hm]
  rw [hc,one_mul]
  exact_mod_cast hv

theorem expansion_cost {C : EdgeLength (V a)} (hc : ∀ e, 0 ≤ C e)
    (hexp : IsExpander (G a) (U a) (applyCut (w a) C (10*(5/2))) (A a) 10 (5/2) 1) :
    (a:ℝ)^2 / 25 ≤ cutCost (G a) (U a) C := by
  classical
  have hw : ∀ e, 9 ≤ applyCut (w a) C (10*(5/2)) e :=
    le_applyCut (w a) C (by norm_num) hc
  have hedge : ∀ e ∈ (G a).edgeFinset, (1:ℝ)/25 ≤ (U a e:ℝ)*C e := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : (G a).Adj u v := by simpa using he
      have hgt : 10 < applyCut (w a) C (10*(5/2)) s(u,v) :=
        lt_of_not_ge fun h => hexp _ (sparse_single huv hw h)
      norm_num [applyCut,w,U] at hgt ⊢
      linarith
  have hsum := sum_le_sum hedge
  rw [sum_const, nsmul_eq_mul, SourceCorrections.completeBipartite_edge_count] at hsum
  push_cast at hsum
  unfold cutCost
  linarith

/-- The largest allowed cost in the putative sharp theorem is too small
for arbitrarily large inputs, even at fixed h, s and φ. -/
theorem gap (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    ∃ a : ℕ, N < a ∧
      c*(5/2)*(weightSize (A a):ℝ)^((2:ℝ)/(5/2))*weightSize (A a) < (a:ℝ)^2/25 := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max (N:ℝ) (250*c))
  have hn : N < b := by exact_mod_cast (le_max_left _ _).trans_lt hb
  have hb' : 250*c < (b:ℝ) := (le_max_right _ _).trans_lt hb
  have hbp : (0:ℝ) < b := by linarith
  let a := b^5
  have ha : N < a := hn.trans_le (Nat.le_self_pow (by decide : 5 ≠ 0) b)
  have hap : (0:ℝ) < a := by exact_mod_cast (Nat.zero_le N).trans_lt ha
  refine ⟨a,ha,?_⟩
  rw [mass]
  push_cast
  have htwo : (2:ℝ)^((2:ℝ)/(5/2)) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (2:ℝ)/(5/2) ≤ 1)
  have hpow : (a:ℝ)^((2:ℝ)/(5/2)) = (b:ℝ)^4 := by
    dsimp [a]
    push_cast
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg b)]
    norm_num [Real.rpow_natCast]
  rw [Real.mul_rpow (by norm_num) hap.le,hpow]
  have hsmall : c*(5/2)*((2:ℝ)^((2:ℝ)/(5/2))*(b:ℝ)^4) * 2 < (a:ℝ)/25 := by
    have h1 := mul_le_mul_of_nonneg_left htwo (by positivity : (0:ℝ) ≤ c * (b:ℝ)^4)
    have h2 := mul_lt_mul_of_pos_right hb' (pow_pos hbp 4)
    rw [show (a:ℝ) = (b:ℝ)^5 by simp [a]]
    linarith
  linarith [mul_lt_mul_of_pos_right hsmall hap]

/-- Definition 2.5 requires a nonzero cut on actual edges. -/
theorem actual_cuts {Cs : List (EdgeLength (V a))} {W : EdgeLength (V a)}
    (hs : SparseSequence (G a) (U a) (A a) 10 (5/2) 1 W Cs) :
    ∀ C ∈ Cs, ∃ u v, (G a).Adj u v ∧ 0 < C s(u,v) := by
  induction Cs generalizing W with
  | nil => simp
  | cons C Cs ih =>
    intro D hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · by_contra hn
      have hz : ∀ u v, (G a).Adj u v → D s(u,v) = 0 := by
        intro u v huv
        exact le_antisymm (le_of_not_gt fun h => hn ⟨u,v,huv,h⟩) (hs.1.1 _)
      have hsame : ∀ {u v} (p : (G a).Walk u v),
          walkLength (applyCut W D (10*(5/2))) p = walkLength W p := by
        intro u v p
        induction p with
        | nil => simp
        | @cons u x v hux p ihp =>
          rw [walkLength_cons,walkLength_cons,ihp]
          simp [applyCut,hz u x hux]
      obtain ⟨E,hE,hsize⟩ := exists_volume_witness (G a) W D (A a) 10 (5/2)
      obtain ⟨u,v,hp⟩ := positive_demand_has_pair (D := E) (by rw [hsize]; exact hs.1.2.1)
      obtain ⟨p,hnear⟩ := hE.2.1 u v hp
      have hfar := hE.2.2 u v hp p
      rw [hsame] at hfar
      linarith
    · exact ih hs.2 D hmem

/-- Both failures hold on the very same admissible input for any proposed
nonnegative constant and cutoff. The union failure uses a finite sparse
sequence and both denominator volumes are strictly positive. -/
theorem sharp_cut_counterexamples (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    ∃ a : ℕ, N < a ∧ (∀ u, A a u ≤ (G a).degree u) ∧
      let K := c*(5/2)*(weightSize (A a):ℝ)^((2:ℝ)/(5/2))
      (¬ ∃ C, IsDecomposition (G a) (U a) (w a) (A a) 10 (5/2) 1 K C) ∧
      ∃ Cs, SparseSequence (G a) (U a) (A a) 10 (5/2) 1 (w a) Cs ∧
        NonnegativeCuts Cs ∧ (∀ C ∈ Cs, ∃ u v, (G a).Adj u v ∧ 0 < C s(u,v)) ∧
        0 < sequenceVolume (G a) (A a) 10 (5/2) (w a) Cs ∧
        0 < demandVolume (G a) (w a) (realUnionCut Cs (5/2)) (A a) 20 (3/4) ∧
        ¬ SparseCut (G a) (U a) (w a) (A a) 20 (3/4)
          (K * cutCost (G a) (U a) (totalCut Cs) /
            (sequenceVolume (G a) (A a) 10 (5/2) (w a) Cs : ℝ)) (realUnionCut Cs (5/2)) := by
  obtain ⟨a,ha,hgap⟩ := gap c hc N
  refine ⟨a,ha,admissible ((Nat.zero_le N).trans_lt ha),?_⟩
  let K := c*(5/2)*(weightSize (A a):ℝ)^((2:ℝ)/(5/2))
  have hk : 0 ≤ K := by unfold K; positivity
  change K * (weightSize (A a):ℝ) < (a:ℝ)^2/25 at hgap
  constructor
  · rintro ⟨C,hC,hcost,hexp⟩
    rw [mul_one] at hcost
    exact (not_le_of_gt hgap) ((expansion_cost hC hexp).trans hcost)
  obtain ⟨Cs,hCs,hexp,_⟩ := exists_finite_maximal_sequence (G a) (U a) (A a)
    10 (5/2) 1 (by norm_num) (by norm_num) (w a)
  have hnn := sparseSequence_nonnegative hCs
  have hcost := expansion_cost (sequence_total_nonneg hCs) hexp
  have hvol := sparseSequence_cost_le_volume hCs
  rw [one_mul] at hvol
  have hpos : (0:ℝ) < sequenceVolume (G a) (A a) 10 (5/2) (w a) Cs :=
    (mul_nonneg hk (Nat.cast_nonneg _)).trans_lt (hgap.trans_le (hcost.trans hvol))
  have hpos' : 0 < sequenceVolume (G a) (A a) 10 (5/2) (w a) Cs := by exact_mod_cast hpos
  refine ⟨Cs,hCs,hnn,actual_cuts hCs,hpos',?_,?_⟩
  · have h := (real_union_sparseCut (G a) (U a) (A a) (w a) 10 (5/2)
      Cs hnn (by norm_num) (by norm_num) hpos').2.1
    norm_num at h ⊢
    exact h
  · intro hunion
    have hratio : K * cutCost (G a) (U a) (totalCut Cs) /
        (sequenceVolume (G a) (A a) 10 (5/2) (w a) Cs:ℝ) ≤ K :=
      (div_le_iff₀ hpos).mpr (mul_le_mul_of_nonneg_left hvol hk)
    have hscaled : cutCost (G a) (U a) (totalCut Cs) ≤
        cutCost (G a) (U a) (realUnionCut Cs (5/2)) :=
      cutCost_le_scaled (G a) (U a) (sequence_total_nonneg hCs)
        (rescaling_ge_one (by norm_num : (2:ℝ) ≤ 5/2))
    have hcap : (demandVolume (G a) (w a) (realUnionCut Cs (5/2)) (A a) 20 (3/4):ℝ)
        ≤ (weightSize (A a):ℝ) := by exact_mod_cast volume_le_weightSize _ _ _ _ _ _
    exact (not_le_of_gt hgap) (hcost.trans (hscaled.trans (hunion.2.2.trans
      (mul_le_mul hratio hcap (Nat.cast_nonneg _) hk))))

end
end LengthExpander.SharpCuts

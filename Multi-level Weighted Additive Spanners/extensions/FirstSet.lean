import CorrectedFive
namespace MLWAS.FirstSet
open Finset Correction
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {T : ℕ → Finset V}
  {L C : ℕ} {f : ℕ → Edges V}

def Trace (G : Graph V) (T : ℕ → Finset V) (L : ℕ) (f : ℕ → Edges V) :=
  ∀ i < height T L, Repair.Result G (Repair.root V) (T i) (f i)

theorem traces (G : Graph V) (T : ℕ → Finset V) (L : ℕ) :
    ∃ f, Trace G T L f := by
  choose f h using fun i => Repair.result_exists G (Repair.root V) (T i)
  exact ⟨f, fun i _ => h i⟩

theorem prefix_bound (h : Antitone T) (tr : Trace G T L f) :
    Feasible (network G (2*G.W) T h) L (install T L f) ∧
    (∀ i < L, (T i).card ≤ 1 → install T L f i = ∅) ∧
    ((∀ i < L, (T i).card ≤ 1) → cost L (install T L f) = 0) ∧
    ∀ R, Feasible (network G (2*G.W) T h) L R →
      cost L (install T L f) ≤ 16*Repair.overhead G*(Repair.root V).B*cost L R ∧
      (cost L (install T L f):ℝ) * Real.sqrt (T 0).card ≤
        32*Repair.overhead G*Fintype.card V*cost L R := by
  let P := network G (2*G.W) T h
  have a : ∀ i < height T L, Valid P i (f i) := fun i hi => (Repair.result_spec (tr i hi)).1
  obtain ⟨ok,e⟩ := restore h (round_valid a)
  refine ⟨ok,fun i l s => zero_tail h l s,fun t => (Correction.empty (f:=f) h t).2.2.2,?_⟩
  intro R r
  have le := before T L
  have short : Feasible P (height T L) R :=
    ⟨fun i hi => r.1 i (hi.trans_le le),fun i j ij hj => r.2 i j ij (hj.trans_le le)⟩
  have cmp : cost (height T L) R ≤ cost L R :=
    sum_le_sum_of_subset_of_nonneg (range_mono le) fun _ _ _ => Nat.zero_le _
  obtain ⟨_,u,v⟩ := Repair.search_bound h tr short
  rw [e]
  exact ⟨u.trans (Nat.mul_le_mul_left _ cmp),
    v.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cmp) (by positivity))⟩

def rate (V : Type) [Fintype V] (C : ℕ) : ℝ :=
  31680*Fintype.card V*((C:ℝ)+1)^3*(Repair.bits (Fintype.card V):ℝ)^3

theorem factor (hw : 1 ≤ G.W) (w : G.W ≤ C * Repair.bits (Fintype.card V)) :
    32*(Repair.overhead G:ℝ)*Fintype.card V ≤ rate V C := by
  have a : (Repair.overhead G:ℝ) ≤ 990*G.W*(budget G:ℝ)^2 := by
    exact_mod_cast overhead_bound G hw
  calc
    _ ≤ 32*(990*(G.W:ℝ)*(budget G:ℝ)^2)*Fintype.card V := by gcongr
    _ = 4*Correction.charge G := by unfold Correction.charge; ring
    _ ≤ 4*logPrice V C := by exact mul_le_mul_of_nonneg_left (logarithmic w) (by norm_num)
    _ = _ := by unfold rate logPrice; ring

def Guarantee (G : Graph V) (h : Antitone T) (L C : ℕ) (f : ℕ → Edges V) :=
  Feasible (network G (2*G.W) T h) L (install T L f) ∧
  (∀ i < L, (T i).card ≤ 1 → install T L f i = ∅) ∧
  ((∀ i < L, (T i).card ≤ 1) → cost L (install T L f) = 0) ∧
  ∀ R, Feasible (network G (2*G.W) T h) L R →
    (cost L (install T L f):ℝ) * Real.sqrt (T 0).card ≤ rate V C * cost L R ∧
    (0 < (T 0).card → (cost L (install T L f):ℝ) ≤
      rate V C / Real.sqrt (T 0).card * cost L R) ∧
    (cost L R = 0 → cost L (install T L f) = 0)

theorem accepted (h : Antitone T) (hw : 1 ≤ G.W)
    (w : G.W ≤ C * Repair.bits (Fintype.card V)) (tr : Trace G T L f) :
    Guarantee G h L C f := by
  obtain ⟨a,b,c,d⟩ := prefix_bound h tr
  refine ⟨a,b,c,fun R r => ?_⟩
  obtain ⟨u,v⟩ := d R r
  have bd := v.trans (mul_le_mul_of_nonneg_right (factor hw w) (Nat.cast_nonneg _))
  refine ⟨bd,?_,?_⟩
  · intro p
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity : 0 < Real.sqrt (T 0).card)).mpr bd
  · intro z
    simpa [z] using u

/-- The printed denominator on the positive integer domain. -/
theorem integer_five (G : Graph V) (h : Antitone T) (L : ℕ)
    (hw : 1 ≤ G.W) (w : G.W ≤ C * Repair.bits (Fintype.card V)) :
    (∃ f, Trace G T L f) ∧ ∀ f, Trace G T L f → Guarantee G h L C f :=
  ⟨traces G T L, fun _ => accepted h hw w⟩

end
end MLWAS.FirstSet

import DirectedFlowCutGap.EncodedSolverBits

/-! A finite fair-tape sampler always chooses a family member when the
tape is long enough. Bounded rejection defaults to the first member. Its
event bound is multiplicative, including events of zero ideal probability. -/
namespace DirectedFlowCutGap.DefaultFamilySampler

open scoped BigOperators ENNReal
open BinaryArithmetic (Bits)
open FairBitWords (width)
open FiniteAmplification (probability probability_eq_sum)
open FiniteDrawTrees (Within ideal)
open BitSamplerCoupling (DefaultOutput fallback)

def tapeBudget (n : ℕ) : ℕ := width n * width n

def choose {A : Type} (family : List A) (positive : 0 < family.length) : FiniteDrawTrees.Tree (A × Bool) :=
  FiniteDrawTrees.map (fun result => (family.get result.value,result.failed))
    (LazyFairBitTrees.rejection family.length positive (width family.length))

theorem choose_within {A : Type} (family : List A) (positive : 0 < family.length) :
    Within (tapeBudget family.length) (choose family positive) :=
  FiniteDrawTrees.within_map (LazyFairBitTrees.rejection_within family.length positive _) _

theorem choose_binary {A : Type} (family : List A) (positive : 0 < family.length) :
    LazyFairBitTrees.Binary (choose family positive) :=
  LazyFairBitTrees.binary_map (LazyFairBitTrees.rejection_binary family.length positive _) _

/-- The flag records whether all trials failed and the first item was used. -/
def draw {A : Type} (family : List A) (positive : 0 < family.length) (tape : Bits) :
    Option ((A × Bool) × EncodedSolverBits.Tape) :=
  EncodedSolverBits.run (choose family positive) tape

theorem draw_enough {A : Type} (family : List A) (positive : 0 < family.length) (tape : Bits)
    (enough : tapeBudget family.length ≤ tape.length) :
    ∃ item defaulted used, draw family positive tape = some ((item,defaulted),(tape.drop used,used)) ∧
      used ≤ tapeBudget family.length := by
  obtain ⟨⟨item,defaulted⟩,used,result,bound⟩ :=
    EncodedSolverBits.complete (choose_within family positive) (choose_binary family positive) tape enough
  exact ⟨item,defaulted,used,result,bound⟩

theorem draw_member {A : Type} (family : List A) (positive : 0 < family.length)
    {tape : Bits} {item : A} {defaulted : Bool} {next : EncodedSolverBits.Tape}
    (found : draw family positive tape = some ((item,defaulted),next)) : item ∈ family := by
  have supported := EncodedSolverBits.run_support (choose_binary family positive) found
  unfold choose ideal at supported
  rw [FiniteDrawTrees.law_map] at supported
  obtain ⟨result,_,same⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  have selected : family.get result.value = item := congrArg Prod.fst same
  rw [← selected]
  exact List.get_mem family result.value

theorem choose_value_law {A : Type} (family : List A) (positive : 0 < family.length) :
    (ideal (choose family positive)).map Prod.fst =
      (@fallback family.length (width family.length) ⟨positive.ne'⟩).map family.get := by
  let raw := LazyFairBitTrees.rejection family.length positive (width family.length)
  unfold choose ideal
  rw [FiniteDrawTrees.law_map,PMF.map_comp]
  change (ideal raw).map (fun result => family.get result.value) = _
  calc
    _ = ((ideal raw).map DefaultOutput.value).map family.get := (PMF.map_comp ..).symm
    _ = _ := by
      dsimp only [raw]
      rw [LazyFairBitTrees.rejection_value_law]

theorem fairTape_value_law {A : Type} (family : List A) (positive : 0 < family.length) :
    (EncodedSolverBits.fairTape (tapeBudget family.length)).map
      (fun tape => (draw family positive tape).map (fun reached => reached.1.1)) =
      (@fallback family.length (width family.length) ⟨positive.ne'⟩).map (fun index => some (family.get index)) := by
  have raw := EncodedSolverBits.run_fairTape (choose_within family positive) (choose_binary family positive)
  have values := congrArg (fun p : PMF (Option (A × Bool)) => p.map (Option.map Prod.fst)) raw
  calc
    _ = ((ideal (choose family positive)).map some).map (Option.map Prod.fst) := by
      simpa only [PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,draw] using values
    _ = ((ideal (choose family positive)).map Prod.fst).map some := by
      simp only [PMF.map_comp,Function.comp_def,Option.map_some]
    _ = _ := by simp only [choose_value_law,PMF.map_comp,Function.comp_def]

theorem fallback_multiplicative {n : ℕ} (positive : 0 < n) (P : Fin n → Prop) :
    probability (@fallback n (width n) ⟨positive.ne'⟩) P ≤
      2*probability (FiniteDrawTrees.uniformDraw n positive) P := by
  classical
  let : NeZero n := ⟨positive.ne'⟩
  change probability (fallback n (width n)) P ≤ 2*probability (PMF.uniformOfFintype (Fin n)) P
  by_cases existsIndex : ∃ index, P index
  · obtain ⟨index,hit⟩ := existsIndex
    have uniformMass : (1 : ℝ)/(n : ℝ) ≤ probability (PMF.uniformOfFintype (Fin n)) P := by
      rw [probability_eq_sum]
      have one := Finset.single_le_sum (s:=Finset.univ)
        (f:=fun i : Fin n => if P i then ((PMF.uniformOfFintype (Fin n)) i).toReal else 0)
        (fun i _ => by split <;> positivity) (Finset.mem_univ index)
      simpa only [hit,ite_true,PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,
        ENNReal.toReal_natCast,one_div] using one
    have small : ((1 : ℝ)/2)^width n ≤ (1 : ℝ)/(n : ℝ) := by
      rw [div_pow,one_pow]
      exact one_div_le_one_div_of_le (by exact_mod_cast positive)
        (by exact_mod_cast (FairBitWords.lt_bucket n).le)
    have coupled := BitSamplerCoupling.fallback_event_le n (width n) P
    linarith
  · have noIndex : ∀ index, ¬ P index := fun i active => existsIndex ⟨i,active⟩
    simp only [probability_eq_sum,noIndex,ite_false,Finset.sum_const_zero,mul_zero,le_refl]

private theorem probability_map {A B : Type} (p : PMF A) (f : A → B) (P : B → Prop) :
    probability (p.map f) P = probability p (fun a => P (f a)) := by
  unfold probability
  rw [PMF.toOuterMeasure_map_apply]
  rfl

theorem fairTape_event {A : Type} (family : List A) (positive : 0 < family.length) (P : A → Prop) :
    probability ((EncodedSolverBits.fairTape (tapeBudget family.length)).map
      (fun tape => (draw family positive tape).map (fun reached => reached.1.1))) (fun o => o.elim False P) ≤
      2*probability (FiniteDrawTrees.uniformDraw family.length positive) (fun index => P (family.get index)) := by
  rw [fairTape_value_law,probability_map]
  exact fallback_multiplicative positive _

end DirectedFlowCutGap.DefaultFamilySampler

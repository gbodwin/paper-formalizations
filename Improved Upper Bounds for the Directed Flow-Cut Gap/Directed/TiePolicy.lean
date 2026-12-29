import Directed.LiftRelease
namespace Directed.Ties
open Finset Adaptive Fair Maker
abbrev Log (V : Type) := List (Pair V × Finset V)
abbrev Policy (V : Type) :=
  List (Finset V) → Log V → Finset (Pair V) → Finset V → Family V → ℚ → Pair V → Potential.Plan V
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (s : Policy V) (past : List (Finset V)) (log : Log V)
    {P : Finset (Pair V)} {U : Finset V} {B L : ℚ} {w : Family V} {ρ : ℝ}
    {cmp : ℚ → ℚ → Bool}

def Legal : Prop :=
  ∀ past log P U w (B : ℚ), OK G P U (real w) B → (0:ℝ) ≤ (B:ℚ) → ∀ j : ↥P,
    ∃ y, Potential.Valid G U j.val.1 j.val.2 B ((s past log P U w B j.val).1,y)

def propose (P : Finset (Pair V)) (U : Finset V) (w : Family V) (B : ℚ) : Family V :=
  fun j => Potential.restore U (Potential.price (s past log P U w B j).1)

theorem legal_iff :
    Legal G s ↔ ∀ past log P U w (B : ℚ), OK G P U (real w) B → (0:ℝ) ≤ B → ∀ j : ↥P,
      let z := (s past log P U w B j.val).1
      Potential.Feasible G U j.val.1 j.val.2 B z ∧
      ∀ t, Potential.Feasible G U j.val.1 j.val.2 B t →
        Poly.dot Potential.cost t ≤ Poly.dot Potential.cost z := by
  unfold Legal Potential.Valid Potential.Feasible
  constructor
  · intro h past log P U w B v hb j
    exact (Potential.exact_iff (Potential.zero_dual G U j.val.2)).mp (h past log P U w B v hb j)
  intro h past log P U w B v hb j
  exact (Potential.exact_iff (Potential.zero_dual G U j.val.2)).mpr (h past log P U w B v hb j)

def via (S : Potential.Solver) : Policy V := fun _ _ _ U _ B j =>
  (Potential.request G U j.1 j.2 B S).getD (fun _ => 0,fun _ => 0)

theorem via_legal {S : Potential.Solver} (h : Potential.Reliable S) :
    Legal G (via G S) := by
  intro past log P U w B v hb j
  have f : Potential.Paths G U j.val.1 j.val.2 B (seed U (w j)) :=
    Poly.feasible_seed (v.nn j) (v.cap j) (v.far j) hb
  have e := Potential.result G U j.val.1 j.val.2 B h
  unfold via
  cases q : Potential.request G U j.val.1 j.val.2 B S with
  | some p => rw [q] at e; exact ⟨p.2,e⟩
  | none => rw [q] at e; exact (e ⟨_,f⟩).elim

theorem minimal (h : Legal G s) (v : OK G P U (real w) B) (hb : (0:ℝ) ≤ B) :
    Adaptive.Min G P U B (real (propose s past log P U w B)) := by
  choose y valid using h past log P U w B v hb
  have e (j : ↥P) := (valid j).paper (Rat.cast_nonneg.mp hb)
  refine ⟨⟨fun j => (e j).1.lo,fun j => (e j).1.cap,fun j => (e j).1.far⟩,
    fun j hj => (e ⟨j,hj⟩).1.out,?_⟩
  intro t ht
  rw [W_eq,W_eq]
  apply sum_le_sum
  intro j _
  let x := Potential.restore U (t j.val)
  have f : Potential.Original G U j.val.1 j.val.2 (B:ℝ) x := by
    refine ⟨Potential.restored (ht.nn j),fun i hi => ?_,fun i hi => ite_eq_right hi,?_⟩
    · simpa [x,Potential.restore,hi] using ht.cap j i hi
    intro S hs
    by_cases sub : S ⊆ U
    · exact (ht.far j S hs).trans_eq (sum_congr rfl fun i hi => (ite_eq_left (sub hi)).symm)
    obtain ⟨i,hi,no⟩ := not_subset.mp sub
    have eq : x i = 1 := ite_eq_right no
    exact eq.symm.le.trans (single_le_sum (fun k _ => Potential.restored (ht.nn j) k) hi)
  exact ((e j).2 x f).trans_eq (sum_congr rfl fun i hi => ite_eq_left hi)
end Directed.Ties

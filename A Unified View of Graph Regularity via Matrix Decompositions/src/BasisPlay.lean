import RuleScan
noncomputable section
namespace GraphRegularity.Machine
open Algorithmic Algorithmic.Quad

variable {n : ℕ} {l : Axes n}
structure Complete (l : Axes n) : Prop where
  len : l.length ≤ 2*n
  mem : ∀ i, i ∈ l

theorem explicitComplete (n : ℕ) : Complete (order n) :=
  ⟨ord_len.le,ord_mem⟩

def basisRule (hl : Complete l) : Rule (Fin n) where
  pick M u := (form M u).test (2*n) ((l.map unitVec).map pack)
  sound M u := by
    let a := form M u
    let b := (l.map unitVec).map pack
    have h := a.correct (2*n) b (by simp only [b,List.length_map]; exact hl.len)
    cases he : a.test (2*n) b <;> rw [he] at h
    · intro x
      apply h x
      rw [← (Pi.basisFun ℝ (Bool × Fin n)).sum_repr x]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact List.mem_map.mpr ⟨unitVec i,List.mem_map.mpr ⟨i,hl.mem _,rfl⟩,unit_cast _⟩
    · exact h

theorem test_basis (hl : Complete l)
    (M : MatrixQ n) (P : ℚ) (j : ℕ) (p : DistQ n) :
    (testQ l M P j p).1.map pack = (basisRule hl).check (pack M) P j (pack p) := by
  rw [testQ,view_eq,eliminate_eq,scaled_eq]
  rfl

variable (l : Axes n) (M : MatrixQ n) (P : ℚ) (j : ℕ)
theorem train_basis (hl : Complete l) (k : ℕ) (x : DistQ n) :
    (train l M P j k x).1.map pack =
    (Cost.visit (Cost.advance ((basisRule hl).pay (pack M) P j))
      (fun s => if (basisRule hl).check (pack M) P j (Learn.play s) = none then some (blend j (Learn.play s)) else none)
      k (pack x)).1 := by
  classical
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have e := test_basis hl M P j (playQ x)
    rw [play_eq] at e
    rw [train,Cost.visit,← e]
    simp only [playView,stepView,payView]
    cases h : (testQ l M P j (playQ x)).1 with
    | none => simp only [Option.map_none,↓reduceIte,Option.map_some,blend_eq,play_eq]
    | some v =>
      have a : pack (payout j v) = (basisRule hl).pay (pack M) P j (Learn.play (pack x)) := by
        funext i
        rw [Rule.pay,← e,h]
        exact payout_eq j v i
      simp only [Option.map_some,reduceCtorEq,↓reduceIte]
      rw [ih,step_eq _ _ _ (play_eq _),a]
      rfl
theorem choose_basis (hl : Complete l) :
    pack (chooseQ l M P j).1 = (basisRule hl).choose (pack M) P j := by
  rw [← Rule.innerEq,chooseQ]
  simp only [Rat.cast_eq_zero]
  split
  · exact uniform_eq _
  · have e := train_basis l M P j hl (Cost.innerBudget n j) 0
    have z : pack (0 : DistQ n) = 0 := by funext i; simp [pack]
    rw [z] at e
    unfold Rule.innerScan Quad.rounds Quad.bound
    rw [Fintype.card_fin]
    dsimp only
    rw [show n * (4*n*j+1)^2+1 = Cost.innerBudget n j from rfl,← e]
    cases (train l M P j (Cost.innerBudget n j) 0).1
    · exact uniform_eq _
    · rfl

end GraphRegularity.Machine

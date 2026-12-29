import Transfer
namespace ShortcutRAM.Components
open GreedyShortcuts ChainCoverFlow ChainCoverFlow.SparseInput DirectedPaths CanonicalSegments ChainUnion ChainCover
open LinearDistancePreservers.ConsistentTiebreaking
variable {n ell a b : ℕ} {es ds : List (ℕ × ℕ)} {s t : Fin n} {xs : List ℕ}

open WordRAM WordCodec PriceInput

def tape (m : Mem) := (List.range (3+2*rd m 13 2)).map (rd m 13)

def Contract (n ell : ℕ) (es : List (ℕ × ℕ)) (m : Mem) :=
  ∃ ds, InRange n ds ∧ ds.length ≤ 3*es.length ∧
    tape m = nativeCoverInput n ell ds ∧ Nonempty (Lines (Rel es) (Rel ds))

def costCeiling (W : ℕ → ℕ) (r : ℕ) :=
  250200*(r+1) + (Finset.range (3*r+1)).sup W

theorem ceiling_almostLinear {W : ℕ → ℕ} (h : AlmostLinearWork W) :
    AlmostLinearWork (costCeiling W) := by
  intro ε he
  obtain ⟨B,hb,hw⟩ := h ε he
  refine ⟨250200+B*3^((1:ℝ)+ε),by positivity,fun r => ?_⟩
  have e : 1+ε ≥ 0 := by positivity
  have small : (r : ℝ)+1 ≤ ((r:ℝ)+1)^(1+ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) r] :
      1 ≤ (r:ℝ)+1) (by linarith : (1:ℝ) ≤ 1+ε)
  obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup (s:=Finset.range (3*r+1))
    ⟨0,Finset.mem_range.mpr (by omega)⟩ W
  have le : i ≤ 3*r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have up : (i : ℝ)+1 ≤ 3*((r:ℝ)+1) := by
    have : (i:ℝ) ≤ 3*(r:ℝ) := by exact_mod_cast le
    linarith
  have bound := (hw i).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) up e) hb)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at bound
  rw [costCeiling,eq]
  push_cast
  nlinarith

/-- Execute the deterministic adapter, copy the counted tape into the
native input, and run the native program with the all-zero random tape. -/
def Via (solver : WordRAMCostedSolver) (n ell : ℕ) (es : List (ℕ × ℕ))
    (out : DecodedCover) (cost : ℕ) :=
  let r := transform n ell es.toArray
  let input := tape r.1
  let w := wordSize (10*(solver.wordConstant+1)) input
  ∃ steps, RunsTo w (completeNativeCoverProgram solver) input (fun _ => false)
    (decodedCoverWords out) steps ∧ cost = r.2 + 16*(1+input.length) + steps

theorem compose (flow : MinCostFlow.MinCostFlowStatement) :
    ∃ (solver : WordRAMCostedSolver) (W : ℕ → ℕ), AlmostLinearWork W ∧
    ∀ n ell es, InRange n es → 0 < ell → ell ≤ n →
      Contract n ell es (transform n ell es.toArray).1 →
      ∃ out work, Via solver n ell es out work ∧ out.Realizes es n ell ∧ work ≤ W es.length := by
  obtain ⟨solver,W,hw,h⟩ := givenNativeCover_almostLinear flow
  refine ⟨solver,costCeiling W,ceiling_almostLinear hw,?_⟩
  rintro n ell es hr pos le ⟨ds,hd,lim,eq,⟨p⟩⟩
  obtain ⟨out,work,run,real,cost⟩ := h n ell ds hd (native_acyclic p) pos le
  refine ⟨out,_,⟨work,?_,rfl⟩,transfer p hr hd real,?_⟩
  · rw [eq];exact run
  have b := sparse_work n ell es.toArray
  rw [List.size_toArray] at b
  have hi : W ds.length ≤ (Finset.range (3*es.length+1)).sup W :=
    Finset.le_sup (f:=W) (Finset.mem_range.mpr (by omega))
  rw [eq,costCeiling]
  simp only [nativeCoverInput,List.length_append,List.length_cons,List.length_nil,endpointWords_length]
  omega

end ShortcutRAM.Components

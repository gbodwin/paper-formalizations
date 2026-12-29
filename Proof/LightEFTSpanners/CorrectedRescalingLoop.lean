import LightEFTSpanners.CorrectedRankOneChange

/-! A bounded number of rescalings. Store all entries between
iterations. The determinant argument concerns rational proof witnesses
only. The executable procedure returns a Boolean. -/
namespace LightEFTSpanners.StrictLP
open Matrix Pack
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J] [Nonempty J]

def cacheRows (is : List I) (js : List J) (a : J → I → ℤ) : J → I → ℤ :=
  let table := freeze js fun j => freeze is (a j)
  fun j => read (read table j)

omit [Fintype I] [Fintype J] [Nonempty J] in
theorem cacheRows_eq (is : List I) (js : List J) (a : J → I → ℤ) : cacheRows is js a = a := by
  simp only [cacheRows,read_freeze]

def loop (is : List I) (js : List J) : ℕ → (J → I → ℤ) → Bool :=
  Nat.rec (fun _ => false) (fun _ recCall a =>
    match solveStep a (gridSize I) with
    | none => true
    | some b => recCall (cacheRows is js fun j => alter (gridSize I) b (a j)))

variable {a : J → I → ℤ} {is : List I} {js : List J} {N : ℕ}

theorem loop_succ (is : List I) (js : List J) (N : ℕ) (a : J → I → ℤ) :
    loop is js (N+1) a =
    match solveStep a (gridSize I) with
    | none => true
    | some b => loop is js N (fun j => alter (gridSize I) b (a j)) := by
  simp only [loop,cacheRows_eq]

theorem loop_sound (h : loop is js N a = true) : ∃ z, Strict a z := by
  induction N generalizing a with
  | zero => contradiction
  | succ n ih =>
    rw [loop_succ] at h
    split at h
    · exact step_yes ‹_›
    · obtain ⟨z,hz⟩ := ih h
      exact alter_back hz

omit [DecidableEq I] in
theorem growth_pos : 0 < growth I := by unfold growth; positivity

theorem loop_failure [Nonempty I] (h : loop is js N a = false) (ha : ∃ z, Strict a z) :
    ∃ P : Matrix I I ℚ, 2^N ≤ P.det ∧
      ∀ z, Strict a z → sq (P *ᵥ z) ≤ growth I ^ N * sq z := by
  induction N generalizing a with
  | zero => exact ⟨1,by simp,fun z _ => by simp⟩
  | succ n ih =>
    rw [loop_succ] at h
    split at h
    · contradiction
    · rename_i b hb
      obtain ⟨y,hy⟩ := ha
      obtain ⟨P,hp,hs⟩ := ih h ⟨_,alter_front gridSize_pos b hy⟩
      let T := boost (gridSize I) (liftQ b)
      have ht : 2 ≤ T.det := boost_det gridSize_pos (step_no gridSize_pos hb hy).1
      refine ⟨P*T,?_,?_⟩
      · rw [det_mul,pow_succ]
        exact mul_le_mul hp ht (by norm_num) (le_trans (by positivity) hp)
      · intro z hz
        rw [← mulVec_mulVec,pow_succ,mul_assoc]
        exact (hs _ (alter_front gridSize_pos b hz)).trans
          (mul_le_mul_of_nonneg_left (boost_small (step_bound hb)
            (step_no gridSize_pos hb hz).2) (pow_nonneg growth_pos.le _))

end LightEFTSpanners.StrictLP

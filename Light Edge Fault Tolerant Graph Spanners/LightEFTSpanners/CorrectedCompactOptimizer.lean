import LightEFTSpanners.CorrectedCoordinateMinimization

/-! A coordinate selection algorithm on the compact program. The only
remaining seed optimization primitive is linear minimization with
additional equality rows. It need not return basic solutions. -/
namespace LightEFTSpanners.CoordinateMin
open SeedRounding Raw Flow HalfSupport Finset
variable {n : ℕ} {xs : List (Row n)} {q : ℕ}

def order (n : ℕ) : List (Key n) :=
  ((List.finRange n) ×ˢ (List.finRange n)).map (fun p => s(p.1,p.2))

theorem order_length (n : ℕ) : (order n).length = n*n := by simp [order,List.length_product]

theorem order_all (e : Key n) : e ∈ order n := by
  obtain ⟨u,v⟩ := e
  exact List.mem_map.mpr ⟨(u,v),by simp,rfl⟩

def objective (xs : List (Row n)) (F : Finset (Key n)) : Objective (Key n) :=
  remaining (keys xs) F (weight xs)

theorem objective_affine (xs : List (Row n)) (F : Finset (Key n)) :
    Affine (objective xs F) := by
  intro x y z h
  unfold objective remaining
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ F
  · simp [hi]
  · simp only [hi,ite_false,← mul_add,h]
    ring

def program (xs : List (Row n)) (q : ℕ) (F : Finset (Key n)) (x : Point (Key n)) :=
  ∃ y, Compact (ExecutableVoting.graph (keys xs)) (q+1) F x y

theorem program_iff (xs : List (Row n)) (q : ℕ) (F : Finset (Key n)) (x : Point (Key n)) :
    program xs q F x ↔ Feasible (cuts (Raw.graph xs)) (q+1) F x :=
  (compact_iff (ExecutableVoting.graph (keys xs)) (q+1) F x).symm

structure Optimizer (n : ℕ) where
  base : Solver n
  refineAt : Finset (Key n) → Next (Key n)

def Optimizes (xs : List (Row n)) (q : ℕ) (o : Optimizer n) :=
  ∀ F ⊆ keys xs, MinAt (program xs q F) (objective xs F) (o.base F) ∧
    Correct (program xs q F) (objective xs F) (o.refineAt F)

def selected (xs : List (Row n)) (o : Optimizer n) (F : Finset (Key n)) :=
  run (objective xs F) (o.base F) (o.refineAt F) (order n)

def solve (xs : List (Row n)) (o : Optimizer n) : Solver n :=
  fun F => (selected xs o F).point

def produce (xs : List (Row n)) (o : Optimizer n) := solveSeed xs (solve xs o)

variable {o : Optimizer n}

theorem selected_spec (ho : Optimizes xs q o) (F : Finset (Key n)) (hf : F ⊆ keys xs) :
    MinAt (program xs q F) (objective xs F) (solve xs o F) ∧
      Extreme (program xs q F) (solve xs o F) ∧ (selected xs o F).calls = 1+n*n := by
  obtain ⟨hb,hs⟩ := ho F hf
  have h := run_spec (objective_affine xs F) hb hs (order n) order_all
  dsimp only at h
  rw [order_length] at h
  exact h

theorem selected_oracle (hv : Valid xs) (ho : Optimizes xs q o) :
    oracleOK xs q (solve xs o) := by
  have ha (F) (hf : F ⊆ keys xs) :=
    (program_iff xs q F _).mp (selected_spec ho F hf).1.1
  refine ⟨ha,?_,?_⟩
  · intro F hf y hy
    exact (selected_spec ho F hf).1.2 y ((program_iff xs q F y).mpr hy)
  · intro F hf hn
    have he : Extreme (Feasible (cuts (Raw.graph xs)) (q+1) F) (solve xs o F) := by
      intro y z hy hz
      exact (selected_spec ho F hf).2.1 y z ((program_iff xs q F y).mpr hy)
        ((program_iff xs q F z).mpr hz)
    have hm := ha F hf
    rw [keys_eq hv] at hf ⊢
    exact projected_progress hf hm he hn

theorem produce_spec (hv : Valid xs) (ho : Optimizes xs q o) :
    seedOK xs q (produce xs o) ∧ (produce xs o).2 * (1+n*n) ≤ xs.length * (1+n*n) := by
  have h := lp_seedOK hv (selected_oracle hv ho)
  refine ⟨h,Nat.mul_le_mul_right _ (h.2.2.1.trans ?_)⟩
  simpa [keys] using List.toFinset_card_le (xs.map Row.key)

end LightEFTSpanners.CoordinateMin

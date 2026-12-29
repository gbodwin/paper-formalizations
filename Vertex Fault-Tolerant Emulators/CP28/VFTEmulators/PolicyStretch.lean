import VFTEmulators.Policy

namespace VFTEmulators.Policy.Input
open Finset
open scoped Classical ENNReal
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d f : ℕ}

variable (X : Input V) (f : ℕ) (c : Coins V d) {e : Sym2 V}

theorem pastCover (he : e ∈ X.G) (hne : (orientation e).1 ≠ (orientation e).2)
    (es : List (Sym2 V)) (hm : e ∈ es) (a : State V) :
    covered X.G (es.foldl (X.next f c) a).2 (undirected X.W) (X.protect f) 5
      (orientation e).1 (orientation e).2 := by
  induction es generalizing a with
  | nil => simp at hm
  | cons b es ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · apply covered.mono _ (X.run_inc f es _)
      rename_i e
      unfold next step
      dsimp only
      split
      · intro F _ hx hy
        have hg : Adj X.G (orientation e).1 (orientation e).2 :=
          ⟨hne,by rw [orient_eq];exact he⟩
        apply le_trans _ (le_mul_of_one_le_left zero_le (by norm_num : (1:ℝ≥0∞) ≤ ↑(5:ℕ)))
        exact (edge _ hx hy ⟨hne,by rw [orient_eq];exact mem_union_left _ (mem_insert_self ..)⟩).trans
          (edge _ hx hy hg)
      exact X.skip f a e he (by assumption)
    exact ih h _

theorem stretch : Emulator X.G (X.result f c) (undirected X.W) (X.protect f) 5 := by
  apply of_edges (by decide)
  intro F hF x y hx hy h
  have eq := Sym2.eq_iff.mp (orient_eq s(x,y))
  have ne : (orientation s(x,y)).1 ≠ (orientation s(x,y)).2 := by
    rcases eq with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
    · exact h.1
    · exact Ne.symm h.1
  have m := X.pastCover f c h.2 ne X.order (((ordered X.G X.W).2.2 _).mpr h.2) ([],∅)
  rcases eq with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] at m
  · exact m F hF hx hy
  exact m.rev (fun i j => congrArg X.W Sym2.eq_swap) F hF hx hy

end
end VFTEmulators.Policy.Input

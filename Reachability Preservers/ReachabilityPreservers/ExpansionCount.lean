import ReachabilityPreservers.Storage
namespace ReachabilityPreservers.MDGC
variable {V : Type*}

theorem nonempty_cuts (t : Tree V) : 1 ≤ (cuts t).length := by
  induction t with
  | nil | leaf => exact le_rfl
  | fork => exact Nat.succ_le_succ (Nat.zero_le _)
  | gate E q u i => simpa [cuts] using i

variable [LinearOrder V]

theorem prod_size {A B : Type*} (s : List A) (t : List B) :
    (s.product t).length = s.length*t.length := List.length_product s t

theorem choices_size (t : Tree V) (s : List (V × V)) :
    (choices t s).length = (2*(cuts t).length)^s.length := by
  induction s with
  | nil => simp [choices]
  | cons p s i => rw [choices,List.length_map,prod_size,prod_size,
      i,show [false,true].length = 2 from rfl,List.length_cons,pow_succ']

variable [Fintype V]
theorem expansions (t : Tree V) (Q : Graph V) :
    2^Q.card ≤ (treeLP t Q).labs.length := by
  have e : (Network.edges Q).toFinset = Q := by ext; simp
  have m : Q.card ≤ (Network.edges Q).length := by simpa only [e] using List.toFinset_card_le (Network.edges Q)
  rw [treeLP]
  dsimp only
  rw [choices_size]
  exact (Nat.pow_le_pow_right (by decide) m).trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (nonempty_cuts t)) _)
end ReachabilityPreservers.MDGC

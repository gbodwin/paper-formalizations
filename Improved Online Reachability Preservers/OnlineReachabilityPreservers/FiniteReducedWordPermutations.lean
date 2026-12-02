import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.GroupTheory.Perm.Basic

/-! A finite action in which short words with unequal consecutive letters remain distinct from the empty word. -/

namespace OnlineReachabilityPreservers

/-- Words in involutory generators, restricted to the indicated length. -/
abbrev ReducedWordBall (size limit : ℕ) :=
  {word : List (Fin size) // word.length≤limit ∧ word.IsChain (· ≠ ·)}

instance reducedWordBall_finite (size limit : ℕ) : Finite (ReducedWordBall size limit) := by
  let encode (w : ReducedWordBall size limit) : Σ n : Fin (limit+1), Fin n.val → Fin size :=
    ⟨⟨w.val.length,Nat.lt_succ_of_le w.property.1⟩,w.val.get⟩
  let decode (p : Σ n : Fin (limit+1), Fin n.val → Fin size) : List (Fin size) := List.ofFn p.2
  have identify (w : ReducedWordBall size limit) : decode (encode w)=w.val := List.ofFn_get w.val
  exact Finite.of_injective encode fun a b same => Subtype.ext ((identify a).symm.trans
    ((congrArg decode same).trans (identify b)))

/-- The empty word gives a point that detects every nonempty short reduced word. -/
def reducedWordEmpty (size limit : ℕ) : ReducedWordBall size limit :=
  ⟨[],by simp⟩

private theorem wordChain_cons_head_ne {size : ℕ} {letter : Fin size} {word : List (Fin size)}
    (chain : (letter::word).IsChain (· ≠ ·)) : word.head?≠some letter := by
  intro same
  have step := (List.isChain_cons.mp chain).1 letter
  have on : letter∈word.head? := by rw [same]; simp
  exact step on rfl

private theorem wordChain_cons_of_head_ne {size : ℕ} {letter : Fin size} {word : List (Fin size)}
    (chain : word.IsChain (· ≠ ·)) (different : word.head?≠some letter) :
    (letter::word).IsChain (· ≠ ·) := by
  refine List.isChain_cons.mpr ⟨?_,chain⟩
  intro i present equal
  subst i
  exact different (Option.mem_def.mp present)

private def reducedWordToggle {size limit : ℕ} (letter : Fin size) (w : ReducedWordBall size limit) :
    ReducedWordBall size limit :=
  if same : w.val.head?=some letter then
    ⟨w.val.tail,⟨(by rw [List.length_tail]; exact (Nat.sub_le _ _).trans w.property.1),w.property.2.tail⟩⟩
  else if fits : w.val.length<limit then
    ⟨letter::w.val,Nat.succ_le_of_lt fits,wordChain_cons_of_head_ne w.property.2 same⟩
  else w

private theorem reducedWordToggle_value {size limit : ℕ} (letter : Fin size) (w : ReducedWordBall size limit) :
    (reducedWordToggle letter w).val=
      if w.val.head?=some letter then w.val.tail else if w.val.length<limit then letter::w.val else w.val := by
  unfold reducedWordToggle
  split <;> rename_i h
  · rfl
  · split <;> rfl

private theorem reducedWordToggle_involutive {size limit : ℕ} (letter : Fin size) :
    Function.Involutive (reducedWordToggle (limit := limit) letter) := by
  rintro ⟨word,wide,valid⟩
  apply Subtype.ext
  simp only [reducedWordToggle_value]
  cases word with
  | nil =>
    by_cases room : 0<limit
    <;> simp [room]
  | cons first rest =>
    by_cases same : first=letter
    · subst first
      have next := wordChain_cons_head_ne valid
      have room : rest.length<limit := Nat.lt_of_succ_le wide
      simp [next,room]
    · by_cases room : rest.length+1<limit
      <;> simp [same,room]

/-- Prepend a letter, cancel it at the head, or fix an unmatched boundary word. -/
def reducedWordPermutation {size limit : ℕ} (letter : Fin size) : Equiv.Perm (ReducedWordBall size limit) where
  toFun := reducedWordToggle letter
  invFun := reducedWordToggle letter
  left_inv := reducedWordToggle_involutive letter
  right_inv := reducedWordToggle_involutive letter

theorem reducedWordPermutation_square {size limit : ℕ} (letter : Fin size) :
    reducedWordPermutation (limit := limit) letter*reducedWordPermutation letter=1 := by
  apply Equiv.ext
  intro w
  exact reducedWordToggle_involutive letter w

private theorem reducedWordPermutation_prod_empty {size limit : ℕ} (word : List (Fin size))
    (fits : word.length≤limit) (reduced : word.IsChain (· ≠ ·)) :
    (((word.map (reducedWordPermutation (limit := limit))).prod) (reducedWordEmpty size limit)).val=word := by
  induction word with
  | nil => rfl
  | cons letter rest ih =>
    have room : rest.length<limit := Nat.lt_of_succ_le fits
    have distinct := wordChain_cons_head_ne reduced
    have effect := ih room.le reduced.tail
    change (reducedWordToggle letter (((rest.map (reducedWordPermutation (limit := limit))).prod)
      (reducedWordEmpty size limit))).val=letter::rest
    rw [reducedWordToggle_value,effect,ite_eq_right distinct,ite_eq_left room]

/-- No nonempty word of at most the given length with unequal adjacent letters acts as the identity. -/
theorem reducedWordPermutation_prod_ne_one {size limit : ℕ} (word : List (Fin size)) (nonempty : word≠[])
    (fits : word.length≤limit) (reduced : word.IsChain (· ≠ ·)) :
    (word.map (reducedWordPermutation (limit := limit))).prod≠1 := by
  intro identity
  have effect := reducedWordPermutation_prod_empty word fits reduced
  rw [identity] at effect
  exact nonempty effect.symm

/-- The permutations are distinct as soon as the ball contains the length-one words. -/
theorem reducedWordPermutation_injective {size limit : ℕ} (positive : 0<limit) :
    Function.Injective (reducedWordPermutation (size := size) (limit := limit)) := by
  intro i j same
  have left := reducedWordPermutation_prod_empty [i] (Nat.succ_le_of_lt positive) (by simp)
  have right := reducedWordPermutation_prod_empty [j] (Nat.succ_le_of_lt positive) (by simp)
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at left right
  rw [same,right] at left
  exact (List.cons.inj left).1.symm

end OnlineReachabilityPreservers

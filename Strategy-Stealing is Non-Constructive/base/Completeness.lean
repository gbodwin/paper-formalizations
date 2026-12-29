import Nested
import Poison
namespace Steal.Code
open Tapes Compute DFS
variable {I J : Type}

theorem expLen (u : I → List Nat) (v : J → List Nat) (e : Expr I J) :
    e.size ≤ (encodeExpr u v e).length := by
  induction e <;> simp only [Expr.size,encodeExpr,List.length_append,List.length_cons,
    List.length_nil] <;> omega

theorem bankLen (u : I → List Nat) (v : J → List Nat) (L : Layer I J) :
    layerSize L ≤ (L.flatMap fun (j,e) => 5 :: (v j ++ encodeExpr u v e)).length := by
  unfold layerSize
  induction L with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rcases x with ⟨j,e⟩
    have := expLen u v e
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

theorem circuitLen (u : I → List Nat) (v : J → List Nat) (C : Circuit I J) :
    C.size ≤ (encodeCircuit u v C).length := by
  have aux (Ls : List (Layer I J)) : (Ls.map layerSize).sum ≤
      (Ls.flatMap fun L => 6 :: ((L.flatMap fun (j,e) =>
        5 :: (v j ++ encodeExpr u v e)) ++ [7])).length := by
    induction Ls with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      have := bankLen u v x
      rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons,
        List.length_append]
      omega
  unfold Circuit.size encodeCircuit
  rw [List.length_append,List.length_cons]
  exact Nat.add_le_add (aux _) (Nat.le_succ_of_le (expLen _ _ _))

theorem flatLen {X : Type} (L : List X) (f : X → List Nat)
    (p : ∀ x, 1 ≤ (f x).length) : L.length ≤ (L.flatMap f).length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    have := p i; omega

theorem streamLen (L : List Nat) : L.length ≤ (stream L).length := by
  induction L with
  | nil => simp
  | cons i L ih => rw [List.length_cons,stream_cons,List.length_append,List.length_cons]; omega

def len (P : Search) (q : P.Query) := (stream (P.render q)).length
theorem smmLen (q : Identical) :
    q.xs.length + (q.C.size+q.C.size) ≤ len SMMMove q := by
  apply Nat.le_trans _ (streamLen _)
  change _ ≤ (encodePair q.u q.v q.xs q.C).length
  have h := flatLen q.xs (fun i => 8 :: q.u i) (by simp)
  have g := circuitLen q.u q.v q.C
  unfold encodePair
  rw [List.length_append,List.length_append]
  omega

theorem mpLen (q : Minimum) : (elements q.n).length ≤ len MPMove q := by
  apply Nat.le_trans _ (streamLen _)
  change _ ≤ ((q.n+1) :: matrix (elements q.n) q.P).length
  rw [List.length_cons,matrixSize]
  have h : 0 < (elements q.n).length := by simp [elements]
  exact Nat.le_succ_of_le (Nat.le_mul_of_pos_right _ h)

def slotBound (b : Nat) := 4*(b+10)*(b+10)
theorem smmBudget (q : Identical) :
    slots q.xs.length (q.C.size+q.C.size) ≤ slotBound (len SMMMove q) :=
  Nat.le_trans (sizeBound _ _) (Nat.mul_le_mul (Nat.mul_le_mul_left 4
    (Nat.add_le_add_right (smmLen q) 10)) (Nat.add_le_add_right (smmLen q) 10))
theorem mpBudget (q : Minimum) :
    ((elements q.n).length+2)*(2*((elements q.n).length+1)+3) ≤ slotBound (len MPMove q) := by
  have h := mpLen q
  let b := len MPMove q
  have a : (elements q.n).length+2 ≤ 2*(b+10) := by unfold b; omega
  have c : 2*((elements q.n).length+1)+3 ≤ 2*(b+10) := by unfold b; omega
  apply Nat.le_trans (Nat.mul_le_mul a c)
  unfold slotBound b
  rw [← Nat.mul_assoc,Nat.mul_right_comm 2 _ 2]
  exact Nat.le_refl _

def byName (f : I → List Nat) (inj : ∀ i j, f i = f j → i = j) : DecidableEq I :=
  fun i j => if e : f i = f j then isTrue (inj i j e) else isFalse (fun h => e (h ▸ rfl))

instance eqWire (q : Identical) : DecidableEq q.I := byName q.u q.iu
instance eqReg (q : Identical) : DecidableEq q.J := byName q.v q.iv

def SMMUpper :=
  ∀ q : Identical, (∃ i, answer q.C q.C q.xs = some i ∧ SMMMove.answers q (q.u i)) ∧
    (∀ i, Verified q.C q.C q.xs.length (ownStart q.xs i) ∧
          Verified q.C q.C q.xs.length (oppStart q.xs i)) ∧
    slots q.xs.length (q.C.size+q.C.size) ≤ slotBound (len SMMMove q)

theorem smmUpper : SMMUpper := by
  intro q
  have ne : q.xs ≠ [] := by
    obtain ⟨i,_⟩ := q.live
    have := q.cover i
    intro e; rw [e] at this; contradiction
  obtain ⟨i,a,b⟩ := answer_ok q.C q.C q.xs q.cover q.once ne
  exact ⟨⟨i,a,i,rfl,b⟩,certified q.C q.C q.xs q.cover,smmBudget q⟩

def MPUpper :=
  ∀ q : Minimum, let xs := elements q.n
    let cap := (xs.length+2)*(2*(xs.length+1)+3)
    cap ≤ slotBound (len MPMove q) ∧ ∃ i : Option (Fin q.n),
      Path (Order.game q.P) cap (.visit xs,[]) (.ret (true,some i),[]) ∧
      MPMove.answers q [i.elim 0 (fun j => j.val+1)]

theorem mpUpper : MPUpper := by
  intro q
  have cover : Covers (elements q.n) := by rintro (_|i) <;> simp [elements]
  obtain ⟨i,w,h⟩ := Order.search q.P _ cover q.least
  exact ⟨mpBudget q,i,h,i,rfl,w⟩

theorem complete15 (hex : Hex.HexTheorem) (reisch : Reisch22) :
    BitHard SMMMove ∧ SMMUpper := ⟨theorem15_bits hex reisch,smmUpper⟩
theorem complete18 (grier : Grier27) :
    BitHard MPMove ∧ MPUpper := ⟨theorem18_bits grier,mpUpper⟩
end Steal.Code

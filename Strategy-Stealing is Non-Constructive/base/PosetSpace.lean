import DFS
import StrategyStealing
namespace Steal.Order
open DFS
variable {X : Type}

def left (P : Order X) (xs : List X) (x : X) := xs.filter fun y => !(P.le y x)
def present (xs : List X) : Hand X := fun x => x ∈ xs

def game (P : Order X) : Rules (List X) X where
  stop _ := none
  moves xs := xs
  child := left P
  want _ := true
  flip := true
  size := List.length

theorem smaller (P : Order X) (xs : List X) (x : X) (h : x ∈ xs) :
    (left P xs x).length < xs.length := by
  have s : (left P xs x).Sublist xs := List.filter_sublist
  apply Nat.lt_of_le_of_ne s.length_le
  intro eq
  rw [← s.eq_of_length eq] at h
  simp [left,P.refl] at h

theorem after (P : Order X) (xs : List X) (x : X) :
    present (left P xs x) = cut P (present xs) x := by
  funext y
  simp [present,left,cut]

theorem bounded (P : Order X) (n d : Nat) (xs : List X) (le : xs.length ≤ d) (nd : d ≤ n) :
    Bounded (game P) (2*n+3) d xs := by
  induction d generalizing xs with
  | zero =>
    have e : xs = [] := by simpa using le
    subst xs; simp [Bounded,game]
  | succ d ih =>
    rw [Bounded]
    refine ⟨by simp [game]; omega,fun _ i m => ih _ ?_ (by omega)⟩
    exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (smaller P xs i m) le)

theorem solve_correct (P : Order X) (d : Nat) (xs : List X) (le : xs.length ≤ d) :
    Result P (present xs) (solve (game P) d xs).1 := by
  induction d generalizing xs with
  | zero =>
    have e : xs = [] := by simpa using le
    subst xs
    exact .lose (fun i h => False.elim (List.not_mem_nil h))
  | succ d ih =>
    let f := fun i => solve (game P) d (left P xs i)
    have nxt (i : X) (m : i ∈ xs) : Result P (cut P (present xs) i) (f i).1 := by
      rw [← after]
      exact ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (smaller P xs i m) le))
    have eq : (scan (game P) xs f xs).1 = true ↔ ∃ i, i ∈ xs ∧ (f i).1 = false := by
      simpa [matchesChild,game] using (scan_iff (game P) xs f xs).1
    change Result P (present xs) (scan (game P) xs f xs).1
    cases e : (scan (game P) xs f xs).1 with
    | true =>
      obtain ⟨i,m,g⟩ := eq.mp e
      exact .win (x := i) m (g ▸ nxt i m)
    | false =>
      refine .lose (fun i m => ?_)
      have g : (f i).1 = true := by
        cases z : (f i).1 with
        | true => rfl
        | false => exact False.elim (Bool.false_ne_true (e.symm.trans (eq.mpr ⟨i,m,z⟩)))
      exact g ▸ nxt i m

theorem search (P : Order X) (xs : List X) (c : Covers xs)
    (min : ∃ x, ∀ y, P.le x y = true) :
    ∃ i, Move P i ∧
    Path (game P) ((xs.length+2)*(2*(xs.length+1)+3)) (.visit xs,[])
      (.ret (true,some i),[]) := by
  obtain ⟨m,hm⟩ := min
  obtain ⟨w,hw⟩ := minimumWins xs c P m hm
  let f := fun i => solve (game P) xs.length (left P xs i)
  have eq : present xs = full := by funext i; exact propext ⟨fun _ => trivial,fun _ => c i⟩
  have nxt (i : X) : Result P (cut P full i) (f i).1 := by
    rw [← eq,← after]
    exact solve_correct P _ _ (Nat.le_of_lt (smaller P xs i (c i)))
  have fw := nxt w
  have loss : (f w).1 = false := by
    cases e : (f w).1 with
    | false => rfl
    | true => rw [e] at fw; exact False.elim (unique fw hw)
  have prop := scan_iff (game P) xs f xs
  have ok := prop.1.mpr ⟨w,c w,by simp [game,matchesChild,loss]⟩
  obtain ⟨i,ans⟩ := prop.2.2 ok
  have bad : (f i).1 = false := by simpa [game,matchesChild] using (prop.2.1 i ans).2
  have res := nxt i
  rw [bad] at res
  refine ⟨i,res,?_⟩
  have p := root _ _ _ xs (bounded P (xs.length+1) (xs.length+1) xs (by omega) (by omega))
  have out : scan (game P) xs f xs = (true,some i) := Prod.ext ok ans
  change Path _ _ _ (.ret (scan (game P) xs f xs),[]) at p
  rwa [out] at p
end Steal.Order

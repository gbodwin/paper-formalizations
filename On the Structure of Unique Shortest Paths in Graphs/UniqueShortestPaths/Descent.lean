import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Printed p. 14, footnote 5. A legal infinite run when skips may be
chosen before semisimplification. Equal words are combined by addition.
The merged word is split at two occurrences of 1. Both operations use
the whole required mass, never an arbitrarily chosen smaller portion. -/
noncomputable section
namespace UniqueShortestPaths.Descent
open scoped Classical
abbrev V := Fin 4
abbrev W := List V → ℝ

def term (p : List V) (x : ℝ) : W := fun q => if q = p then x else 0

def Valid (w : W) := 0 ≤ w ∧ {p | w p ≠ 0}.Finite ∧ w [] = 0

theorem add (w : W) (h : Valid w) (p : List V) (hp : p ≠ []) (x : ℝ) (hx : 0 ≤ x) :
    Valid (w + term p x) := by
  refine ⟨fun q => add_nonneg (h.1 q) (by simp only [term]; split <;> simp [hx]),?_,?_⟩
  · apply (h.2.1.insert p).subset
    intro q hq
    by_cases he : q = p
    · exact .inl he
    exact .inr (by simpa [term,he] using hq)
  simp [term,h.2.2,Ne.symm hp]

/-- A restricted set of legal moves suffices. The first word has
at least as much mass as the second, so the minimum equals y. -/
inductive Move : W → W → Prop
  | skip (R : W) (l m r : List V) (a b : V) (x y : ℝ)
      (ok : Valid R) (mid : m ≠ []) (diff : l ++ [a,b] ++ r ≠ a :: m ++ [b])
      (clear₁ : R (l ++ [a,b] ++ r) = 0) (clear₂ : R (a :: m ++ [b]) = 0)
      (pos : 0 < y) (le : y ≤ x) :
      Move (R + term (l ++ [a,b] ++ r) x + term (a :: m ++ [b]) y)
           (R + term (l ++ [a,b] ++ r) (x-y) + term (l ++ (a :: m ++ [b]) ++ r) y)
  | split (R : W) (l m r : List V) (b : V) (y : ℝ)
      (ok : Valid R) (pref : l ≠ []) (mid : m ≠ [])
      (clear : R (l ++ (b :: m ++ [b]) ++ r) = 0) (pos : 0 < y) :
      Move (R + term (l ++ (b :: m ++ [b]) ++ r) y)
           (R + term (l ++ [b] ++ r) y + term (b :: m ++ [b]) y)

def v (i : Bool) : V := if i then 3 else 2
def word (i : Bool) : List V := [0,1,v i,1]
def cycle (i : Bool) : List V := [1,v i,1]
def t : ℝ := (Real.sqrt 5 - 1) / 2

theorem ratio : 0 < t ∧ t^2 = 1 - t := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold t
  constructor
  · nlinarith [Real.sqrt_nonneg 5]
  nlinarith

def side : ℕ → Bool
  | 0 => false
  | n+1 => !(side n)

def rest : ℕ → W
  | 0 => 0
  | n+1 => rest n + term (cycle (side n)) (t^(n+1))

theorem good (n : ℕ) : Valid (rest n) ∧ ∀ p, 3 < p.length → rest n p = 0 := by
  induction n with
  | zero => simp [rest,Valid]
  | succ n ih =>
    refine ⟨add _ ih.1 _ (by simp [cycle]) _ (pow_nonneg ratio.1.le _),?_⟩
    intro p hp
    have hn : p ≠ cycle (side n) := by rintro rfl; simp [cycle] at hp
    simp [rest,term,hn,ih.2 p hp]

def S (n : ℕ) := rest n + term (word (side n)) (t^n) +
  term (word (!(side n))) (t^(n+1))

theorem infinite_run (n : ℕ) :
    Valid (S n) ∧ ∃ B, Valid B ∧ Move (S n) B ∧ Move B (S (n+1)) := by
  let i := side n
  let M : List V := [0,1,v (!i),1,v i,1]
  have h := good n
  have eq : t^n - t^(n+1) = t^(n+2) := by
    rw [pow_add t n 2,ratio.2,mul_sub,mul_one,pow_succ]
  have pos : 0 < t^(n+1) := pow_pos ratio.1 _
  have le : t^(n+1) ≤ t^n := sub_nonneg.mp (eq.symm ▸ pow_nonneg ratio.1.le _)
  let R := rest n + term (word i) (t^(n+2))
  have hr : Valid R := add _ h.1 _ (by simp [word]) _ (pow_nonneg ratio.1.le _)
  refine ⟨add _ (add _ h.1 _ (by simp [word]) _ (pow_nonneg ratio.1.le _))
    _ (by simp [word]) _ pos.le,R + term M (t^(n+1)),add _ hr _ (by simp [M]) _ pos.le,?_,?_⟩
  · have m := Move.skip (rest n) [] [1,v (!i)] [v i,1] 0 1 (t^n) (t^(n+1))
      h.1 (by simp) (by cases i <;> decide) (h.2 _ (by simp)) (h.2 _ (by simp)) pos le
    rw [eq] at m
    exact m
  have hl : R M = 0 := by
    have hx : M ≠ word i := by simp [M,word]
    simp only [R,Pi.add_apply,h.2 M (by simp [M]),term,ite_eq_right hx,add_zero]
  have m := Move.split R [0,1,v (!i)] [v i] [] 1 (t^(n+1)) hr
    (by simp) (by simp) hl pos
  change Move (R + term M (t^(n+1))) (R + term (word (!i)) (t^(n+1)) + term (cycle i) (t^(n+1))) at m
  convert m using 1
  simp only [S,rest,side,Bool.not_not,R,i]
  ac_rfl

end UniqueShortestPaths.Descent
end

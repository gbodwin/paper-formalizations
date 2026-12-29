import Weak.Compare
namespace Directed.LDD
open Maker Online Adaptive Finset Height
variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    (s : Ties.Policy V) (L : ℚ)

/-- An exact guard for all orders. Only the narrow band on nondyadic
orders is handed back to the original comparator. -/
def guard (n : ℕ) (a b : ℚ) : Bool :=
  if n = 0 then logarithmic n a b
  else if short n.log2 a b = false then false
  else if short (n.log2+1) a b then true
  else compare n a b

theorem guard_eq (n : ℕ) : guard n = logarithmic n := by
  funext a b
  unfold guard
  split
  · rfl
  next nz =>
    have mono (i j : ℕ) (e : i ≤ j) (h : logarithmic j a b = true) :
        logarithmic i a b = true := by
      simp only [logarithmic,decide_eq_true_eq] at h ⊢
      exact lt_of_le_of_lt (Nat.pow_le_pow_left e _) h
    rw [equivalent,equivalent,compare_eq]
    split
    next no =>
      symm
      exact Bool.eq_false_iff.mpr (fun t => by
        have := mono _ _ (Nat.log2_self_le nz) t
        simp [no] at this)
    split
    next yes => exact (mono _ _ Nat.lt_log2_self.le yes).symm
    rfl

theorem dyadic (p : ℕ) : guard (2^p) = short p := by rw [guard_eq,equivalent]

theorem fast_path (p : ℕ) (a b : ℚ) :
    guard (2^p) a b =
      if short p a b = false then false else if short (p+1) a b then true else short p a b := by
  simp [guard,compare,Nat.log2_two_pow]

def beginRun (past : List (Finset V)) :=
  let P := initial G L
  Ties.follow G s past (guard (Fintype.card V)) P.card [] P univ (fun _ _ => 1/L) (1/L)

def copies : ℕ → List (Finset V) → Runner (List (Finset V))
  | 0,_ => done []
  | k+1,a => Online.chain (beginRun G s L a) fun x =>
    Online.chain (copies k (x::a)) fun xs => done (x::xs)

theorem copy_eq (k : ℕ) (past : List (Finset V)) :
    copies G s L k past = Ties.series G s L k past := by
  induction k generalizing past with
  | zero => rfl
  | succ k ih => simp only [copies,Ties.series,beginRun,guard_eq,Ties.once,ih]

def fast (C : ℕ) := Online.chain (copies G s L (rounds (Fintype.card V)*C) []) fun xs =>
  done (answer xs)

theorem everyTape (C : ℕ) : fast G s L C = Ties.online G s L C := by
  rw [fast,Ties.online,copy_eq]

def massWidth (n m : ℕ) := n^2 * (n*(m+1)+1)
omit [LinearOrder V] in
theorem weight_width (P : Finset (Pair V)) (U : Finset V) (w : Family V) (m : ℕ)
    (h : ∀ i ∈ P, ∀ x ∈ U, Small m (w i x)) :
    Small (massWidth (Fintype.card V) m) (weight P U w) := by
  have z (i) (hi : i ∈ P) := small_sum U (w i) (h i hi)
  apply (small_sum P _ z).mono
  unfold massWidth
  have bound : P.card ≤ Fintype.card V ^ 2 := by
    simpa [Pair,pow_two] using (card_le_univ P)
  have sub := U.card_le_univ
  gcongr
end Directed.LDD

import Spanning.KQuality

namespace Spanning.CertRead
open Memory Random Finset
variable {n L : ℕ} {A : Type}

/-- A fresh finite fair block at each draw. The tree is evaluated
lazily. Failure is terminal and counted in every loss function. -/
abbrev Block (L : ℕ) := Single.Coins (128*L) L

def coinCost (L : ℕ) := Single.depth (128*L)*(128*L)*(L+L)

inductive Op (L : ℕ) (A : Type)
| finish (x : A)
| fail
| pay (t : ℕ) (p : Op L A)
| flip (p : Block L → Op L A)

def Op.loss (P : A → Prop) [DecidablePred P] : Op L A → ℚ
| .finish x => if P x then 1 else 0
| .fail => 1
| .pay _ p => p.loss P
| .flip p => average (fun x => (p x).loss P)

theorem Op.nonneg (P : A → Prop) [DecidablePred P] (p : Op L A) : 0 ≤ p.loss P := by
  induction p with
  | finish x => simp only [loss]; split <;> norm_num
  | fail => simp [loss]
  | pay _ _ ih => exact ih
  | flip _ ih => exact div_nonneg (sum_nonneg fun i _ => ih i) (Nat.cast_nonneg _)

inductive FitsTime (L : ℕ) (A : Type) : Op L A → ℕ → Prop
| finish (x : A) (k : ℕ) : FitsTime L A (.finish x) k
| fail (k : ℕ) : FitsTime L A .fail k
| pay {p : Op L A} {t k : ℕ} : FitsTime L A p k → FitsTime L A (.pay t p) (t+k)
| flip {p : Block L → Op L A} {k : ℕ} :
    (∀ x, FitsTime L A (p x) k) → FitsTime L A (.flip p) (coinCost L+k)
| weaken {p : Op L A} {k m : ℕ} : FitsTime L A p k → k ≤ m → FitsTime L A p m

def sample (a : Frame n L) (base : Vertex n) (I : Input n) (x : Block L) :=
  Single.run a.cells.rows (Register.view base a.cells) I a.b (128*L) x

def collect (a : Frame n L) (base : Vertex n) (I : Input n) :
    (m : ℕ) → ((Fin m → Edge n) → Op L A) → Op L A
| 0, next => next Fin.elim0
| m+1, next =>
  .flip fun x =>
    let v := sample a base I x
    .pay (v.2+8) (match v.1 with
      | none => .fail
      | some e => collect a base I m (fun w => next (Sampling.Lottery.push e w)))

end Spanning.CertRead

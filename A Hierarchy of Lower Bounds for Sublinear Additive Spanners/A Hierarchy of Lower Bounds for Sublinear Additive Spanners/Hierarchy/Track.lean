import Hierarchy.Frame
set_option autoImplicit false
namespace Hierarchy
variable {P Q S X : Type} {r : ℕ}
structure Track {P Q : Type} (ask : Q → Bool → P) (S X : Type) (r : ℕ) where
  next : ℕ → X → P → X
  valid : ℕ → X → P → Prop
  pos : S → Q → ℕ → X
  score : S → Q → ℕ → X → ℤ
  start : ∀ f i, i ≤ r → Function.Injective (fun s => pos s f i)
  follows : ∀ s f i, i < r → valid i (pos s f i) (ask f (side i)) ∧
    next i (pos s f i) (ask f (side i)) = pos s f (i+1)
  zero : ∀ s f i, i ≤ r → score s f i (pos s f i) = 0
  compare : ∀ s f i x a, i < r → valid i x a →
    score s f (i+1) (next i x a) < score s f i x ∨
    (score s f (i+1) (next i x a) = score s f i x ∧ a = ask f (side i) ∧
     (next i x a = pos s f (i+1) ↔ x = pos s f i))


def Frame.track (F : Frame P S X r) (ask : Q → Bool → P) : Track ask S X r where
  next := F.next
  valid := F.valid
  pos s q := F.pos s (ask q)
  score s q := F.score s (ask q)
  start q := F.start (ask q)
  follows s q := F.follows s (ask q)
  zero s q := F.zero s (ask q)
  compare s q := F.compare s (ask q)

end Hierarchy

prelude
import WalkRouter
namespace WalkMix
open LocalGraph JointCover Fabric Coins Sample
variable {X Y : Type} [DecidableEq Y] {n u b : Nat}
def fiber (l : List X) (g : X → Y) (y : Y) := l.filter fun x => decide (g x = y)

theorem stratify (l : List X) (g : X → Y) (p : X → Prop) (a : Nat)
    (h : ∀ y, count (fiber l g y) p * a ≤ (fiber l g y).length) :
    count l p * a ≤ l.length := by
  have cover : ∃ r : List Y, r.Nodup ∧ ∀ x ∈ l, g x ∈ r := by
    clear h
    induction l with
    | nil => exact ⟨[],by simp⟩
    | cons x l ih =>
      obtain ⟨r,hr,hs⟩ := ih
      by_cases e : g x ∈ r
      · exact ⟨r,hr,fun z hz => (List.mem_cons.mp hz).elim (fun he => he.symm ▸ e) (hs z)⟩
      · exact ⟨g x::r,List.nodup_cons.mpr ⟨e,hr⟩,fun z hz => (List.mem_cons.mp hz).elim
          (fun he => List.mem_cons.mpr (.inl (congrArg g he))) (fun he => .tail _ (hs z he))⟩
  obtain ⟨r,hr,hs⟩ := cover
  have eq (w : X → Nat) : mass r (fun y => mass (fiber l g y) w) = mass l w := by
    simp only [fiber,Moving.portion,decide_eq_true_eq]
    rw [swapMass r l (fun y x => if g x = y then w x else 0)]
    apply Host.list_congr
    intro x hx
    apply Nat.le_antisymm
    · apply one_owner hr (j := g x)
      · intro y _; split <;> omega
      · intro y _ he; simp [he]
    · simpa using summand (hs _ hx) (fun y => if g x = y then w x else 0)
  unfold count
  rw [← eq,← mscale,← Nat.mul_one l.length,← mconst,← eq (fun _ => 1)]
  exact mono fun y _ => by rw [mconst,Nat.mul_one]; exact h y

theorem restricted {A Z : Type} [DecidableEq A] {pool : List A} {xs : List Z}
    {w : Z → A} (hb : 0 < b) (hw : ∀ z ∈ xs, w z ∈ pool)
    (hi : ∀ z ∈ xs, ∀ t ∈ xs, t ≠ z → w t ≠ w z)
    {g : (A → Bool) → Y} (y : Y) (ha : ∀ z ∈ xs, Away (w z) g) :
    Trials (fiber (space b pool) g y) xs (fun z f => f (w z)) b := by
  intro z hz F hf
  let H := fun f => if g f = y then F f else 0
  have away : Away (w z) H := by
    intro f f' he
    simp only [H,ha z hz f f' he,hf f f' (fun t ht hn => he _ (hi z hz t ht hn))]
  simp only [fiber,Moving.portion,decide_eq_true_eq]
  refine Eq.trans (congrArg (· * b) (Host.list_congr ?_)) (heads hb (hw z hz) away)
  intro f _
  by_cases he : g f = y <;> simp [he]
end WalkMix

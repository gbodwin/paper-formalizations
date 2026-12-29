import VFTEmulators.UnionPlan
namespace VFTEmulators.Online.Union
open Finset Priority
noncomputable section
variable {s m d : ℕ}
open scoped Classical

/-- Fill all coordinates of a job with a prescribed local value, ignoring
the two block tags. The actual sampler sees only within-block coordinates. -/
def fill (p : World s m d) : Full s m d :=
  fun e => p.2 e.1.1 (e.1.2,e.2.1.2,e.2.2.2)

/-- Exchange the two prescribed symbols separately at every coordinate.
This also bijects the arbitrary completions on unused coordinates. -/
def shift (p q : World s m d) (w : Trial s m d) : Trial s m d :=
  (q.1,fun e => Equiv.swap (fill p e) (fill q e) (w.2 e))

theorem shifted (p q : World s m d) (w : Trial s m d) (h : cut w = p) :
    cut (shift p q w) = q := by
  subst p
  refine Prod.ext rfl ?_
  funext j e
  change Equiv.swap (sectionTape w.2 j e) (q.2 j e) (sectionTape w.2 j e) = q.2 j e
  exact Equiv.swap_apply_left _ _

theorem undo (p q : World s m d) (w : Trial s m d) (h : cut w = p) :
    shift q p (shift p q w) = w := by
  subst p
  refine Prod.ext rfl ?_
  funext e
  simp only [shift]
  rw [Equiv.swap_comm (fill q e),Equiv.swap_apply_self]

theorem fibers (p q : World s m d) :
    (univ.filter fun w => cut w = p).card = (univ.filter fun w => cut w = q).card := by
  apply card_bij' (fun w _ => shift p q w) (fun w _ => shift q p w)
  · intro w h; exact mem_filter.mpr ⟨mem_univ _,shifted p q w (mem_filter.mp h).2⟩
  · intro w h; exact mem_filter.mpr ⟨mem_univ _,shifted q p w (mem_filter.mp h).2⟩
  · intro w h; exact undo p q w (mem_filter.mp h).2
  · intro w h; exact undo q p w (mem_filter.mp h).2

def preimage (T : Finset (World s m d)) :=
  univ.filter fun w => cut w ∈ T

theorem preimage_size (T : Finset (World s m d)) (p : World s m d) :
    (preimage T).card = T.card * (univ.filter fun w => cut w = p).card := by
  unfold preimage
  have eq := sum_card_fiberwise_eq_card_filter (univ : Finset (Trial s m d)) T cut
  refine Eq.trans ?_ (eq.symm.trans ?_)
  · congr 2
  calc
    _ = ∑ _j ∈ T, (univ.filter fun w => cut w = p).card :=
      sum_congr rfl fun j _ => fibers j p
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul]

theorem count_bound (T : Finset (World s m d)) (a b : ℕ)
    (p : World s m d) (bound : a*T.card ≤ b*Fintype.card (World s m d)) :
    a*(preimage T).card ≤ b*Fintype.card (Trial s m d) := by
  have full := preimage_size univ p
  have hu : preimage (univ : Finset (World s m d)) = univ := by
    ext; simp [preimage]
  rw [hu,card_univ,card_univ] at full
  rw [preimage_size T p,full,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ bound

end
end VFTEmulators.Online.Union

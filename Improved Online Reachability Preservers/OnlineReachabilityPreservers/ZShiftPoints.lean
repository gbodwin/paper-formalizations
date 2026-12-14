import OnlineReachabilityPreservers.ZShiftMask

/-! Take the protected occurrences in each simple row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShiftWidth
open Finset
open scoped Classical
variable {W : ℕ} {V : Type} [LinearOrder V] {l : List V}

noncomputable def protect (W : ℕ) (l : List V) :=
  l.toFinset.filter fun x => Safe W (l.idxOf x)

theorem protect_size (pos : 0 < W) (nd : l.Nodup) :
    l.length ≤ 2*(protect W l).card := by
  refine (count pos _).trans (Nat.mul_le_mul_left _ ?_)
  let A := (range l.length).filter (Safe W)
  let f (i : ℕ) (h : i ∈ A) := l.get ⟨i,mem_range.mp (mem_filter.mp h).1⟩
  have eq (i : ℕ) (h : i ∈ A) : l.idxOf (f i h) = i :=
    List.get_idxOf nd _
  have on (i : ℕ) (m : i ∈ A) : f i m ∈ protect W l := by
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.get_mem _ _),
      by rw [eq i m]; exact (mem_filter.mp m).2⟩
  let g : A → protect W l := fun i => ⟨f i i.property,on i i.property⟩
  apply card_le_card_of_injective (f := g)
  intro i j e
  apply Subtype.ext
  exact (eq i i.property).symm.trans
    ((congrArg (fun v => l.idxOf v.val) e).trans (eq j j.property))

end OnlineReachabilityPreservers.ShiftWidth

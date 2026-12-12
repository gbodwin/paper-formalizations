import OnlineReachabilityPreservers.RavelCharge
import OnlineReachabilityPreservers.RavelSplit

/-! Activate whole groups, retaining only positions whose conflicting groups are inactive. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel.Pool
open Finset BlockSample
local notation "Before" => SourceAudit.BeforeIn
variable {n p L : ℕ} {rows : Fin p → List (Fin n)} {J : Type} [LinearOrder J]
    (a : Pool rows L J) (nd : ∀ i, (rows i).Nodup)
include nd

theorem separate (t : J × Fin n) (m : t.2 ∈ a.parts t.1) : a.label t.1 ∉ a.ban t := by
  rw [(a.mark m).2.2]
  exact apart (nd _) ((a.sub _).subset m)

theorem guard (free : HalfBridgeFree (Before rows) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j → y ∈ rows i → y ∈ rows j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture rows P z B)
    (S : Finset (Fin (n+1))) (B : Finset J) :
    HalfBridgeFree (Before (fun j : B => masked a.parts a.label a.ban S j.val)) 6 := by
  let cut (j : B) := masked a.parts a.label a.ban S j.val
  let src (j : B) := a.parent j.val
  have sub (j : B) : (cut j).Sublist (rows (src j)) :=
    List.filter_sublist.trans (a.sub j.val)
  have fit : Fits rows L cut src := by
    constructor
    · intro j x hx
      exact (a.mark (mem_masked.mp hx).1).2.1
    · intro j x y hx hy
      have e := (a.mark (mem_masked.mp hx).1).2.2.symm.trans (a.mark (mem_masked.mp hy).1).2.2
      have same := congrArg Fin.val e
      rw [key_val (nd _) ((sub j).subset hx),key_val (nd _) ((sub j).subset hy)] at same
      exact same
    · intro i j x y ne eq hx hy hit
      exact ne (Subtype.ext (a.identify eq (mem_masked.mp hx).1 (mem_masked.mp hy).1 (.inr hit)))
    intro i j x y _ eq hx hy hit
    obtain ⟨on,active,_⟩ := mem_masked.mp hx
    rw [(a.mark on).2.2] at active
    change key rows L (src i) x ∈ S at active
    rw [eq] at active hit
    exact disjoint_left.mp (mem_masked.mp hy).2.2 active hit
  refine fit.split (a.mono.comp (Subtype.mono_coe _))
    (fun {j _ _} step => listBefore_of_sublist (paths := fun j => rows (src j)) (cut := cut) (nd _) (sub j) step) ?_ free unique safe
  intro i j x ne eq hx hy
  exact ne (Subtype.ext (a.identify eq (mem_masked.mp hx).1 (mem_masked.mp hy).1 (.inl rfl)))

end OnlineReachabilityPreservers.Ravel.Pool

import OnlineReachabilityPreservers.HalfSixWidthSelection

/-! Choose a list of widths by the occupied levels, skipping empty intervals. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Rungs
open Finset
variable {I : Type*} {H : I → ℕ} {S : I → Finset ℕ} {t a d : ℕ}

/-- Starting above a, choose a row with at least t distinct levels.
The next row must supply its levels strictly above the previous ceiling. -/
def Chain (H : I → ℕ) (S : I → Finset ℕ) (t : ℕ) : ℕ → ℕ → Prop
  | _,0 => True
  | a,d+1 => ∃ i, a < H i ∧ t ≤ ((S i).filter (a < ·)).card ∧ Chain H S t (H i) d

/-- Every row above the initial threshold gets a width no larger than
its ceiling. Fewer than t of its occupied levels exceed that width index. -/
def Menu (H : I → ℕ) (S : I → Finset ℕ) (t a d : ℕ) :=
  ∃ w : Fin d → ℕ, ∀ i, a ≤ H i → ∃ j, a ≤ w j ∧ w j ≤ H i ∧
    ((S i).filter (w j < ·)).card < t

theorem strict_ceiling (cap : ∀ i, ∀ x ∈ S i, x ≤ H i)
    (ht : 0 < t) {i : I} (many : t ≤ ((S i).filter (a < ·)).card) : a < H i := by
  obtain ⟨x,hx⟩ := card_pos.mp (ht.trans_le many)
  obtain ⟨hit,lt⟩ := mem_filter.mp hx
  exact lt.trans_le (cap i x hit)

/-- Greedily use the smallest ceiling still requiring a wider slot. -/
theorem choose_menu [Fintype I] (cap : ∀ i, ∀ x ∈ S i, x ≤ H i)
    (ht : 0 < t) (no : ¬ Chain H S t a d) : Menu H S t a d := by
  classical
  induction d generalizing a with
  | zero => exact (no trivial).elim
  | succ d ih =>
    let B := univ.filter fun i => t ≤ ((S i).filter (a < ·)).card
    by_cases some : B.Nonempty
    · obtain ⟨u,hu,least⟩ := exists_min_image B H some
      have many := (mem_filter.mp hu).2
      have lt := strict_ceiling cap ht many
      obtain ⟨w,cover⟩ := ih (a := H u) (fun c => no ⟨u,lt,many,c⟩)
      refine ⟨Fin.cons a w,fun i hi => ?_⟩
      by_cases need : t ≤ ((S i).filter (a < ·)).card
      · obtain ⟨j,hj,b,few⟩ := cover i (least i (mem_filter.mpr ⟨mem_univ _,need⟩))
        exact ⟨j.succ,by simpa using And.intro (lt.le.trans hj) (And.intro b few)⟩
      exact ⟨0,by simpa using And.intro hi (lt_of_not_ge need)⟩
    refine ⟨fun _ => a,fun i hi => ⟨0,le_rfl,hi,lt_of_not_ge fun e =>
      some ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩⟩

theorem Chain.supply (cap : ∀ i, ∀ x ∈ S i, x ≤ H i)
    {U : Finset ℕ} (inside : ∀ i, S i ⊆ U) (c : Chain H S t a d) :
    d*t ≤ (U.filter (a < ·)).card := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    obtain ⟨i,lt,many,rest⟩ := c
    have dis : Disjoint (U.filter (H i < ·)) ((S i).filter (a < ·)) := by
      refine disjoint_left.mpr fun x hx hs => ?_
      exact (mem_filter.mp hx).2.not_ge (cap i x (mem_filter.mp hs).1)
    have sub : U.filter (H i < ·) ∪ (S i).filter (a < ·) ⊆ U.filter (a < ·) := by
      intro x hx
      rcases mem_union.mp hx with m|m
      · exact mem_filter.mpr ⟨(mem_filter.mp m).1,lt.trans (mem_filter.mp m).2⟩
      exact mem_filter.mpr ⟨inside i (mem_filter.mp m).1,(mem_filter.mp m).2⟩
    rw [Nat.succ_mul]
    exact (Nat.add_le_add (ih rest) many).trans
      ((card_union_of_disjoint dis).symm.trans_le (card_le_card sub))

end OnlineReachabilityPreservers.Rungs

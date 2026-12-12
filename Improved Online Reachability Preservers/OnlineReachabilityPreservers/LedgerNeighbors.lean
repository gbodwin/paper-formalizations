import OnlineReachabilityPreservers.ForkFull

/-! Only two other rows through a point can share another point with its row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ledger
open Finset Fork
local notation "Before" => SourceAudit.BeforeIn
variable {I V : Type*} [DecidableEq V] {rows : I → List V} {h : ℕ}
  {i j a b c : I} {x y z w v : V}

def Single (rows : I → List V) (i j : I) (y : V) : Prop :=
  i ≠ j ∧ ∀ ⦃u⦄, u ∈ rows i → u ∈ rows j → u = y

theorem parallel (free : BridgeFree (Before rows) (h+5))
    (s : Before rows i x y) (t : Before rows j x y) : i = j := by
  by_contra ne
  exact (Route.single t).forbidden (by simp) (by simpa using ne) s (by simp) free

theorem few [Fintype I] (free : BridgeFree (Before rows) (h+5))
    (i : I) {y : V} (_on : y ∈ rows i) :
    ∃ E : Finset I, E.card ≤ 3 ∧ ∀ j, y ∈ rows j → j ∉ E → Single rows i j y := by
  classical
  let P := univ.filter fun j => i ≠ j ∧ ∃ u ∈ rows i, Before rows j y u
  let Q := univ.filter fun j => i ≠ j ∧ ∃ u ∈ rows i, Before rows j u y
  have p : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ia,u,m,yu⟩ := (mem_filter.mp ha).2
    obtain ⟨ib,v,l,yv⟩ := (mem_filter.mp hb).2
    by_cases same : u = v
    · subst v
      exact parallel free yu yv
    by_contra ab
    rcases listBefore_total (paths := rows) m l same with uv|vu
    · exact (free (by omega : 1+2 ≤ h+5)).false (threeListBridge ia.symm (Ne.symm ab) ib.symm yu uv yv)
    exact (free (by omega : 1+2 ≤ h+5)).false (threeListBridge ib.symm ab ia.symm yv vu yu)
  have q : Q.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ia,u,m,uy⟩ := (mem_filter.mp ha).2
    obtain ⟨ib,v,l,vy⟩ := (mem_filter.mp hb).2
    by_cases same : u = v
    · subst v
      exact parallel free uy vy
    by_contra ab
    rcases listBefore_total (paths := rows) m l same with uv|vu
    · exact (free (by omega : 1+2 ≤ h+5)).false (threeListBridge ib ia.symm ab uv vy uy)
    exact (free (by omega : 1+2 ≤ h+5)).false (threeListBridge ia ib.symm (Ne.symm ab) vu uy vy)
  refine ⟨insert i (P ∪ Q),(card_insert_le ..).trans ((Nat.succ_le_succ
    (card_union_le ..)).trans (by omega)),?_⟩
  intro j hy off
  simp only [mem_insert,mem_union,not_or] at off
  refine ⟨(Ne.symm off.1),?_⟩
  intro u ui uj
  by_contra ne
  rcases listBefore_total (paths := rows) uj hy ne with uy|yu
  · exact off.2.2 (mem_filter.mpr ⟨mem_univ _,(Ne.symm off.1),u,ui,uy⟩)
  exact off.2.1 (mem_filter.mpr ⟨mem_univ _,(Ne.symm off.1),u,ui,yu⟩)

end OnlineReachabilityPreservers.Detour.Ledger

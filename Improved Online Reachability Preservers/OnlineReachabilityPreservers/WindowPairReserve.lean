import OnlineReachabilityPreservers.TerminalNineSelection

/-! Retain simultaneous entrance witnesses for both lengths from the
original family. One cut on path labels suffices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WindowPair
open Finset Detour TerminalCut
local notation "Before" => SourceAudit.BeforeIn
variable {p : ℕ} {V : Type} [LinearOrder V] [Fintype V] {rows : Fin p → List V}

theorem reserve_pair_at (r : ℕ) (ss : ∀ i, (rows i).Nodup) :
    ∃ part : Fin p → List V, (∀ i, (part i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 4*(4+r)*∑ i, (part i).length ∧
      Reserved rows part 2 ∧ Reserved rows part r := by
  classical
  have pick (t : ℕ) (i : Fin p) (v : V) : ∃ b : List (Fin p), i ∉ b ∧ b.length ≤ t+1 ∧
      ∀ R, Possible rows t v i R → ∃ S a, R ≤ S ∧ Entrance rows t v i S a ∧ b = S :: a := by
    let options := univ.filter (Possible rows t v i)
    by_cases ne : options.Nonempty
    · let S := options.max' ne
      obtain ⟨a,ok⟩ := (mem_filter.mp (show S ∈ options from max'_mem options ne)).2
      exact ⟨S :: a,(List.nodup_cons.mp ok.2.1).1,by simpa using ok.1,
        fun R good => ⟨S,a,le_max' options R (mem_filter.mpr ⟨mem_univ _,good⟩),ok,rfl⟩⟩
    exact ⟨[],by simp,by simp,fun R good =>
      (ne ⟨R,mem_filter.mpr ⟨mem_univ _,good⟩⟩).elim⟩
  choose bad off size bound using pick
  let both (i : Fin p) (v : V) := (bad 2 i v ++ bad r i v).toFinset
  have miss (i v) : i ∉ both i v := by simp [both,off]
  have small (i v) : (both i v).card ≤ 4+r := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_append]
    have := size 2 i v
    have := size r i v
    omega
  obtain ⟨part,sub,mass,apart⟩ := cut_incidence Prod.fst ss (by omega : 0 < 4+r)
    (fun a => both a.1 a.2) (fun a => miss _ _) (fun a => small _ _)
  have good (t : ℕ) (either : t = 2 ∨ t = r) : Reserved rows part t := by
    intro i v R hit possible
    obtain ⟨S,a,le,entry,eq⟩ := bound t i v R possible
    refine ⟨S,a,le,entry,fun j hj => List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)⟩
    apply apart i v hit j z hz
    change j ∈ both i v
    rw [← eq] at hj
    apply List.mem_toFinset.mpr
    apply List.mem_append.mpr
    rcases either with rfl|rfl
    · exact .inl hj
    · exact .inr hj
  exact ⟨part,sub,mass,good 2 (.inl rfl),good r (.inr rfl)⟩

theorem reserve_pair (ss : ∀ i, (rows i).Nodup) :
    ∃ part : Fin p → List V, (∀ i, (part i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ 28*∑ i, (part i).length ∧
      Reserved rows part 2 ∧ Reserved rows part 3 :=
  reserve_pair_at 3 ss

theorem prepare (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 9) :
    ∃ kept : Fin p → List V, (∀ i, (kept i).Sublist (rows i)) ∧
      Reserved rows kept 2 ∧ Reserved rows kept 3 ∧ NoCycle kept 2 ∧
      (∑ i, (rows i).length) ≤ 114688 * ∑ i, (kept i).length := by
  obtain ⟨part,left,cost,two,three⟩ := reserve_pair ss
  have valid := localOrderAdmissible_of_sublist (half := true) ss left free
  obtain ⟨kept,right,pay,safe⟩ := eliminate_half_cycles part
    (fun i => (left i).nodup (ss i)) (by decide : 0 < 2) (fun _ h => valid (by omega))
  have down {t} (h : Reserved rows part t) : Reserved rows kept t := by
    intro i v R on poss
    obtain ⟨S,a,lt,e,off⟩ := h ((right i).subset on) poss
    refine ⟨S,a,lt,e,fun j hit => ?_⟩
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      ((right j).length_le.trans (by rw [off j hit]; rfl)))
  refine ⟨kept,fun i => (right i).trans (left i),down two,down three,safe,?_⟩
  norm_num at pay
  omega

end OnlineReachabilityPreservers.WindowPair

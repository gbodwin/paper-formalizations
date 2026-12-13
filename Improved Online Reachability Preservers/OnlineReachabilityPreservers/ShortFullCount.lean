import OnlineReachabilityPreservers.ShortFullSupply

/-! For one original row the number of usable marked positions times L
is bounded by the number of blocks times p times h+1. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.ShortFull
open Finset Detour Detour.Ledger OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p W h L : ℕ} {rows : Fin p → List (Fin n)} {i j c : Fin p} {x y z : Fin n}

theorem charge {T I K : Type*} [Fintype T] [Fintype K] [DecidableEq I] [DecidableEq K]
    (key : T → K) (idx : T → I) (rank : T → ℕ) (A : T → Finset I)
    (few : ∀ t, (A t).card ≤ h+1)
    (inj : ∀ t u, key t = key u → idx t = idx u → t = u)
    (hit : ∀ t u, key t = key u → rank t ≤ rank u → idx t ∈ A u) :
    Fintype.card T ≤ (h+1)*Fintype.card K := by
  classical
  rw [← card_univ,card_eq_sum_card_fiberwise (f := key) (t := univ) (fun _ _ => mem_univ _),
    mul_comm]
  have each (a : K) (_ : a ∈ univ) : (univ.filter fun t => key t = a).card ≤ h+1 := by
    let s := univ.filter fun t => key t = a
    by_cases ne : s.Nonempty
    · obtain ⟨u,m,best⟩ := exists_max_image s rank ne
      refine (card_le_card_of_injOn (s := s) idx ?_ ?_).trans (few u)
      · intro t mt
        exact hit t u ((mem_filter.mp mt).2.trans (mem_filter.mp m).2.symm) (best t mt)
      intro t mt v mv
      exact inj _ _ ((mem_filter.mp mt).2.trans (mem_filter.mp mv).2.symm)
    change s.card ≤ h+1
    rw [not_nonempty_iff_eq_empty.mp ne]
    simp
  simpa using sum_le_sum each

open Detour.Fork

theorem per_row (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (rich : Rich rows 3) (i : Fin p) (S : Finset (Fin n))
    (use : ∀ y ∈ S, y ∈ rows i ∧ Cross rows W i y h ∧
      5 ≤ (wideRows rows (L+(h+1)) y).card) :
    S.card*L ≤ (h+1)*(((rows i).length/W+1)*p) := by
  classical
  choose j B f c entry using fun y : S =>
    supply ss free rich (use _ y.property).1 (use _ y.property).2.1 (use _ y.property).2.2
  let slot (y : S) : Fin ((rows i).length/W+1) :=
    ⟨block rows W i y.val,Nat.lt_succ_of_le (Nat.div_le_div_right
      (List.idxOf_lt_length_of_mem (use _ y.property).1).le)⟩
  let key (t : S × Fin L) := (slot t.1,c t.1 t.2)
  let rank (t : S × Fin L) := (rows (c t.1 t.2)).idxOf (f t.1 t.2)
  let A (t : S × Fin L) := insert (j t.1) (B t.1)
  have few (t : S × Fin L) : (A t).card ≤ h+1 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (entry t.1 t.2).few)
  have inj (t u : S × Fin L) (e : key t = key u) (same : j t.1 = j u.1) : t = u := by
    rcases t with ⟨y,l⟩
    rcases u with ⟨w,m⟩
    have last : c y l = c w m := congrArg Prod.snd e
    change j y = j w at same
    have r := entry y l
    rw [same,last] at r
    obtain ⟨first,final⟩ := r.same (entry w m)
    obtain rfl := Subtype.ext first
    rw [(f y).injective final]
  have hit (t u : S × Fin L) (e : key t = key u) (le : rank t ≤ rank u) :
      j t.1 ∈ A u := by
    have last : c t.1 t.2 = c u.1 u.2 := congrArg Prod.snd e
    have start : slot t.1 = slot u.1 := congrArg Prod.fst e
    have r := entry t.1 t.2
    unfold rank at le
    rw [last] at r le
    exact r.cover free (entry u.1 u.2) (congrArg Fin.val start) le
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    charge key (fun t => j t.1) rank A few inj hit

end OnlineReachabilityPreservers.ShortFull

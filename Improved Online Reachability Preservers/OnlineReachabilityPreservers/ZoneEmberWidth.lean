import OnlineReachabilityPreservers.ZoneEmberVolume

/-! A width bound for any half cutoff from six, without a restriction on the vertex degrees. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
open scoped Sigma.Lex
variable {a : ℕ} {src : Fin p → List (Fin a)}

theorem width (ss : ∀ i, (src i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before src) (h+4)) (r : Region n p M)
    (hn : 0 < n) (hp : 0 < p) (few : a ≤ 2*n)
    (mass : (∑ i, (src i).length) ≤ M) :
    ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J) (kept : J → List (Fin a)),
      (∀ j, (kept j).Nodup) ∧ HalfBridgeFree (Before kept) (h+4) ∧
      31*Fintype.card J ≤ 39*p ∧ (∀ j, (kept j).length ≤ 4*M/p) ∧
      (∀ v, (occurrences (fun i => (kept i).toFinset) v).card ≤
        (occurrences (fun i => (src i).toFinset) v).card) ∧
      (∑ j, (kept j).length) ≤ M ∧
      76*(∑ i, (src i).length) ≤ 80*(∑ j, (kept j).length) + M := by
  let W := 4*M/p
  have long := r.wide
  have pos : 0 < W := Nat.div_pos (by omega) hp
  have cap : (∑ i, (src i).length) ≤ p*W := by
    have t := Nat.lt_mul_div_succ (4*M) hp
    rw [mul_add,mul_one] at t
    unfold W
    omega
  obtain ⟨out,part,bound⟩ := thin ss large free r hn hp few pos cap
  have nd i := (part i).nodup (ss i)
  have legal : HalfBridgeFree (Before out) (h+4) :=
    localOrderAdmissible_of_sublist (half := true) ss part free
  have top := (sum_le_sum (s := univ) fun i _ => (part i).length_le).trans mass
  obtain ⟨kept,sub,ok,_,paid⟩ := AllCrossings.split nd large legal W
  have fit : 31*Fintype.card (ListBlockIndex out W) ≤ 39*p := by
    have slots := blockIndex_card_precise (fun i => (out i).toFinset) pos
    simp only [Fintype.card_fin,List.toFinset_card_of_nodup (nd _)] at slots
    have lim : Fintype.card (ListBlockIndex out W) ≤ p+M/W :=
      slots.trans (Nat.add_le_add_left (Nat.div_le_div_right top) p)
    have b : 31*(M/W) ≤ 8*p := Splice.room hp (by omega)
    omega
  have deg (v) : (occurrences (fun i => (kept i).toFinset) v).card ≤
      (occurrences (fun i => (src i).toFinset) v).card := by
    refine (card_le_card ?_).trans ((splitListPaths_degree out W v).trans (card_le_card ?_))
    · intro j hit
      exact mem_occurrences.mpr (List.mem_toFinset.mpr ((sub j).subset
        (List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (kept i).toFinset)).mp hit))))
    intro j hit
    exact mem_occurrences.mpr (List.mem_toFinset.mpr ((part j).subset
      (List.mem_toFinset.mp ((mem_occurrences (marks := fun i => (out i).toFinset)).mp hit))))
  have upper : (∑ j, (kept j).length) ≤ M :=
    (sum_le_sum fun i _ => (sub i).length_le).trans ((splitListPaths_size out nd W).trans_le top)
  exact ⟨_,inferInstance,inferInstance,kept,fun j => (sub j).nodup (List.filter_sublist.nodup
    (nd j.fst)),ok,fit,fun j => (sub j).length_le.trans (localPathBlock_length _ (nd j.fst) pos _),
    deg,upper,by omega⟩

end OnlineReachabilityPreservers.Detour.Ember

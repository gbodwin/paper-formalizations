import OnlineReachabilityPreservers.CrownTerminals
import OnlineReachabilityPreservers.CrownKeys
import OnlineReachabilityPreservers.CrownSecond

/-! Count only returns closing on the latest row of their cycle.
At a fixed start and external row, each reserve label can obstruct
at most one other record. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Crown
open Finset Ledger
open Twin (external record recover_half flag)
local notation "Before" => SourceAudit.BeforeIn
variable {p D L h : ℕ} {V : Type*} [LinearOrder V] [Fintype V] {rows kept : Fin p → List V}

omit [Fintype V] in
private theorem identical {T K : Type*} (A C : T → Finset (Fin p)) (key : T → K)
    (off : ∀ t, Disjoint (A t) (C t))
    (inj : ∀ f t u, See f (A t) (C t) → See f (A u) (C u) → key t = key u → t = u)
    (t u : T) (same : key t = key u) (equal : C t = C u) : t = u := by
  let f : Fin p → Fin 2 := fun r => if r ∈ C t then 0 else 1
  have vis (z : T) (e : C z = C t) : See f (A z) (C z) :=
    ⟨fun r mr => ite_eq_right (show r ∉ C t from fun m => disjoint_left.mp (off z) mr (e.symm ▸ m)),
      fun r mr => ite_eq_left (show r ∈ C t from e ▸ mr)⟩
  exact inj f t u (vis t rfl) (vis u equal.symm) same

set_option maxHeartbeats 350000 in
theorem count_half (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (rich : ∀ j z, z ∈ kept j → D+1+h+1 ≤ (Harbor.pool rows z j).card) (L : ℕ) :
    (far kept h (D+h) L).card * D * L * D ≤ (h+1)*(Fintype.card V*p) := by
  classical
  let B := far kept h (D+h) L
  have fact (t : B) := (mem_filter.mp (show t.val ∈ far kept h (D+h) L from t.property)).2
  choose x a data using fun t => (fact t).2
  choose b U reserve using fun t => (data t).2.1.reserve_vertices
  have pay (t) : (a t).toFinset.card ≤ h :=
    (List.toFinset_card_le _).trans (data t).2.2.2.2
  have low (t) : (U t).card ≤ h := (reserve t).2.2.1.trans (data t).2.2.2.2
  have six : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) (k := 6) ss sub
      (show HalfBridgeFree (Before rows) 6 from fun _ le => free (le.trans (by omega)))
  choose k hk using fun t => choices (fun i => (sub i).nodup (ss i)) six (fact t).1 _ (data t).2.2.2.2 (data t).2.2.2.1 _ (low t)
  choose u hu using fun t d => (hk t d).2.2.2.2.2
  choose r hr using fun t d l => external (show HalfBridgeFree (Before rows) 6 from fun _ le => free (le.trans (by omega)))
    (listBefore_of_sublist (ss _) (sub _) (hu t d l).2) (rich _ _ (hu t d l).2.2.1) t.val.1 _ (pay t)
  let T := ((↥B × Fin D) × Fin L) × Fin D
  let A : T → Finset (Fin p) := fun ⟨⟨⟨t,d⟩,l⟩,e⟩ => {t.val.1,k t d,r t d l e}
  let C : T → Finset (Fin p) := fun ⟨⟨⟨t,_⟩,_⟩,_⟩ => (a t).toFinset
  let key : T → V × Fin p := fun ⟨⟨⟨t,d⟩,l⟩,e⟩ => (x t,r t d l e)
  let i : T → Fin p := fun ⟨⟨⟨t,_⟩,_⟩,_⟩ => t.val.1
  let j : T → Fin p := fun ⟨⟨⟨t,d⟩,_⟩,_⟩ => k t d
  have few (z : T) : (C z).card ≤ h := pay z.1.1.1
  have form (z : T) : A z = {i z,j z,(key z).2} := rfl
  have below (z : T) (r) (m : r ∈ C z) : r < i z :=
    (data z.1.1.1).2.2.2.1 r (List.mem_toFinset.mp m)
  have lt (z : T) : i z < j z := (hk z.1.1.1 z.1.1.2).2.1
  have off (z : T) : Disjoint (A z) (C z) := by
    obtain ⟨⟨⟨t,d⟩,l⟩,e⟩ := z
    simp only [A,C,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨fun m => ((data t).2.2.2.1 _ (List.mem_toFinset.mp m)).ne rfl,(hk t d).1,(hr t d l e).1⟩
  have showV (t : B) d l e f
      (see : See f (A (((t,d),l),e)) (C (((t,d),l),e))) :=
    record (data t).1 (hu t d l).2 (hk t d).2.1 (hk t d).2.2.1 (hr t d l e).2.2.2.1
      (hr t d l e).2.1 (hr t d l e).2.2.1 (hr t d l e).2.2.2.2.1
      (hr t d l e).2.2.2.2.2 (reserve t).2.1 (hu t d l).1 (reserve t).2.2.2
      ((reserve t).1.nodup (data t).2.2.1) ((reserve t).1.length_le.trans (data t).2.2.2.2)
      (fun _ m => List.mem_toFinset.mpr ((reserve t).1.subset m)) see
  have inj : ∀ f t v, See f (A t) (C t) → See f (A v) (C v) → key t = key v → t = v := by
    rintro f ⟨⟨⟨t,d⟩,l⟩,e⟩ ⟨⟨⟨v,m⟩,q⟩,s⟩ ht hv same
    obtain ⟨left,right⟩ : x t = x v ∧ r t d l e = r v m q s := Prod.mk.inj same
    have second := showV v m q s f hv
    rw [← left,← right] at second
    obtain ⟨i,y,j,z⟩ := recover_half ss sub large free (showV t d l e f ht) second
      (fun {w} step => by simp [flag,(hk t d).2.2.2.1 w step])
      (fun {w} step => by simp [flag,(hk v m).2.2.2.1 w step])
    have eq : t = v := Subtype.ext (Prod.ext i y)
    subst v
    have eqd := (k t).injective j
    subst m
    have eql := (u t d).injective z
    subst q
    rw [(r t d l).injective right]
  have cross : ∀ t v, key t = key v → i t ≠ j v := by
    rintro ⟨⟨⟨t,d⟩,l⟩,e⟩ ⟨⟨⟨v,m⟩,q⟩,s⟩ eq
    have left : x t = x v := (Prod.mk.inj eq).1
    have step := (data v).1
    rw [← left] at step
    exact Arc.cross six (hk v m).2.1 (data t).1 step (hu v m q).2.1 (hk v m).2.2.1
  have second : ∀ t v, key t = key v → j t = j v → t = v := by
    rintro ⟨⟨⟨t,d⟩,l⟩,e⟩ ⟨⟨⟨v,m⟩,q⟩,s⟩ eq same
    obtain ⟨left,right⟩ : x t = x v ∧ r t d l e = r v m q s := Prod.mk.inj eq
    change k t d = k v m at same
    have step := (data v).1
    rw [← left] at step
    have vs := (hu v m q).2
    have gt := (hk v m).2.1
    have protect := (hk v m).2.2.2.2.1
    rw [← same] at vs gt protect
    have legal : HalfBridgeFree (Before kept) (h+4) :=
      localOrderAdmissible_of_sublist (half := true) (k := h+4) ss sub free
    have equal : t.val.2 = v.val.2 := by
      by_contra ne
      rcases listBefore_total (paths := kept) (i := k t d) (hu t d l).2.1 vs.1 ne with f|f
      · exact ordered legal (hk t d).2.1 gt step (data t).2.1 (data t).2.2.1
          (data t).2.2.2.2 (data t).2.2.2.1 (hk t d).2.2.2.2.1 f
      have rev := (data v).2.1
      rw [← left] at rev
      exact ordered legal gt (hk t d).2.1 (data t).1 rev (data v).2.2.1
        (data v).2.2.2.2 (data v).2.2.2.1 protect f
    rw [← equal] at step
    have start : t.val.1 = v.val.1 := by
      by_contra diff
      exact no_parallel_list_steps six (by decide) diff (data t).1 step
    have equalT : t = v := Subtype.ext (Prod.ext start equal)
    subst v
    have equalD := (k t).injective same
    subst m
    exact identical A C key off inj (((t,d),l),e) (((t,d),q),s) eq rfl
  simpa only [B,T,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    keys key i j C few (conflict key Prod.snd i j A C form off below lt inj) second cross below lt

end OnlineReachabilityPreservers.Detour.Crown

import OnlineReachabilityPreservers.TwinRecord
import OnlineReachabilityPreservers.TwinPin

/-! Count all return terminals, including adjacent comparisons. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Twin
open Finset Ledger
open Beacon (far)
local notation "Before" => SourceAudit.BeforeIn
variable {p D L h : ℕ} {V : Type*} [LinearOrder V] [Fintype V] {rows kept : Fin p → List V}

theorem count_half (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (rich : ∀ j z, z ∈ kept j → D+1+h+1 ≤ (Harbor.pool rows z j).card) (L : ℕ) :
    (far kept h (D+h) L 1).card * D * L * D ≤ (23*h^2)*(Fintype.card V*p) := by
  classical
  let B := far kept h (D+h) L 1
  have fact (t : B) := (mem_filter.mp (show t.val ∈ far kept h (D+h) L 1 from t.property)).2
  choose x a data using fun t => (fact t).2
  choose b U reserve using fun t => (data t).2.2.1.reserve_vertices
  have pay (t) : (a t).toFinset.card ≤ h :=
    (List.toFinset_card_le _).trans (data t).2.2.2.2.2
  have low (t) : (U t).card ≤ h := (reserve t).2.2.1.trans (data t).2.2.2.2.2
  have six : HalfBridgeFree (Before kept) 6 :=
    localOrderAdmissible_of_sublist (half := true) (k := 6) ss sub
      (show HalfBridgeFree (Before rows) 6 from fun _ le => free (le.trans (by omega)))
  choose k hk using fun t => choices (fun i => (sub i).nodup (ss i)) six (fact t).1 _ (pay t) _ (low t)
  choose u hu using fun t d => (hk t d).2.2.2.2
  choose r hr using fun t d l => external (show HalfBridgeFree (Before rows) 6 from fun _ le => free (le.trans (by omega)))
    (listBefore_of_sublist (ss _) (sub _) (hu t d l).2) (rich _ _ (hu t d l).2.2.1) t.val.1 _ (pay t)
  let T := ((↥B × Fin D) × Fin L) × Fin D
  let A : T → Finset (Fin p) := fun ⟨⟨⟨t,d⟩,l⟩,e⟩ => {t.val.1,k t d,r t d l e}
  let C : T → Finset (Fin p) := fun ⟨⟨⟨t,_⟩,_⟩,_⟩ => (a t).toFinset
  let key : T → V × Fin p := fun ⟨⟨⟨t,d⟩,l⟩,e⟩ => (x t,r t d l e)
  have small (z : T) : ((A z).erase (key z).2).card ≤ 2 := by
    obtain ⟨⟨⟨t,d⟩,l⟩,e⟩ := z
    exact three
  have few (z : T) : (C z).card ≤ h := pay z.1.1.1
  have marked (z : T) : (key z).2 ∈ A z := by
    obtain ⟨⟨⟨t,d⟩,l⟩,e⟩ := z
    simp [key,A]
  have off (z : T) : Disjoint (A z) (C z) := by
    obtain ⟨⟨⟨t,d⟩,l⟩,e⟩ := z
    simp only [A,C,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨fun m => (data t).2.2.2.2.1 (List.mem_toFinset.mp m),(hk t d).1,(hr t d l e).1⟩
  have showV (t : B) d l e f
      (see : See f (A (((t,d),l),e)) (C (((t,d),l),e))) :=
    record (data t).1 (hu t d l).2 (hk t d).2.1 (hk t d).2.2.1 (hr t d l e).2.2.2.1
      (hr t d l e).2.1 (hr t d l e).2.2.1 (hr t d l e).2.2.2.2.1
      (hr t d l e).2.2.2.2.2 (reserve t).2.1 (hu t d l).1 (reserve t).2.2.2
      ((reserve t).1.nodup (data t).2.2.2.1) ((reserve t).1.length_le.trans (data t).2.2.2.2.2)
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
  simpa only [B,T,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    pin A C key Prod.snd (h := h) (by omega) small few off marked inj

end OnlineReachabilityPreservers.Detour.Twin

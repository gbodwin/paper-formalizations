import OnlineReachabilityPreservers.LedgerRecord

/-! Count long returns directly in the clipped family, without retaining
only one color class of its rows. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ledger
open Finset Fork
local notation "Before" => SourceAudit.BeforeIn
variable {n p S D L h : ℕ} {rows : Fin p → List (Fin n)}

def Long (rows : Fin p → List (Fin n)) (h S : ℕ) (i : Fin p) (y : Fin n) : Prop :=
  ∃ x a, Before rows i x y ∧ (rows i).idxOf x + S ≤ (rows i).idxOf y ∧
    Route rows y x a ∧ a.Nodup ∧ i ∉ a ∧ a.length ≤ h

theorem count (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (rich : Rich rows (D+h+4)) (B : Finset (Fin p × Fin n))
    (bad : ∀ t : B, Long rows h S t.val.1 t.val.2)
    (wide : ∀ t : B, D+h+4 < (wideRows rows L t.val.2).card) :
    B.card * S * D * L * D ≤ 2^(h+3)*(n*p) := by
  classical
  choose x a data using fun t => bad t
  have short (t) : (a t).length ≤ h := (data t).2.2.2.2.2
  have cost (t) : (a t).toFinset.card ≤ h := (List.toFinset_card_le _).trans (short t)
  choose g hg using fun t => starts ss free (data t).1 (data t).2.2.1
    (data t).2.2.2.1 (data t).2.2.2.2.1 (short t) (data t).2.1
  choose k hk using fun t => continuations ss free (data t).1.2.1 (wide t) _ (cost t)
  choose u hu using fun t d => (hk t d).2.2
  choose r hr using fun t d l => external free rich (hu t d l).2.1 t.val.1 _ (cost t)
  let T := (((↥B × Fin S) × Fin D) × Fin L) × Fin D
  let active : T → Finset (Fin p) := fun ⟨⟨⟨⟨t,_⟩,d⟩,l⟩,b⟩ => {t.val.1,k t d,r t d l b}
  let dead : T → Finset (Fin p) := fun ⟨⟨⟨⟨t,_⟩,_⟩,_⟩,_⟩ => (a t).toFinset
  let key : T → Fin n × Fin p := fun ⟨⟨⟨⟨t,s⟩,d⟩,l⟩,b⟩ => (g t s,r t d l b)
  have small (z : T) : (active z ∪ dead z).card ≤ h+3 := by
    obtain ⟨⟨⟨⟨t,s⟩,d⟩,l⟩,b⟩ := z
    have bound : ({t.val.1,k t d,r t d l b} : Finset _).card ≤ 3 :=
      (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
    exact (card_union_le ..).trans ((Nat.add_le_add bound (cost t)).trans (by omega))
  have off (z : T) : Disjoint (active z) (dead z) := by
    obtain ⟨⟨⟨⟨t,s⟩,d⟩,l⟩,b⟩ := z
    simp only [active,dead,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨fun m => (data t).2.2.2.2.1 (List.mem_toFinset.mp m),(hk t d).1,(hr t d l b).1⟩
  have showV (t : B) s d l b f
      (seen : See f (active ((((t,s),d),l),b)) (dead ((((t,s),d),l),b))) :
      Visible rows f t.val.1 (k t d) (r t d l b) (g t s) t.val.2 (u t d l) :=
    visible_of_seen (hg t s) (hk t d).2.1 (hu t d l) (hr t d l b).2.1
      (hr t d l b).2.2.1 (hr t d l b).2.2.2 seen
  have inj : ∀ f t v, See f (active t) (dead t) → See f (active v) (dead v) →
      key t = key v → t = v := by
    rintro f ⟨⟨⟨⟨t,s⟩,d⟩,l⟩,b⟩ ⟨⟨⟨⟨v,e⟩,m⟩,q⟩,c⟩ ht hv same
    obtain ⟨left,right⟩ : g t s = g v e ∧ r t d l b = r v m q c := Prod.mk.inj same
    have second := showV v e m q c f hv
    rw [← left,← right] at second
    obtain ⟨i,y,j,z⟩ := recover ss free (showV t s d l b f ht) second
    have eq : t = v := Subtype.ext (Prod.ext i y)
    subst v
    have eqd := (k t).injective j
    subst m
    have eql := (u t d).injective z
    subst q
    rw [(g t).injective left,(r t d l).injective right]
  simpa only [T,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    mask_count active dead key (h+3) small off inj

end OnlineReachabilityPreservers.Detour.Ledger

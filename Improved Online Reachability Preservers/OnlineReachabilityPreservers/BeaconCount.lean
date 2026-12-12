import OnlineReachabilityPreservers.BeaconRecover
import OnlineReachabilityPreservers.BeaconChoice
import OnlineReachabilityPreservers.BeaconAverage
import Mathlib.Data.Finset.Sum

/-! Long terminal count for half exclusion at arbitrary cutoffs h+4. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beacon
open Finset Ledger
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [LinearOrder V] [Fintype V] {p h : ℕ} {rows : Fin p → List V}

open scoped Classical in
noncomputable def far (rows : Fin p → List V) (h D L S : ℕ) :=
  (univ : Finset (Fin p × V)).filter fun t =>
    D+h+1 ≤ (Arc.later rows (L+h) t.1 t.2).card ∧
    ∃ x a, Before rows t.1 x t.2 ∧ (rows t.1).idxOf x + S ≤ (rows t.1).idxOf t.2 ∧
      Route rows t.2 x a ∧ a.Nodup ∧ t.1 ∉ a ∧ a.length ≤ h

theorem count (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h)
    (free : HalfBridgeFree (Before rows) (h+4)) (D L S : ℕ) :
    (far rows h D L S).card * S * D * L ≤ 2*(4*h)^4 * (Fintype.card V * Fintype.card V) := by
  classical
  let B := far rows h D L S
  have fact (t : B) := (mem_filter.mp (show t.val ∈ far rows h D L S from t.property)).2
  choose x a data using fun t => (fact t).2
  choose b U reserve using fun t => (data t).2.2.1.reserve_vertices
  have cost (t) : (a t).toFinset.card ≤ h :=
    (List.toFinset_card_le _).trans (data t).2.2.2.2.2
  have low (t) : (U t).card ≤ h := (reserve t).2.2.1.trans (data t).2.2.2.2.2
  have six : HalfBridgeFree (Before rows) 6 := fun _ size => free (size.trans (by omega))
  choose g hg using fun t => Arc.starts (ss _) (data t).1 (data t).2.1
  choose k hk using fun t => Beacon.choose ss six (fact t).1 _ (cost t) _ (low t)
  choose u hu using fun t d => (hk t d).2.2.2
  let T := ((↥B × Fin S) × Fin D) × Fin L
  let live : T → Finset (Fin p ⊕ V) := fun ⟨⟨⟨t,_⟩,d⟩,l⟩ =>
    ({t.val.1,k t d} : Finset _).disjSum {t.val.2,u t d l}
  let dead : T → Finset (Fin p ⊕ V) := fun ⟨⟨⟨t,_⟩,_⟩,_⟩ =>
    (a t).toFinset.disjSum (U t)
  let key : T → V × V := fun ⟨⟨⟨t,s⟩,d⟩,l⟩ => (g t s,u t d l)
  have small (z : T) : (live z).card ≤ 4 := by
    obtain ⟨⟨⟨t,s⟩,d⟩,l⟩ := z
    simp only [live,card_disjSum]
    exact Nat.add_le_add (show ({t.val.1,k t d} : Finset _).card ≤ 2 from
      (card_insert_le ..).trans (by simp)) (show ({t.val.2,u t d l} : Finset _).card ≤ 2 from
      (card_insert_le ..).trans (by simp))
  have few (z : T) : 2*(dead z).card ≤ 4*h := by
    obtain ⟨⟨⟨t,s⟩,d⟩,l⟩ := z
    simp only [dead,card_disjSum]
    have := cost t
    have := low t
    omega
  have off (z : T) : Disjoint (live z) (dead z) := by
    obtain ⟨⟨⟨t,s⟩,d⟩,l⟩ := z
    apply disjoint_left.mpr
    rintro (i|v) hit out
    · simp only [live,inl_mem_disjSum,mem_insert,mem_singleton] at hit
      rcases hit with rfl|rfl
      · exact (data t).2.2.2.2.1 (List.mem_toFinset.mp (inl_mem_disjSum.mp out))
      exact (hk t d).1 (inl_mem_disjSum.mp out)
    simp only [live,inr_mem_disjSum,mem_insert,mem_singleton] at hit
    rcases hit with rfl|rfl
    · exact (reserve t).2.1 (inr_mem_disjSum.mp out)
    exact (hu t d l).1 (inr_mem_disjSum.mp out)
  have seen (t : B) s d l f
      (vis : See f (live (((t,s),d),l)) (dead (((t,s),d),l))) :
      Seen rows (f ∘ Sum.inl) (f ∘ Sum.inr) h t.val.1 (k t d) (g t s) t.val.2 (u t d l) := by
    refine ⟨(hg t s).1,(hu t d l).2,(hk t d).2.1,(hk t d).2.2.1,
      vis.1 _ (by simp [live]),vis.1 _ (by simp [live]),vis.1 _ (by simp [live]),
      vis.1 _ (by simp [live]),x t,b t,(hg t s).2,?_,(reserve t).1.nodup (data t).2.2.2.1,
      (reserve t).1.length_le.trans (data t).2.2.2.2.2,?_⟩
    · exact (reserve t).2.2.2.mono (fun {_ _ _} step => step)
        (fun _ v m => vis.2 _ (inr_mem_disjSum.mpr m))
    exact fun j m => vis.2 _ (inl_mem_disjSum.mpr (List.mem_toFinset.mpr ((reserve t).1.subset m)))
  have inj : ∀ f t v, See f (live t) (dead t) → See f (live v) (dead v) →
      key t = key v → t = v := by
    rintro f ⟨⟨⟨t,s⟩,d⟩,l⟩ ⟨⟨⟨v,e⟩,m⟩,q⟩ ht hv same
    obtain ⟨left,right⟩ : g t s = g v e ∧ u t d l = u v m q := Prod.mk.inj same
    have second := seen v e m q f hv
    rw [← left,← right] at second
    obtain ⟨i,y,j⟩ := Beacon.recover large free (seen t s d l f ht) second
    have eq : t = v := Subtype.ext (Prod.ext i y)
    subst v
    have eqd := (k t).injective j
    subst m
    rw [(g t).injective left,(u t d).injective right]
  let _ : NeZero (4*h) := ⟨by omega⟩
  simpa only [B,T,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Beacon.mask_count live dead key (4*h) small few off inj
end OnlineReachabilityPreservers.Detour.Beacon

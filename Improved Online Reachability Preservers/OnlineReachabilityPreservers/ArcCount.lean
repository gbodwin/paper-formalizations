import OnlineReachabilityPreservers.ArcChoice

/-! Two live rows and at most two inactive rows cost a factor of sixteen. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Arc
open Finset Ledger
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [LinearOrder V] [Fintype V] {p D L : ℕ} {rows : Fin p → List V}

open scoped Classical in
noncomputable def far (rows : Fin p → List V) (D L S : ℕ) :=
  (univ : Finset (Fin p × V)).filter fun t =>
    D+3 ≤ (later rows L t.1 t.2).card ∧
    ∃ x a, Before rows t.1 x t.2 ∧ (rows t.1).idxOf x + S ≤ (rows t.1).idxOf t.2 ∧
      Route rows t.2 x a ∧ a.Nodup ∧ t.1 ∉ a ∧ a.length ≤ 2

theorem count (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6) (D L S : ℕ) :
    (far rows D L S).card * S * D * L ≤ 16 * (Fintype.card V * Fintype.card V) := by
  classical
  let B := far rows D L S
  have fact (t : B) := (mem_filter.mp (show t.val ∈ far rows D L S from t.property)).2
  choose x a data using fun t => (fact t).2
  have cost (t) : (a t).toFinset.card ≤ 2 :=
    (List.toFinset_card_le _).trans (data t).2.2.2.2.2
  choose g hg using fun t => Arc.starts (ss _) (data t).1 (data t).2.1
  choose k hk using fun t => Arc.choose ss free (fact t).1 _ (cost t)
  choose u hu using fun t d => (hk t d).2.2.2
  let T := ((↥B × Fin S) × Fin D) × Fin L
  let live : T → Finset (Fin p) := fun ⟨⟨⟨t,_⟩,d⟩,_⟩ => {t.val.1,k t d}
  let dead : T → Finset (Fin p) := fun ⟨⟨⟨t,_⟩,_⟩,_⟩ => (a t).toFinset
  let key : T → V × V := fun ⟨⟨⟨t,s⟩,d⟩,l⟩ => (g t s,u t d l)
  have small (z : T) : (live z ∪ dead z).card ≤ 4 := by
    obtain ⟨⟨⟨t,s⟩,d⟩,l⟩ := z
    have bound : ({t.val.1,k t d} : Finset _).card ≤ 2 := (card_insert_le ..).trans (by simp)
    exact (card_union_le ..).trans (Nat.add_le_add bound (cost t))
  have off (z : T) : Disjoint (live z) (dead z) := by
    obtain ⟨⟨⟨t,s⟩,d⟩,l⟩ := z
    simp only [live,dead,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨fun m => (data t).2.2.2.2.1 (List.mem_toFinset.mp m),(hk t d).1⟩
  have seen (t : B) s d l f
      (h : See f (live (((t,s),d),l)) (dead (((t,s),d),l))) :
      Seen rows f t.val.1 (k t d) (g t s) t.val.2 (u t d l) :=
    ⟨(hg t s).1,hu t d l,(hk t d).2.1,(hk t d).2.2.1,
      h.1 _ (by simp [live]),h.1 _ (by simp [live]),x t,a t,(data t).1.1,(hg t s).2,
      (data t).2.2.1,(data t).2.2.2.1,(data t).2.2.2.2.2,
      fun b m => h.2 b (List.mem_toFinset.mpr m)⟩
  have inj : ∀ f t v, See f (live t) (dead t) → See f (live v) (dead v) →
      key t = key v → t = v := by
    rintro f ⟨⟨⟨t,s⟩,d⟩,l⟩ ⟨⟨⟨v,e⟩,m⟩,q⟩ ht hv same
    obtain ⟨left,right⟩ : g t s = g v e ∧ u t d l = u v m q := Prod.mk.inj same
    have second := seen v e m q f hv
    rw [← left,← right] at second
    obtain ⟨i,y,j⟩ := Arc.recover free (seen t s d l f ht) second
    have eq : t = v := Subtype.ext (Prod.ext i y)
    subst v
    have eqd := (k t).injective j
    subst m
    rw [(g t).injective left,(u t d).injective right]
  simpa only [show (2:ℕ)^4 = 16 by decide,B,T,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    mask_count live dead key 4 small off inj

end OnlineReachabilityPreservers.Detour.Arc

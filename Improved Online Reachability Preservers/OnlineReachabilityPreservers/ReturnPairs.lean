import OnlineReachabilityPreservers.ReturnRecords

/-! A weighted bound on all pairs, allowing different successor counts,
suffix widths and predecessor counts at every return. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [LinearOrder V] [Fintype V] {p h : ℕ} {rows kept : Fin p → List V}

theorem weighted_pairs (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (x : V) (B : Finset (Fin p × V)) (D L P : ↥B → ℕ)
    (back : ∀ t : B, Before rows t.val.1 x t.val.2 ∧
      ∃ a, Route rows t.val.2 x a ∧ a.Nodup ∧ (∀ r ∈ a, r < t.val.1) ∧ a.length ≤ h)
    (wide : ∀ t : B, D t+h+1 ≤ (Arc.later kept (L t) t.val.1 t.val.2).card)
    (rich : ∀ (t : B) j z, t.val.1 < j → Before kept j t.val.2 z →
      P t+2 ≤ (Harbor.pool rows z j).card) :
    (∑ t : B, D t * L t * P t) ≤ (h-1)*p := by
  classical
  choose a data using fun t => (back t).2
  have six : HalfBridgeFree (Before rows) 6 := fun _ le => free (le.trans (by omega))
  choose k hk using fun t => choices ss sub six (wide t) _ (data t).2.2.2 (data t).2.2.1
  choose u hu using fun t d => (hk t d).2.2.2
  have pass {i u v} (step : Before kept i u v) : Before rows i u v :=
    listBefore_of_sublist (ss i) (sub i) step
  choose r hr using fun t d l => Twin.external (D := P t) (h := 0) six (pass (hu t d l))
    (rich t _ _ (hk t d).1 (hu t d l)) t.val.1 ∅ (by simp)
  have entry (t : B) d l e :
      Entry rows h t.val.1 (k t d) (r t d l e) x t.val.2 (u t d l) (a t) := by
    obtain ⟨_,_,on,prev,ext,absent⟩ := hr t d l e
    obtain ⟨ret,nd,early,len⟩ := data t
    obtain ⟨later,clear,safe,_⟩ := hk t d
    exact ⟨(back t).1,pass (hu t d l),later,clear,ret,nd,len,early,safe,
      prev,on,absent,ext⟩
  let T := Σ t : B, (Fin (D t) × Fin (L t)) × Fin (P t)
  let enc : T → ↥(records rows h x) := fun ⟨t,⟨d,l⟩,e⟩ =>
    ⟨(t.val.1,t.val.2,k t d,u t d l,r t d l e),mem_filter.mpr ⟨mem_univ _,a t,entry t d l e⟩⟩
  have inj : Function.Injective enc := by
    rintro ⟨t,⟨d,l⟩,e⟩ ⟨v,⟨m,o⟩,s⟩ eq
    have same := congrArg Subtype.val eq
    simp only [enc,Prod.mk.injEq] at same
    have tv : t = v := Subtype.ext (Prod.ext same.1 same.2.1)
    subst v
    have eqD := (k t).injective same.2.2.1
    subst m
    have eqL := (u t d).injective same.2.2.2.1
    subst o
    rw [(r t d l).injective same.2.2.2.2]
  apply le_trans _ (records_bound large free x)
  simpa only [T,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    using Fintype.card_le_of_injective enc inj

end OnlineReachabilityPreservers.Detour.Interior

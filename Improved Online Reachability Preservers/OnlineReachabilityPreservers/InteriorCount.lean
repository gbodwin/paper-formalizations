import OnlineReachabilityPreservers.InteriorChoices

/-! At most h-1 entries share a start and a clear predecessor.
For half exclusion through six the key is injective. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Interior
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {p D L h : ℕ} {V : Type*} [LinearOrder V] [Fintype V] {rows kept : Fin p → List V}

theorem count_half (ss : ∀ i, (rows i).Nodup) (sub : ∀ i, (kept i).Sublist (rows i))
    (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4))
    (rich : ∀ j z, z ∈ kept j → D+2 ≤ (Harbor.pool rows z j).card) (L : ℕ) :
    (far kept h D L).card * D * L * D ≤ (h-1)*(Fintype.card V*p) := by
  classical
  let B := far kept h D L
  have fact (t : B) := (mem_filter.mp (show t.val ∈ far kept h D L from t.property)).2
  choose x a data using fun t => (fact t).2
  have six : HalfBridgeFree (Before rows) 6 := fun _ le => free (le.trans (by omega))
  choose k hk using fun t => choices ss sub six (fact t).1 _ (data t).2.2.2.2 (data t).2.2.2.1
  choose u hu using fun t d => (hk t d).2.2.2
  have pass {i u v} (step : Before kept i u v) : Before rows i u v :=
    listBefore_of_sublist (ss i) (sub i) step
  choose r hr using fun t d l => Twin.external (D := D) (h := 0) six (pass (hu t d l))
    (rich _ _ (hu t d l).2.1) t.val.1 ∅ (by simp)
  have entry (t : B) d l e :
      Entry rows h t.val.1 (k t d) (r t d l e) (x t) t.val.2 (u t d l) (a t) := by
    obtain ⟨_,_,on,prev,ext,absent⟩ := hr t d l e
    obtain ⟨first,ret,nd,early,len⟩ := data t
    obtain ⟨later,clear,safe,_⟩ := hk t d
    exact ⟨pass first,pass (hu t d l),later,clear,ret.lift ss sub,nd,len,early,safe,
      prev,on,absent,ext⟩
  let T := ((↥B × Fin D) × Fin L) × Fin D
  let C : T → Finset (Fin p) := fun ⟨⟨⟨t,_⟩,_⟩,_⟩ => inner (a t)
  let key : T → V × Fin p := fun ⟨⟨⟨t,d⟩,l⟩,e⟩ => (x t,r t d l e)
  let i : T → Fin p := fun ⟨⟨⟨t,_⟩,_⟩,_⟩ => t.val.1
  let j : T → Fin p := fun ⟨⟨⟨t,d⟩,_⟩,_⟩ => k t d
  have few (z : T) : (C z).card ≤ h-2 := bound (data z.1.1.1).2.2.2.2
  have below (z : T) (s) (m : s ∈ C z) : s < i z := by
    obtain ⟨⟨⟨t,d⟩,l⟩,e⟩ := z
    exact (entry t d l e).below _ m
  have lt (z : T) : i z < j z := (hk z.1.1.1 z.1.1.2).1
  have second : ∀ t v, key t = key v → j t = j v → t = v := by
    rintro ⟨⟨⟨t,d⟩,l⟩,e⟩ ⟨⟨⟨v,m⟩,q⟩,s⟩ eq same
    obtain ⟨left,right⟩ : x t = x v ∧ r t d l e = r v m q s := Prod.mk.inj eq
    change k t d = k v m at same
    have Q := entry v m q s
    rw [← left,← right,← same] at Q
    obtain ⟨first,mid,last⟩ := (entry t d l e).same_second Q large free
    have eqT : t = v := Subtype.ext (Prod.ext first mid)
    subst v
    have eqD := (k t).injective same
    subst m
    have eqL := (u t d).injective last
    subst q
    rw [(r t d l).injective right]
  have cross : ∀ t v, key t = key v → i t ≠ j v := by
    rintro ⟨⟨⟨t,d⟩,l⟩,e⟩ ⟨⟨⟨v,m⟩,q⟩,s⟩ eq
    obtain ⟨left,right⟩ : x t = x v ∧ r t d l e = r v m q s := Prod.mk.inj eq
    have Q := entry v m q s
    rw [← left,← right] at Q
    exact (entry t d l e).cross Q six
  have hit (t v) (eq : key t = key v) (le : i t ≤ i v) (ne : t ≠ v) :
      i t ∈ C v ∨ j t ∈ C v := by
    have diff : j t ≠ j v := fun e => ne (second t v eq e)
    obtain ⟨⟨⟨t,d⟩,l⟩,e⟩ := t
    obtain ⟨⟨⟨v,m⟩,q⟩,s⟩ := v
    obtain ⟨left,right⟩ : x t = x v ∧ r t d l e = r v m q s := Prod.mk.inj eq
    have Q := entry v m q s
    rw [← left,← right] at Q
    exact (entry t d l e).hit Q large free le diff
  simpa only [B,T,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    show h-2+1 = h-1 by omega] using Crown.keys key i j C few hit second cross below lt

end OnlineReachabilityPreservers.Detour.Interior

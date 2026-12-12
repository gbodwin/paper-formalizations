import OnlineReachabilityPreservers.SummitRecord
import OnlineReachabilityPreservers.SummitStarts
import OnlineReachabilityPreservers.SummitFiber
import OnlineReachabilityPreservers.LedgerLoss
import OnlineReachabilityPreservers.SummitExternal

/-! Bound the number of exposed long returns by scanning records
in order on their common external row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Summit
open Finset Ledger Fork
local notation "Before" => SourceAudit.BeforeIn
variable {n p S D L h : ℕ} {rows : Fin p → List (Fin n)}

/-- Each long return supplies S-h starts. The key is a start and
an external row. Each key occurs at most three times. -/
theorem long_count (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (rich : Rich rows (D+h+4)) (B : Finset (Fin p × Fin n))
    (bad : ∀ t : B, Long rows h S t.val.1 t.val.2)
    (wide : ∀ t : B, D+h+4 < (wideRows rows L t.val.2).card) :
    B.card * (S-h) * (D-h) * L * (D-h) ≤ 3*(n*p) := by
  classical
  choose x a data using fun t => bad t
  have short (t) : (a t).length ≤ h := (data t).2.2.2.2.2
  have cost (t) : (a t).toFinset.card ≤ h := (List.toFinset_card_le _).trans (short t)
  choose g hg using fun t => openings ss free (data t).1 (data t).2.2.1
    (data t).2.2.2.1 (data t).2.2.2.2.1 (short t) (data t).2.1
  choose k hk using fun t => later ss free (data t).1.2.1 (wide t) _ (cost t)
  choose u hu using fun t d => (hk t d).2.2
  choose r hr using fun t d l => earlier free rich (hu t d l).1.2.1 t.val.1 _ (cost t)
  let T := (((↥B × Fin (S-h)) × Fin (D-h)) × Fin L) × Fin (D-h)
  let key : T → Fin n × Fin p := fun ⟨⟨⟨⟨t,s⟩,d⟩,l⟩,b⟩ => (g t s,r t d l b)
  let i : T → Fin p := fun ⟨⟨⟨⟨t,_⟩,_⟩,_⟩,_⟩ => t.val.1
  let j : T → Fin p := fun ⟨⟨⟨⟨t,_⟩,d⟩,_⟩,_⟩ => k t d
  let rank : T → ℕ := fun ⟨⟨⟨⟨t,_⟩,d⟩,l⟩,b⟩ => (rows (r t d l b)).idxOf (u t d l)
  let C : T → Finset (Fin p) := fun ⟨⟨⟨⟨t,_⟩,_⟩,_⟩,_⟩ => (a t).toFinset
  let A (z : T) := (C z).filter fun q => (key z).1 ∈ rows q
  have small (z : T) : (A z).card ≤ 2 := (hg z.1.1.1.1 z.1.1.1.2).1
  have off (z : T) : i z ∉ A z :=
    fun m => (data z.1.1.1.1).2.2.2.2.1 (List.mem_toFinset.mp (mem_filter.mp m).1)
  have entry (t : B) s d l b :
      Entry rows t.val.1 (k t d) (r t d l b) (g t s) t.val.2 (u t d l) (a t).toFinset := by
    have lock := (hg t s).2
    let f : Fin p → Fin 2 := fun e => if e ∈ a t then 0 else 1
    have pass := lock f (by simp [f,(data t).2.2.2.2.1]) (by intro e m; simp [f,m])
    exact ⟨listBefore_of_sublist (ss _) (part rows f _) pass.1,(hu t d l).1,(hk t d).2.1,
      (hr t d l b).2.2.1,(hr t d l b).2.1,(hr t d l b).2.2.2.1,
      ⟨by simpa using (data t).2.2.2.2.1,(hk t d).1,(hr t d l b).1⟩,
      fun f hi dead => lock f hi (fun q m => dead q (List.mem_toFinset.mpr m))⟩
  have unique : ∀ t v, key t = key v → j t = j v → t = v := by
    rintro ⟨⟨⟨⟨t,s⟩,d⟩,l⟩,b⟩ ⟨⟨⟨⟨v,e⟩,m⟩,q⟩,c⟩ same eq
    obtain ⟨left,right⟩ : g t s = g v e ∧ r t d l b = r v m q c := Prod.mk.inj same
    change k t d = k v m at eq
    have second := entry v e m q c
    rw [← left,← right,← eq] at second
    obtain ⟨first,middle,last⟩ := Entry.same free (entry t s d l b) second
    have eqt : t = v := Subtype.ext (Prod.ext first middle)
    subst v
    have eqd := (k t).injective eq
    subst m
    have eql := (u t d).injective last
    subst q
    rw [(g t).injective left,(r t d l).injective right]
  have hit : ∀ t v, key t = key v → rank t ≤ rank v → t ≠ v → i t ∈ A v := by
    rintro ⟨⟨⟨⟨t,s⟩,d⟩,l⟩,b⟩ ⟨⟨⟨⟨v,e⟩,m⟩,q⟩,c⟩ same le ne
    obtain ⟨left,right⟩ : g t s = g v e ∧ r t d l b = r v m q c := Prod.mk.inj same
    have second := entry v e m q c
    change (rows (r t d l b)).idxOf (u t d l) ≤ (rows (r v m q c)).idxOf (u v m q) at le
    rw [← left,← right] at second
    rw [← right] at le
    have last : k t d ∉ (a v).toFinset := by
      intro m'
      have vz := (hr v m q c).2.2.2.1
      rw [← right] at vz
      rcases le.eq_or_lt with eq | lt
      · have sameZ := (List.idxOf_inj (hr t d l b).2.2.2.1).mp eq
        exact (hu v m q).2 _ m' (sameZ ▸ (hu t d l).1.2.1)
      have before : Before rows (r t d l b) (u t d l) (u v m q) :=
        ⟨(hr t d l b).2.2.2.1,vz,lt⟩
      rw [right] at before
      exact (hr v m q c).2.2.2.2 _ before _ m' (hu t d l).1.2.1
    refine mem_filter.mpr ⟨?_,show g v e ∈ rows t.val.1 from left ▸ (entry t s d l b).first.1⟩
    by_contra skip
    exact ne (unique _ _ same (Entry.ordered ss free (entry t s d l b) second le skip last))
  simpa only [T,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    count key i rank A small off hit

end OnlineReachabilityPreservers.Detour.Summit

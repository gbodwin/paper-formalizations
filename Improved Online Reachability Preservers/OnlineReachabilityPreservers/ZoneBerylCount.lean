import OnlineReachabilityPreservers.ZoneBerylWindow

/-! Charging discarded positions to ordered vertex pairs costs at most n squared, with no cutoff factor. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open Crest Arc

theorem slots (ss : ∀ i, (rows i).Nodup) (ok : ∀ i u, u ∈ core i → i ∈ wide rows L u)
    (rich : D ≤ (later rows L i y).card) :
    ∃ f : Fin D ↪ Fin p, ∀ d, i < f d ∧ ∃ g : Fin L ↪ Fin n, ∀ t,
      Before rows (f d) y (g t) ∧ Tail rows core (f d) (g t) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥(later rows L i y)) (by simpa using rich)
  refine ⟨f.trans (Function.Embedding.subtype _),fun d => ?_⟩
  let j := (f d).val
  obtain ⟨active,lt⟩ := mem_filter.mp (f d).property
  have pre {v} (on : j ∈ wide rows L v) :
      v ∈ rows j ∧ (rows j).idxOf v < (rows j).length-L := by
    have hit := (mem_filter.mp on).2
    have mem := List.mem_of_mem_take hit
    exact ⟨mem,(List.mem_take_iff_idxOf_lt mem).mp hit⟩
  obtain ⟨m,bound⟩ := pre active
  obtain ⟨g,hg⟩ := interval (S := L) (rows j) (ss j) (a := (rows j).length-L) (by omega)
  refine ⟨lt,g,fun t => ?_⟩
  have step {v} (on : j ∈ wide rows L v) : Before rows j v (g t) :=
    ⟨(pre on).1,(hg t).1,(hg t).2.symm ▸ (pre on).2.trans_le (Nat.le_add_right _ _)⟩
  exact ⟨step active,fun v on => step (ok j v on)⟩

theorem count (c : Core rows core h) (free : HalfBridgeFree (Before rows) (h+3))
    (ok : ∀ i u, u ∈ core i → i ∈ wide rows L u)
    (B : Finset (Cell n p)) (rich : ∀ t ∈ B, Eligible rows D L t)
    (skip : ∀ t ∈ B, ∃ x, Reject rows core h t.1 t.2 x) :
    B.card * D * L ≤ n*n := by
  choose x hx using fun t : B => skip t t.property
  choose f hf using fun t : B => slots c.ss ok (rich _ t.property).2
  choose g hg using fun (t : B) d => (hf t d).2
  have mark (t : B) d k : Charge rows core h t.val.1 (f t d) (x t) t.val.2 (g t d k) :=
    ⟨hx t,(hf t d).1,(hg t d k).1,(hg t d k).2⟩
  let key : (↥B × Fin D) × Fin L → Fin n × Fin n := fun ⟨⟨t,d⟩,k⟩ => (x t,g t d k)
  have inj : Function.Injective key := by
    rintro ⟨⟨t,d⟩,k⟩ ⟨⟨u,e⟩,m⟩ eq
    obtain ⟨left,right⟩ : x t = x u ∧ g t d k = g u e m := Prod.mk.inj eq
    have rightMark := mark u e m
    rw [← left,← right] at rightMark
    obtain ⟨a,b,j⟩ := (mark t d k).unique c free rightMark
    have same : t = u := Subtype.ext (Prod.ext a b)
    subst u
    have := (f t).injective j
    subst e
    rw [(g t d).injective right]
  simpa using Fintype.card_le_of_injective key inj

end OnlineReachabilityPreservers.Detour.Beryl

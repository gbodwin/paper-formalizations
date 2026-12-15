import OnlineReachabilityPreservers.ZoneDuneSupply

/-! Choose disjoint groups of vertices in a terminal segment of each long path. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}
open Dune Ledger Fork ShortFull OnlineReachabilityPreservers.Span
def earlyPart (rows : Fin p → List (Fin n)) (L : ℕ) (j : Fin p) :=
  (rows j).take ((rows j).length - 2000*L)

theorem suffix (ss : ∀ j, (rows j).Nodup) (size : 2000*L ≤ (rows j).length) :
    ∃ S : Fin (2*L) → Finset (Fin n), (∀ t, (S t).card = 1000) ∧
      ∀ g : Fin n → Fin 100, L ≤ (hits S g).card →
        ∃ z : Fin L ↪ Fin n, ∀ l, g (z l) = 0 ∧
          ∀ y ∈ earlyPart rows L j, Before rows j y (z l) := by
  obtain ⟨f,e⟩ := interval_embedding (S := 2000*L) (rows j) (ss _)
    (a := (rows j).length - 2000*L) (by omega)
  let idx : Fin (2*L) × Fin 1000 ≃ Fin (2000*L) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod];ring)
  let key (t : Fin (2*L)) (d : Fin 1000) := f (idx (t,d))
  let S t := univ.image (key t)
  refine ⟨S,fun t => ?_,?_⟩
  · have one : Function.Injective (key t) :=
      fun _ _ eq => congrArg Prod.snd (idx.injective (f.injective eq))
    unfold S;rw [card_image_of_injective _ one,card_univ,Fintype.card_fin]
  intro g good
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin L) (β := ↥(hits S g)) (by simpa using good)
  have select (l) : ∃ d, g (key (r l).val d) = 0 := by
    have rr := (r l).property
    simp only [hits,mem_filter,mem_univ,true_and] at rr
    obtain ⟨a,m,z⟩ := rr
    obtain ⟨d,_,rfl⟩ := mem_image.mp m
    exact ⟨d,z⟩
  choose d ok using select
  let last l := key (r l).val (d l)
  have one : Function.Injective last :=
    fun _ _ eq => r.injective (Subtype.ext (congrArg Prod.fst (idx.injective (f.injective eq))))
  refine ⟨⟨last,one⟩,fun l => ⟨ok l,?_⟩⟩
  let k := idx ((r l).val,d l)
  intro y on
  have hit := List.mem_of_mem_take on
  have lt := (List.mem_take_iff_idxOf_lt hit).mp on
  change (rows j).idxOf y < (rows j).length - 2000*L at lt
  exact ⟨hit,(e k).1,by change (rows j).idxOf y < (rows j).idxOf (f k); rw [(e k).2]; omega⟩

end OnlineReachabilityPreservers.Detour.Ember

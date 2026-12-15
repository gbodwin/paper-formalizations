import OnlineReachabilityPreservers.ZoneDuneCrop

/-! Each sufficiently long suffix supplies disjoint groups of terminal paths. A successful group gives a reserved terminal meeting the continuation only at its landing. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}

def Landing (rows : Fin p → List (Fin n)) (b : Fin p) (y : Fin n) (c : Fin p) :=
  ∃ z, Before rows b y z ∧ z ∈ rows c ∧ Single rows b c z

theorem supply (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (rich : Rich rows 2) (wide : b ∈ wideRows rows (2000*L) y) :
    ∃ S : Fin (2*L) → Finset (Fin p), (∀ t, (S t).card = 1000) ∧
      ∀ g : Fin p → Fin 100, L ≤ (hits S g).card →
        ∃ c : Fin L ↪ Fin p, ∀ l, g (c l) = 0 ∧ Landing rows b y (c l) := by
  classical
  have take : y ∈ (rows b).take ((rows b).length - 2000*L) := (mem_filter.mp wide).2
  have hit := List.mem_of_mem_take take
  have lt := (List.mem_take_iff_idxOf_lt hit).mp take
  obtain ⟨f,e⟩ := interval_embedding (S := 2000*L) (rows b) (ss _)
    (a := (rows b).idxOf y + 1) (by omega)
  have pick (k) : ∃ c, f k ∈ rows c ∧ Single rows b c (f k) := by
    have atZ := (e k).1
    obtain ⟨r,s⟩ := choose_rows (D := 1) (h := 0) free atZ (incident rows (f k))
      (by have := rich atZ;omega) (fun _ h => (mem_filter.mp h).2) ∅ (by simp)
    exact ⟨r 0,(mem_filter.mp (s 0).1).2,(s 0).2.2⟩
  choose c prop using pick
  have inj : Function.Injective c := by
    intro k l eq
    have onL := (prop k).1
    rw [eq] at onL
    exact f.injective ((prop l).2.2 (e k).1 onL)
  let idx : Fin (2*L) × Fin 1000 ≃ Fin (2000*L) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod];ring)
  let key (t : Fin (2*L)) (d : Fin 1000) := c (idx (t,d))
  let S t := univ.image (key t)
  refine ⟨S,fun t => ?_,?_⟩
  · have one : Function.Injective (key t) :=
      fun _ _ eq => congrArg Prod.snd (idx.injective (inj eq))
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
    fun _ _ eq => r.injective (Subtype.ext (congrArg Prod.fst (idx.injective (inj eq))))
  refine ⟨⟨last,one⟩,fun l => ⟨ok l,?_⟩⟩
  let k := idx ((r l).val,d l)
  exact ⟨f k,⟨hit,(e k).1,by rw [(e k).2];omega⟩,prop k⟩

end OnlineReachabilityPreservers.Detour.Dune

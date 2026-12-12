import OnlineReachabilityPreservers.LedgerCount

/-! One forbidden start per reserve label suffices. Any surviving
label through the start has a second intersection with the first row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Summit
open Finset Ledger Fork
local notation "Before" => SourceAudit.BeforeIn
variable {n p h S : ℕ} {rows : Fin p → List (Fin n)} {i : Fin p} {x y : Fin n}
  {a : List (Fin p)}

theorem select (free : BridgeFree (Before rows) (h+5)) (i : Fin p)
    (B : Finset (Fin p)) (off : i ∉ B) (small : B.card ≤ h)
    (g : Fin S ↪ Fin n) (on : ∀ t, g t ∈ rows i) :
    ∃ f : Fin (S-h) ↪ Fin S, ∀ t, (B.filter fun j => g (f t) ∈ rows j).card ≤ 2 := by
  classical
  let F (j : Fin p) := univ.filter fun t => g t ∈ rows j ∧ Single rows i j (g t)
  have one (j) (_ : j ∈ B) : (F j).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    exact g.injective (((mem_filter.mp hu).2.2).2 (on v) (mem_filter.mp hv).2.1).symm
  let G := (univ : Finset (Fin S)) \ B.biUnion F
  have size : S-h ≤ G.card := by
    have bound := card_biUnion_le_card_mul B F 1 one
    have big : (univ : Finset (Fin S)).card ≤ G.card + (B.biUnion F).card :=
      card_le_card_sdiff_add_card
    rw [card_univ,Fintype.card_fin] at big
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (S-h)) (β := ↥G)
    (by simpa using size)
  refine ⟨f.trans (Function.Embedding.subtype _),fun t => ?_⟩
  let k := (f t).val
  have avoid : k ∉ B.biUnion F := (mem_sdiff.mp (f t).property).2
  obtain ⟨E,fewE,cover⟩ := Ledger.few free i (on k)
  have own : i ∈ E := by
    by_contra e
    exact (cover _ (on k) e).1 rfl
  have sub : (B.filter fun j => g k ∈ rows j) ⊆ E.erase i := by
    intro j m
    obtain ⟨mj,hit⟩ := mem_filter.mp m
    refine mem_erase.mpr ⟨fun eq => off (eq ▸ mj),?_⟩
    by_contra e
    exact avoid (mem_biUnion.mpr ⟨j,mj,mem_filter.mpr ⟨mem_univ _,hit,cover j hit e⟩⟩)
  apply (card_le_card sub).trans
  rw [card_erase_of_mem own]
  omega

theorem openings (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) (h+5))
    (step : Before rows i x y) (ret : Route rows y x a) (nd : a.Nodup) (off : i ∉ a)
    (short : a.length ≤ h) (far : (rows i).idxOf x + S ≤ (rows i).idxOf y) :
    ∃ g : Fin (S-h) ↪ Fin n, ∀ k,
      (a.toFinset.filter fun j => g k ∈ rows j).card ≤ 2 ∧
      ∀ f : Fin p → Fin 2, f i = 1 → (∀ j ∈ a, f j = 0) → Locked (view rows f) i (g k) y := by
  obtain ⟨g,locked⟩ := starts ss free step ret nd off short far
  let f : Fin p → Fin 2 := fun j => if j ∈ a then 0 else 1
  have on (t) : g t ∈ rows i :=
    (part rows f i).subset (locked t f (by simp [f,off]) (by intro j m; simp [f,m])).1.1
  obtain ⟨u,good⟩ := select free i a.toFinset (by simpa using off)
    ((List.toFinset_card_le _).trans short) g on
  exact ⟨u.trans g,fun t => ⟨good t,locked _⟩⟩

end OnlineReachabilityPreservers.Detour.Summit

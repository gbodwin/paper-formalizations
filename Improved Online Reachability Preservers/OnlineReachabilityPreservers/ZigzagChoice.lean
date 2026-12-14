import OnlineReachabilityPreservers.ZigzagLabels

/-! For each terminal use earlier rows whose forward steps miss
the chosen auxiliary vertices. A single additional exception suffices
for the original start. No intersection hypothesis is needed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.DescendingReturn
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows : Fin p → List (Fin n)}
  {i : Fin p} {x y : Fin n}

def Supply (rows : Fin p → List (Fin n)) (h D L : ℕ) (i : Fin p) (y : Fin n) :=
  ∃ g : Fin (D+2*h+1) ↪ Fin p, ∀ d, g d < i ∧ y ∈ rows (g d) ∧ Arc.Clear rows (g d) i y ∧
    ∃ f : Fin L ↪ Fin n, ∀ b, Before rows (g d) y (f b) ∧
      D+1+h+1 ≤ (Harbor.pool rows (f b) (g d)).card

theorem choose (ok : HalfBridgeFree (Before rows) 6)
    (step : Before rows i x y) (many : Supply rows h D L i y)
    (B : Finset (Fin p)) (S : Finset (Fin n)) (small : B.card ≤ h) (low : S.card ≤ h) :
    ∃ j : Fin D ↪ Fin p, ∀ d, j d ∉ B ∧ j d < i ∧ Arc.Clear rows (j d) i y ∧ x ∉ rows (j d) ∧
      ∃ f : Fin L ↪ Fin n, ∀ b, f b ∉ S ∧ Before rows (j d) y (f b) ∧
        D+1+h+1 ≤ (Harbor.pool rows (f b) (j d)).card := by
  classical
  obtain ⟨g,good⟩ := many
  let skip := univ.filter fun d => g d ∈ B
  let bad (v) := univ.filter fun d => Before rows (g d) y v
  let set := skip ∪ (insert x S).biUnion bad
  have few : skip.card ≤ h :=
    (card_le_card_of_injOn (s := skip) g (fun _ m => (mem_filter.mp m).2) g.injective.injOn).trans small
  have one (v) : (bad v).card ≤ 1 := by
    apply card_le_one.mpr
    intro d hd e he
    exact g.injective (Classical.byContradiction fun ne =>
      no_parallel_list_steps ok (by decide) ne (mem_filter.mp hd).2 (mem_filter.mp he).2)
  have cost : ((insert x S).biUnion bad).card ≤ h+1 :=
    card_biUnion_le.trans ((sum_le_sum fun v _ => one v).trans
      (by simpa using (card_insert_le x S).trans (Nat.succ_le_succ low)))
  have bound : set.card ≤ 2*h+1 := (card_union_le ..).trans (by omega)
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥(univ \ set)) (by
      rw [Fintype.card_fin,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega)
  refine ⟨(r.trans (Function.Embedding.subtype _)).trans g,fun d => ?_⟩
  let e := (r d).val
  have off : e ∉ set := (mem_sdiff.mp (r d).property).2
  have avoid {v} (m : v ∈ insert x S) (a : Before rows (g e) y v) : False :=
    off (mem_union_right _ (mem_biUnion.mpr ⟨v,m,mem_filter.mpr ⟨mem_univ _,a⟩⟩))
  obtain ⟨lt,on,clear,f,use⟩ := good e
  refine ⟨fun mem => off (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,mem⟩)),lt,clear,?_,f,
    fun b => ⟨fun m => avoid (mem_insert_of_mem m) (use b).1,use b⟩⟩
  intro hit
  rcases listBefore_total (paths := rows) (i := g e) hit on (listBefore_ne step) with a|a
  · exact no_parallel_list_steps ok (by decide) lt.ne a step
  exact avoid (mem_insert_self ..) a

end OnlineReachabilityPreservers.DescendingReturn

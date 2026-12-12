import OnlineReachabilityPreservers.HarborClip

/-! For each reserved landing, a later path can hit that landing from the
middle vertex in at most one way. Only one external path can also contain
the middle vertex. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Twin
open Finset Harbor
local notation "Before" => SourceAudit.BeforeIn
variable {p D h L : ℕ} {V : Type*} [LinearOrder V] {rows : Fin p → List V} {i j : Fin p} {y z : V}

private theorem omit_bad {n : ℕ} (B : Finset (Fin n)) (fit : D+B.card ≤ n) :
    ∃ k : Fin D ↪ Fin n, ∀ d, k d ∉ B := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := ↥(univ \ B : Finset (Fin n))) (by
      rw [Fintype.card_fin,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      omega)
  exact ⟨f.trans (Function.Embedding.subtype _),fun d => (mem_sdiff.mp (f d).property).2⟩

theorem choices (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (big : D+h+h+1 ≤ (Arc.later rows (L+h) i y).card) (B : Finset (Fin p)) (cost : B.card ≤ h)
    (S : Finset V) (low : S.card ≤ h) :
    ∃ k : Fin D ↪ Fin p, ∀ d, k d ∉ B ∧ i < k d ∧ Arc.Clear rows i (k d) y ∧
      (∀ v, Before rows (k d) y v → v ∉ S) ∧
      ∃ u : Fin L ↪ V, ∀ l, u l ∉ S ∧ Before rows (k d) y (u l) := by
  classical
  obtain ⟨g,good⟩ := Beacon.choose ss free big B cost S low
  let bad (v : V) := univ.filter fun d => Before rows (g d) y v
  have one (v) : (bad v).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact g.injective (Classical.byContradiction fun ne => no_parallel_list_steps free (by decide) ne
      (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  have bound : (S.biUnion bad).card ≤ h :=
    card_biUnion_le.trans ((sum_le_sum fun v _ => one v).trans (by simpa using low))
  obtain ⟨e,out⟩ := omit_bad (S.biUnion bad) (Nat.add_le_add_left bound D)
  refine ⟨e.trans g,fun d => ⟨(good (e d)).1,(good (e d)).2.1,(good (e d)).2.2.1,
    fun v step m => out d (mem_biUnion.mpr ⟨v,m,mem_filter.mpr ⟨mem_univ _,step⟩⟩),
    (good (e d)).2.2.2⟩⟩

theorem external (free : HalfBridgeFree (Before rows) 6) (step : Before rows j y z)
    (big : D+1+h+1 ≤ (pool rows z j).card) (i : Fin p) (B : Finset (Fin p)) (small : B.card ≤ h) :
    ∃ e : Fin D ↪ Fin p, ∀ d, e d ∉ B ∧ e d ≠ i ∧ z ∈ rows (e d) ∧
      e d < j ∧ Arc.Clear rows (e d) j z ∧ y ∉ rows (e d) := by
  classical
  obtain ⟨g,good⟩ := Harbor.external big i B small
  let A := univ.filter fun d => y ∈ rows (g d)
  have backward (d) (m : d ∈ A) : Before rows (g d) z y := by
    rcases listBefore_total (paths := rows) (good d).2.2.1 (mem_filter.mp m).2
      (listBefore_ne step).symm with f|f
    · exact f
    exact (no_parallel_list_steps free (by decide) (good d).2.2.2.1.ne f step).elim
  have one : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact g.injective (Classical.byContradiction fun ne => no_parallel_list_steps free (by decide) ne
      (backward a ha) (backward b hb))
  obtain ⟨e,out⟩ := omit_bad A (Nat.add_le_add_left one D)
  refine ⟨e.trans g,fun d => ?_⟩
  obtain ⟨off,ne,on,lt,clear⟩ := good (e d)
  exact ⟨off,ne,on,lt,clear,fun m => out d (mem_filter.mpr ⟨mem_univ _,m⟩)⟩

end OnlineReachabilityPreservers.Detour.Twin

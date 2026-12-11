import OnlineReachabilityPreservers.HalfSixShiftedReflectionCycleIntervals

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical

/-- Constraints on differences of vertex potentials can be glued
across a common support of at most one vertex. -/
theorem exists_phasePotential_sup_of_subsingleton_support_inter
    {V A : Type*} [AddCommGroup A] (G H : SimpleGraph V)
    (allowed : V → V → A → Prop) (meet : (G.support ∩ H.support).Subsingleton)
    (left : ∃ a : V → A, ∀ u v, G.Adj u v → allowed u v (a v - a u))
    (right : ∃ b : V → A, ∀ u v, H.Adj u v → allowed u v (b v - b u)) :
    ∃ c : V → A, ∀ u v, (G ⊔ H).Adj u v → allowed u v (c v - c u) := by
  classical
  obtain ⟨a, left⟩ := left
  obtain ⟨b, right⟩ := right
  have translation : ∃ shift : A, ∀ x ∈ G.support ∩ H.support, a x = b x + shift := by
    by_cases overlap : (G.support ∩ H.support).Nonempty
    · obtain ⟨root, present⟩ := overlap
      refine ⟨a root - b root, fun x hit => ?_⟩
      rw [meet hit present]
      abel
    · exact ⟨0, fun x hit => (overlap ⟨x, hit⟩).elim⟩
  obtain ⟨shift, onOverlap⟩ := translation
  let c (x : V) := if x ∈ G.support then a x else b x + shift
  have onG {x : V} (hit : x ∈ G.support) : c x = a x := by simp [c, hit]
  have onH {x : V} (hit : x ∈ H.support) : c x = b x + shift := by
    by_cases h : x ∈ G.support
    · exact (onG h).trans (onOverlap x ⟨h, hit⟩)
    · simp [c, h]
  refine ⟨c, fun u v edge => ?_⟩
  rcases edge with inG | inH
  · rw [onG ⟨u, inG.symm⟩, onG ⟨v, inG⟩]
    exact left u v inG
  · rw [onH ⟨u, inH.symm⟩, onH ⟨v, inH⟩]
    have cancel : b v + shift - (b u + shift) = b v - b u := by abel
    rw [cancel]
    exact right u v inH

/-- An ordered collection of pieces can solve local difference
constraints independently when each new piece meets the earlier
union at at most one nonisolated vertex. -/
theorem exists_phasePotential_of_ordered_graph_pieces
    {V A : Type*} [AddCommGroup A] (pieces : ℕ → SimpleGraph V) (count : ℕ)
    (allowed : V → V → A → Prop)
    (meet : ∀ t < count, (((range t).sup pieces).support ∩ (pieces t).support).Subsingleton)
    (localSolution : ∀ t < count, ∃ a : V → A,
      ∀ u v, (pieces t).Adj u v → allowed u v (a v - a u)) :
    ∃ c : V → A, ∀ u v, ((range count).sup pieces).Adj u v → allowed u v (c v - c u) := by
  induction count with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    simp
  | succ count ih =>
    rw [range_add_one, sup_insert]
    rw [sup_comm]
    exact exists_phasePotential_sup_of_subsingleton_support_inter _ _ allowed
      (meet count (Nat.lt_succ_self count))
      (ih (fun t hit => meet t (Nat.lt_succ_of_lt hit)) (fun t hit => localSolution t (Nat.lt_succ_of_lt hit)))
      (localSolution count (Nat.lt_succ_self count))

/-- Local constraints on modular sums of signed cut origins can
be solved independently on one-vertex attachments. -/
theorem exists_phaseOrigins_of_ordered_graph_pieces {V : Type*} {L : ℕ}
    (positive : 0 < L) (pieces : ℕ → SimpleGraph V) (count : ℕ) (sign : V → Bool)
    (allowed : V → V → ZMod L → Prop)
    (meet : ∀ t < count, (((range t).sup pieces).support ∩ (pieces t).support).Subsingleton)
    (different : ∀ u v, ((range count).sup pieces).Adj u v → sign u ≠ sign v)
    (localSolution : ∀ t < count, ∃ origin : V → Fin L,
      ∀ u v, (pieces t).Adj u v → allowed u v ((↑(origin u).val : ZMod L) + ↑(origin v).val)) :
    ∃ origin : V → Fin L, ∀ u v, ((range count).sup pieces).Adj u v →
      allowed u v ((↑(origin u).val : ZMod L) + ↑(origin v).val) := by
  let : NeZero L := ⟨positive.ne'⟩
  let relation (u v : V) (delta : ZMod L) := allowed u v (phaseSignedValue (sign v) delta)
  have signed u v (apart : sign u ≠ sign v) (a b : ZMod L) :
      phaseSignedValue (sign v) (phaseSignedValue (sign v) b - phaseSignedValue (sign u) a) = a + b := by
    cases su : sign u <;> cases sv : sign v <;> simp [su, sv, phaseSignedValue] at apart ⊢
    all_goals abel
  have localDifference t (hit : t < count) : ∃ a : V → ZMod L,
      ∀ u v, (pieces t).Adj u v → relation u v (a v - a u) := by
    obtain ⟨origin, rule⟩ := localSolution t hit
    refine ⟨fun u => phaseSignedValue (sign u) (↑(origin u).val : ZMod L), fun u v edge => ?_⟩
    have included : pieces t ≤ (range count).sup pieces := le_sup (mem_range.mpr hit)
    unfold relation
    rw [signed u v (different u v (included edge))]
    exact rule u v edge
  obtain ⟨potential, rules⟩ := exists_phasePotential_of_ordered_graph_pieces pieces count relation meet localDifference
  let label (u : V) := phaseSignedValue (sign u) (potential u)
  refine ⟨fun u => ⟨(label u).val, (label u).val_lt⟩, fun u v edge => ?_⟩
  simp only [ZMod.natCast_zmod_val]
  have twice (x : V) : phaseSignedValue (sign x) (label x) = potential x := by
    cases sx : sign x <;> simp [label, sx, phaseSignedValue]
  have result := signed u v (different u v edge) (label u) (label v)
  rw [twice u, twice v] at result
  rw [← result]
  exact rules u v edge

/-- Solve one embedded cycle independently. Rows outside the cycle
can be assigned arbitrary origins. -/
theorem exists_phaseOrigins_of_embedded_cycle_intervals {V : Type*} {L m : ℕ}
    (positive : 0 < L) (embed : Fin (m+1) ↪ V) (sign : V → Bool)
    (different : ∀ i, sign (embed i) ≠ sign (embed (i+1)))
    (lower upper : Fin (m+1) → ℕ) (valid : ∀ i, lower i ≤ upper i)
    (compatible : let a := ∑ i, (phaseCycleCenterInterval (sign (embed (i+1))) (lower i) (upper i)).1
      let b := ∑ i, (phaseCycleCenterInterval (sign (embed (i+1))) (lower i) (upper i)).2
      a + (-a) % (L : ℤ) ≤ b) :
    ∃ origin : V → Fin L, ∃ center : Fin (m+1) → ℕ,
      ∀ i, lower i ≤ center i ∧ center i ≤ upper i ∧
        (↑(origin (embed i)).val : ZMod L) + ↑(origin (embed (i+1))).val =
          -((center i : ZMod L) + 1) := by
  have Lpos : (0 : ℤ) < L := by exact_mod_cast positive
  obtain ⟨offset, center, rule⟩ := (exists_phaseOrigins_cycle_centers_iff_interval
    positive (fun i => sign (embed i)) different lower upper valid).mpr
      ((exists_int_multiple_in_interval_iff Lpos).mpr compatible)
  classical
  let origin (v : V) := if witness : ∃ i, embed i = v then offset witness.choose else ⟨0, positive⟩
  have pullback (i : Fin (m+1)) : origin (embed i) = offset i := by
    have witness : ∃ j, embed j = embed i := ⟨i, rfl⟩
    have equal : witness.choose = i := embed.injective witness.choose_spec
    change (if found : ∃ j, embed j = embed i then offset found.choose else ⟨0, positive⟩) = offset i
    rw [dite_eq_left witness, equal]
  exact ⟨origin, center, fun i => by simpa only [pullback] using rule i⟩

local notation "Before" => SourceAudit.BeforeIn

/-- Separate origin choices on one-vertex attachments suffice for
the selected-graph cleaning bound when the same signs and tolerance
apply throughout. -/
theorem regularization_list_output_average_half_six_of_ordered_graph_pieces
    {n p r L D retention : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (half : HalfBridgeFree (Before rows) 6) (positive : 0 < L)
    (pieces : ℕ → SimpleGraph (Fin r)) (count : ℕ) (T span : ℕ) (sign : Fin r → Bool)
    (meet : ∀ t < count, (((range t).sup pieces).support ∩ (pieces t).support).Subsingleton)
    (different : ∀ u v, ((range count).sup pieces).Adj u v → sign u ≠ sign v)
    (localSolution : ∀ t < count, ∃ origin : Fin r → Fin L,
      ∀ i j, (pieces t).Adj i j → ∃ center : ℕ,
        (↑(origin i).val : ZMod L) + ↑(origin j).val = -((center : ZMod L) + 1) ∧
        ∀ x, x ∈ rows i → x ∈ rows j →
          center ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
            (rows i).idxOf x + (rows j).idxOf x ≤ center + T)
    (rowSupport : 3 * (univ.filter fun i => rows i ≠ []).card ≤ p)
    (mass : 3 * (∑ i, (rows i).length) ≤ L * p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let E := halfSixSelectedGraphRepairDebit rows ((range count).sup pieces) L T span
      let C := ((D - 1) / 4) * n + ((L - 1) / 4) * p
      (M : ℚ) + (retention : ℚ) * ((E : ℚ) / L + (C : ℚ)) ≤ (retention * M : ℕ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  let allowed (i j : Fin r) (value : ZMod L) := ∃ center : ℕ,
    value = -((center : ZMod L) + 1) ∧ ∀ x, x ∈ rows i → x ∈ rows j →
      center ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
        (rows i).idxOf x + (rows j).idxOf x ≤ center + T
  obtain ⟨origin, rules⟩ := exists_phaseOrigins_of_ordered_graph_pieces
    positive pieces count sign allowed meet different localSolution
  classical
  let center (i j : Fin r) := if edge : ((range count).sup pieces).Adj i j then
    (rules i j edge).choose else 0
  have rule i j (edge : ((range count).sup pieces).Adj i j) :
      (↑(origin i).val : ZMod L) + ↑(origin j).val = -((center i j : ZMod L) + 1) ∧
      ∀ x, x ∈ rows i → x ∈ rows j →
        center i j ≤ (rows i).idxOf x + (rows j).idxOf x + T ∧
          (rows i).idxOf x + (rows j).idxOf x ≤ center i j + T := by
    simpa [center, edge] using (rules i j edge).choose_spec
  have closed := (exists_phaseLabels_with_edge_sums_iff ((range count).sup pieces) sign
    (fun i j => -((center i j : ZMod L) + 1)) different).mp
      ⟨fun i => (↑(origin i).val : ZMod L), fun i j edge => (rule i j edge).1⟩
  exact regularization_list_output_average_half_six_of_selected_graph_debit rows simple half positive
    ((range count).sup pieces) T span sign center different (fun i j edge => (rule i j edge).2)
    closed rowSupport mass degree debit

end OnlineReachabilityPreservers

import OnlineReachabilityPreservers.YewOutput

/-! Failure at the starting averages forces a large packing for every choice of rotations, with simultaneous local bounds. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Yew
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

def Realized (t : Corner rows) : Prop :=
  ∃ c : DirectedRowTriangle rows, Needed c ∧ ∃ l, readAt c l = t

theorem obstruction {core : Fin p → List (Fin n)} {B : ℕ}
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (sub : ∀ i, (core i).Sublist (rows i)) (one : Unique core)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (paid : Fits rows core B)
    (fail : let M := ∑ i, (rows i).length
      ¬ ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
        M ≤ 288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        frozenListCaps n p M clean)
    {P : Corner core → Prop} (sel : Targets P) :
    ∃ f : Fin (B+1) → Corner core, Packed f ∧ (∀ a, P (f a) ∧ Realized (f a)) ∧
      ∀ (R : Region core) (s : Finset (Fin (B+1))), (∀ a ∈ s, R.has (f a)) →
        (switches f s).card ≤ (holes R).card ∧
        s.card^2 ≤ R.middle.card * ((holes R).card + s.card) := by
  have ok : HalfBridgeFree (Before core) 6 :=
    localOrderAdmissible_of_sublist (half := true) (k := 6) ss sub free
  have five : HalfBridgeFree (Before core) 5 := fun {_} h => ok (by omega)
  let Q (t : Corner core) := P t ∧ Realized t
  have pick : Targets Q := by
    intro c risk
    obtain ⟨l,a⟩ := sel c risk
    exact ⟨l,a,c,risk,l,rfl⟩
  have fresh (E : Finset (Fin p × Fin n)) (small : E.card ≤ 6*B) :
      ∃ t, Q t ∧ Disjoint (marks t) E := by
    by_contra miss
    have hit := pick.hit (E := E) (fun t v dis => miss ⟨t,v,dis⟩)
    have nd (i) := (sub i).nodup (ss i)
    have safe := (halfSixIntervalTriangleIncidenceCover_iff_erase core nd E).mp hit
    have part := erasePieceIncidences_sublist core E
    have loss := erasePieceIncidences_mass_add_loss nd univ E
    have size := (card_le_card (inter_subset_right (s₁ := pieceIncidences core univ))).trans small
    unfold Fits at paid
    exact fail (regularization_list_frozen_half_six_of_interval_repair_support
      rows (erasePieceIncidences core E) ss free (fun i => (part i).trans (sub i))
      (fun {i j _ _} ij a b c d => one ij ((part i).subset a) ((part j).subset b)
        ((part i).subset c) ((part j).subset d)) safe hn hp dense long (Or.inl (by omega)))
  obtain ⟨f,v,h⟩ := Detour.greedy_rows (r := B) 6 marks Q (fun t _ => six t) fresh (B+1) le_rfl
  have packed : Packed f := h
  exact ⟨f,h,v,fun R s a => ⟨packed.inject one five R s a,packed.square one five R s a⟩⟩

end OnlineReachabilityPreservers.Yew

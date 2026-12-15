import OnlineReachabilityPreservers.ZinniaCleaning

/-! A failure requires packed cycles whose six incidences all avoid high loads, even from unrelated triangles. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Zinnia
open Finset HalfCrossing Yew
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

theorem obstruction {core : Fin p → List (Fin n)} {A B D : ℕ} {w : Weight n}
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (sub : ∀ i, (core i).Sublist (rows i)) (one : Unique core)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (paid : Affordable rows core (A+6*B))
    (price : bill core w < D*(A+1))
    (fail : let M := ∑ i, (rows i).length
      ¬ ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
        M ≤ 288*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        frozenListCaps n p M clean)
    {P : Corner core → Prop} (sel : Targets P) :
    ∃ f : Fin (B+1) → Corner core, Packed f ∧ (∀ a, P (f a) ∧ Realized (f a) ∧ Cold w D (f a)) ∧
      ∀ (R : Region core) (s : Finset (Fin (B+1))), (∀ a ∈ s, R.has (f a)) →
        (switches f s).card ≤ (holes R).card ∧
        s.card^2 ≤ R.middle.card * ((holes R).card + s.card) := by
  have ok : HalfBridgeFree (Before core) 6 :=
    localOrderAdmissible_of_sublist (half := true) (k := 6) ss sub free
  have low := cheap one ok price
  have short := five ok
  let Q (t : Corner core) := P t ∧ Realized t
  have pick : Targets Q := by
    intro c risk
    obtain ⟨l,a⟩ := sel c risk
    exact ⟨l,a,c,risk,l,rfl⟩
  have fresh (E : Finset (Fin p × Fin n)) (small : E.card ≤ 6*B) :
      ∃ t, (Q t ∧ Cold w D t) ∧ Disjoint (Yew.marks t) E := by
    by_contra miss
    let F := heavy core w D ∪ E
    have bound : F.card ≤ A+6*B := (card_union_le ..).trans (Nat.add_le_add low small)
    have hit := pick.hit (E := F) (fun t v dis => by
      obtain ⟨first,second⟩ := disjoint_union_right.mp dis
      exact miss ⟨t,⟨v,first⟩,second⟩)
    have nd (i) := (sub i).nodup (ss i)
    have safe := (halfSixIntervalTriangleIncidenceCover_iff_erase core nd F).mp hit
    have part := erasePieceIncidences_sublist core F
    have loss := erasePieceIncidences_mass_add_loss nd univ F
    have size := (card_le_card (inter_subset_right (s₁ := pieceIncidences core univ))).trans bound
    unfold Affordable at paid
    exact fail (regularization_list_frozen_half_six_of_interval_repair_support
      rows (erasePieceIncidences core F) ss free (fun i => (part i).trans (sub i))
      (fun {i j _ _} ij a b c d => one ij ((part i).subset a) ((part j).subset b)
        ((part i).subset c) ((part j).subset d)) safe hn hp dense long (Or.inl (by omega)))
  obtain ⟨f,v,hf⟩ := Detour.greedy_rows (r := B) 6 Yew.marks
    (fun t => Q t ∧ Cold w D t) (fun t _ => six t) fresh (B+1) le_rfl
  have packed : Packed f := hf
  exact ⟨f,hf,fun a => ⟨(v a).1.1,(v a).1.2,(v a).2⟩,
    fun R s a => ⟨packed.inject one short R s a,packed.square one short R s a⟩⟩

theorem Cold.small {D : ℕ} {t : Corner rows}
    (h : Cold (fun _ => 1) D t)
    (ss : ∀ i, (rows i).Nodup) (one : Unique rows) (free : HalfBridgeFree (Before rows) 6)
    (r : Corner rows) (hit : (r.i,r.y) ∈ Yew.marks t) :
    area r < D := by
  by_contra! big
  have le := big.trans (rectangle r (ss _) one free (fun _ => 1)
    (fun _ _ => by decide))
  exact disjoint_left.mp h hit (mem_filter.mpr ⟨mem_univ _,le⟩)

end OnlineReachabilityPreservers.Zinnia

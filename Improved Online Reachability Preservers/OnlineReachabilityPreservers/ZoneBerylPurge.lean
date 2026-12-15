import OnlineReachabilityPreservers.ZoneBerylCount

/-! Quantitative greedy cycle removal at the original cutoff with arbitrary integer width parameters. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open Crest Arc

theorem size (ss : ∀ i, (rows i).Nodup) {S : Finset (Cell n p)}
    (sub : S ⊆ pieceIncidences rows univ) :
    (∑ i, (view rows S i).length) = S.card := by
  rw [by_fibers S]
  apply sum_congr rfl
  intro j _
  have same : (view rows S j).toFinset = fiber S j := by
    ext x
    rw [List.mem_toFinset,member,fiber_mem]
    exact ⟨And.right,fun hx => ⟨(mem_pieceIncidences.mp (sub hx)).2,hx⟩⟩
  rw [← List.toFinset_card_of_nodup ((view_sub rows S j).nodup (ss j)),same]

theorem purge (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) (h+3))
    (D L : ℕ) :
    ∃ core B, Core rows core h ∧ B*D*L ≤ n*n ∧
      (∑ i, (rows i).length) ≤ (∑ i, (core i).length) + (p*L+n*D) + B := by
  obtain ⟨A,sub,pay,fit⟩ := window rows D L
  obtain ⟨S,inside,c,drop⟩ := greedy ss h A
  have ok (i u) (on : u ∈ view rows S i) : i ∈ wide rows L u :=
    (fit (i,u) (inside (member.mp on).2)).1
  refine ⟨_,_,c,count c free ok _ (fun t m => fit t (mem_sdiff.mp m).1) drop,?_⟩
  rw [size ss (inside.trans sub)]
  rw [pieceIncidences_card ss univ] at pay
  have := card_sdiff_add_card_eq_card inside
  omega

end OnlineReachabilityPreservers.Detour.Beryl

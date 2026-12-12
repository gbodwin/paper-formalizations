import OnlineReachabilityPreservers.PeelShare
import OnlineReachabilityPreservers.SplitBridgeFamily

/-! Project both coordinates of an incidence back through the two splits. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Peel
open Finset IncidenceSample
local notation "Before" => SourceAudit.BeforeIn
open scoped Sigma.Lex
variable {n p : ℕ} {rows : Fin p → List (Fin n)} {half : Bool} {k : ℕ}
  {D L : ℕ}

def fixedCell (rows : Fin p → List (Fin n)) (D L : ℕ)
    (t : ListBlockIndex (splitListVertices rows D) L ×
      ListVertexBlockIndex rows D) := (t.1.fst,t.2.fst)

theorem fixedCell_mem {i x} (hx : x ∈ listRegularizedPaths rows D L i) :
    x.fst ∈ rows i.fst := by
  have first : x ∈ splitListVertices rows D i.fst :=
    (List.mem_filter.mp hx).1
  rw [← splitListVertices_project rows D i.fst]
  exact List.mem_map_of_mem first

theorem fixedCell_one (simple : ∀ i, (rows i).Nodup) :
    let paths := listRegularizedPaths rows D L
    ∀ i x j y, x ∈ paths i → y ∈ paths j →
      fixedCell rows D L (i,x) = fixedCell rows D L (j,y) → (i,x) = (j,y) := by
  intro paths i x j y hx hy same
  have parent : i.fst = j.fst := congrArg Prod.fst same
  have label : x.fst = y.fst := congrArg Prod.snd same
  let copied := splitListVertices rows D
  have left : x ∈ copied i.fst := (List.mem_filter.mp hx).1
  have right : y ∈ copied j.fst := (List.mem_filter.mp hy).1
  rw [← parent] at right
  have nodup : ((copied i.fst).map (fun v => v.fst)).Nodup := by
    unfold copied
    rw [splitListVertices_project]
    exact simple i.fst
  obtain rfl := List.inj_on_of_nodup_map nodup left right label
  have : i=j := by
    by_contra ne
    exact splitListPaths_disjoint (paths := copied) (width := L) ne parent hx hy
  rw [this]

noncomputable def fixedSets (half : Bool) (k : ℕ) (rows : Fin p → List (Fin n)) (D L : ℕ) :
    Finset (Finset (Fin p × Fin n)) := by
  classical
  exact univ.filter fun e => ∃ (kept : Fin p → List (Fin n)),
    (∀ i, (kept i).Sublist (rows i)) ∧
    4*(∑ i, (rows i).length) ≤ 7*∑ i, (kept i).length ∧
    ∃ d : ℕ, d+2 ≤ k ∧
      ∃ b : Bridge (Before (listRegularizedPaths kept D L)) d,
        (half = true → b.arc (Fin.last d) < b.river) ∧
        e = footprint b (fixedCell kept D L)

theorem fixedSets_size (simple : ∀ i, (rows i).Nodup)
    {e} (he : e ∈ fixedSets half k rows D L) :
    ∃ m, 2 ≤ m ∧ m ≤ k ∧ e.card = 2*m := by
  classical
  obtain ⟨kept,sub,_,d,limit,b,_,rfl⟩ := (mem_filter.mp he).2
  exact ⟨d+2,by omega,limit,footprint_card b _ (fixedCell_one (fun i => (sub i).nodup (simple i)))⟩


theorem fixedSets_hit {kept : Fin p → List (Fin n)}
    (sub : ∀ i, (kept i).Sublist (rows i))
    (gain : 4*(∑ i, (rows i).length) ≤ 7*∑ i, (kept i).length)
    (hit : ∀ e ∈ fixedSets half k rows D L, ¬ e ⊆ pieceIncidences kept univ) :
    localOrderAdmissible half k (listRegularizedPaths kept D L) := by
  classical
  let pieces := listRegularizedPaths kept D L
  have no {d : ℕ} (limit : d+2 ≤ k) (b : Bridge (Before pieces) d)
      (early : half = true → b.arc (Fin.last d) < b.river) : False := by
    apply hit (footprint b (fixedCell kept D L))
      (mem_filter.mpr ⟨mem_univ _,kept,sub,gain,d,limit,b,early,rfl⟩)
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact mem_pieceIncidences.mpr ⟨mem_univ _,fixedCell_mem (rows := kept)
      (D := D) (L := L) (corner_mem b i)⟩
  cases half
  · exact fun {_} limit => ⟨fun b => no limit b (by simp)⟩
  exact fun {_} limit b early => no limit b (fun _ => early)

end OnlineReachabilityPreservers.Peel

import Spanning.ListProbe

namespace Spanning.Explicit
open Finset
variable {r p : ℕ} {t s : Tile r}

noncomputable def color (v : Vertex (4*r)) := (lab r v).1

theorem crosses (t : Tile r) : ∃ x y, Reach (board (some t)).graph x y ∧ color x ≠ color y := by
  let x := (lab r).symm (false,false,t.1)
  let y := (lab r).symm (true,true,t.2)
  have a : y ∈ row (some t) x := by
    rw [member]
    simp [x,y,next,slot]
  have b : key x y ∈ (board (some t)).graph := ((board (some t)).exactList x y).mp a
  refine ⟨x,y,?_,by simp [color,x,y]⟩
  rcases le_total x y with h|h
  · exact Reach.edge (by simpa [key,min_eq_left h,max_eq_right h] using b)
  · exact Reach.symm (Reach.edge (by simpa [key,min_eq_right h,max_eq_left h] using b))

theorem identify {e : Vertex (4*r) × Vertex (4*r)} (h : e ∈ (board (some t)).graph)
    (ne : color e.1 ≠ color e.2) : t = slot (lab r e.1) (lab r e.2).2.2 := by
  have u := (member (some t) e.1 e.2).mp (mem_filter.mp h).2.2
  by_contra a
  have b := congrArg Prod.fst u
  simp [next,a] at b
  exact ne b.symm

theorem unique_tile {H : Graph (Vertex (4*r))}
    (h : Spans (board (some t)).graph H) (g : Spans (board (some s)).graph H) : t = s := by
  obtain ⟨x,y,a,b⟩ := crosses t
  obtain ⟨e,he⟩ := must_cross ((h.2 x y).mp a) b
  obtain ⟨m,k⟩ := mem_filter.mp he
  exact (identify (h.1 m) k).trans (identify (g.1 m) k).symm

abbrev Printer (r p : ℕ) := Tree (4*r) (Graph (Vertex (4*r))) p
def succeeds (T : Printer r p) (I : Input (4*r)) := Spans I.graph (T.run I).1

open Classical in
theorem per_seed (T : Printer r p) :
    (univ.filter fun t : Tile r => succeeds T (board (some t))).card ≤ p+1 := by
  let A := univ.filter fun t : Tile r => Spans (board (some t)).graph (T.run (board none)).1
  have c : A.card ≤ 1 := card_le_one.mpr fun _ a _ b =>
    unique_tile (mem_filter.mp a).2 (mem_filter.mp b).2
  have sub : (univ.filter fun t : Tile r => succeeds T (board (some t))) ⊆ seen T ∪ A := by
    intro t ht
    by_cases e : t ∈ seen T
    · exact mem_union_left _ e
    have a := (mem_filter.mp ht).2
    unfold succeeds at a
    rw [frozen _ _ e] at a
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (few T) c))

end Spanning.Explicit

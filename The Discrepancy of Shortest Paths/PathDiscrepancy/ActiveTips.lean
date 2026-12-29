import PathDiscrepancy.PackingBound

/-! Restrict the tickets from the packing argument to vertices incident
to a live edge. Thus the estimate improves throughout the coloring. -/
namespace PathDiscrepancy.Packing
open Finset Ordered Edges
variable {V : Type*} [DecidableEq V] {p : List V} {t : ℕ}

def tips (A : Finset (Sym2 V)) := A.biUnion Sym2.toFinset

theorem tips_card (A : Finset (Sym2 V)) : (tips A).card ≤ 2*A.card := by
  calc
    _ ≤ ∑ e ∈ A, e.toFinset.card := card_biUnion_le
    _ ≤ ∑ _ ∈ A, 2 := sum_le_sum fun e _ => by rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

theorem skip (A : Finset (Sym2 V)) (x : V) (miss : x ∉ tips A) (p : List V) :
    active A (x::p) = active A p := by
  cases p with
  | nil => simp [active,Edges.row,edges,pairs]
  | cons y ys =>
    have off : key (x,y) ∉ A := fun h => miss
      (mem_biUnion.mpr ⟨_,h,by simp [key]⟩)
    ext e
    change e ∈ A ∩ (key (x,y)::edges (y::ys)).toFinset ↔ e ∈ A ∩ (edges (y::ys)).toFinset
    simp only [mem_inter,List.mem_toFinset,List.mem_cons]
    exact and_congr_right fun h => or_iff_right (fun eq => off (eq ▸ h))

theorem tip_fringe (A : Finset (Sym2 V)) (t : ℕ) (nd : p.Nodup) (sz : t ≤ (active A p).card) :
    ∃ F : Finset V, F ⊆ tips A ∩ p.toFinset ∧ F.card = t ∧ ∀ x ∈ F,
      ∃ q : List V, q <:+ p ∧ q.head? = some x ∧ (active A p).card ≤ (active A q).card + t := by
  induction p generalizing t with
  | nil =>
    have z : t = 0 := by simpa [active,Edges.row,edges,pairs] using sz
    exact ⟨∅,empty_subset _,z.symm,by simp⟩
  | cons x p ih =>
    have incl : tips A ∩ p.toFinset ⊆ tips A ∩ (x::p).toFinset := by
      rw [List.toFinset_cons]
      exact fun y h => mem_inter.mpr ⟨(mem_inter.mp h).1,mem_insert_of_mem (mem_inter.mp h).2⟩
    by_cases hx : x ∈ tips A
    · cases t with
      | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
      | succ t =>
        have plus := one_more A x p
        obtain ⟨F,sub,card,test⟩ := ih t nd.tail (by omega)
        have miss : x ∉ F := fun h => (List.nodup_cons.mp nd).1
          (List.mem_toFinset.mp (mem_inter.mp (sub h)).2)
        refine ⟨insert x F,insert_subset (mem_inter.mpr ⟨hx,by simp⟩) (sub.trans incl),
          by rw [card_insert_of_notMem miss,card],?_⟩
        intro y hy
        rcases mem_insert.mp hy with rfl|m
        · exact ⟨y::p,⟨[],rfl⟩,rfl,Nat.le_add_right _ _⟩
        obtain ⟨q,hq,head,b⟩ := test _ m
        exact ⟨q,hq.trans ⟨[x],rfl⟩,head,by omega⟩
    rw [skip A x hx] at sz ⊢
    obtain ⟨F,sub,card,test⟩ := ih t nd.tail sz
    refine ⟨F,sub.trans incl,card,fun y hy => ?_⟩
    obtain ⟨q,hq,head,b⟩ := test y hy
    exact ⟨q,hq.trans ⟨[x],rfl⟩,head,b⟩

end PathDiscrepancy.Packing

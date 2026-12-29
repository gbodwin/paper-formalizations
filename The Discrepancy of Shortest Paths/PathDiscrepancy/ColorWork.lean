import PathDiscrepancy.ScanWork

/-! Size of the edge universe and full passes over the block lists during
palette evaluation. Charge one test per block and one per element in a
complete membership, filtering, or phase pass, even on early return. -/
namespace PathDiscrepancy.Work
open Finset
variable {V : Type*} [DecidableEq V] {P C : Finset (List V)} {U Y : Finset V} {k : ℕ}

theorem edge_universe (sub : ∀ p ∈ P, p.toFinset ⊆ U)
    (R : Finset (Sym2 V)) (real : R ⊆ Edges.ground P) : R.card ≤ U.card^2 := by
  have inc : R ⊆ (U ×ˢ U).image Edges.key := by
    intro e he
    obtain ⟨p,hp,m⟩ := mem_biUnion.mp (real he)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    have a := uses_ends ((Edges.mem_row p z).mp (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)))
    exact mem_image.mpr ⟨z,mem_product.mpr ⟨sub _ hp (List.mem_toFinset.mpr a.1),
      sub _ hp (List.mem_toFinset.mpr a.2)⟩,rfl⟩
  exact (card_le_card inc).trans (card_image_le.trans (by rw [card_product,pow_two]))

def fullPass {A : Type*} (R : Finset A) (C : Finset (List V)) (work : List V → ℕ) :=
  ∑ _x ∈ R, ∑ b ∈ C, (1 + work b)

def edgePass (R : Finset (Sym2 V)) (b : List V) :=
  2 * (Edges.edges b).length + (retain R (Edges.edges b)).length

theorem full_pass_le {A : Type*} (R : Finset A) (work : List V → ℕ)
    (h : Cover P Y k C) (hc : Contiguous P)
    (w : ∀ b ∈ C, work b ≤ 3*b.length) :
    fullPass R C work ≤ R.card * (C.card + 3*Y.card) := by
  calc
    _ ≤ ∑ _x ∈ R, ∑ _b ∈ C, (1 + 3*k) := by
      refine sum_le_sum fun _ _ => sum_le_sum fun b hb => Nat.add_le_add_left ?_ _
      exact (w b hb).trans_eq (by rw [(h.lengths hc _ hb).2])
    _ = R.card * (C.card * (1 + 3*k)) := by simp
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      rw [Nat.mul_add,Nat.mul_one,mul_left_comm C.card]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h.count) _

theorem edge_pass_le (sub : ∀ p ∈ P, p.toFinset ⊆ U)
    (R : Finset (Sym2 V)) (real : R ⊆ Edges.ground P)
    (h : Cover P U k C) (hc : Contiguous P) :
    fullPass R C (edgePass R) ≤ U.card^2 * (C.card + 3*U.card) := by
  refine (full_pass_le R _ h hc ?_).trans (Nat.mul_le_mul_right _ (edge_universe sub R real))
  intro b _
  have a : (Edges.edges b).length ≤ b.length := by
    rw [Edges.edges,List.length_map]
    exact pairs_length _
  have l : (retain R (Edges.edges b)).length ≤ (Edges.edges b).length := List.length_filter_le _ _
  unfold edgePass
  omega

theorem vertex_pass_le (h : Cover P Y k C) (hc : Contiguous P) :
    fullPass Y C (fun b => 2*b.length) ≤ Y.card * (C.card + 3*Y.card) :=
  full_pass_le Y _ h hc (fun _ _ => by omega)

end PathDiscrepancy.Work

import Unlayered.Extensions
import Unlayered.Tolls

namespace Unlayered.Product.Config
open Grid SimpleGraph Finset
open scoped Classical
noncomputable section
variable (C : Config)

theorem trace_edges {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (k : ℕ) (he : ∀ j < k, G.Adj (f j) (f (j+1))) :
    ∃ p : G.Walk (f 0) (f k), p.length = k ∧
      p.edges.toFinset = (range k).image fun j => s(f j,f (j+1)) := by
  induction k with
  | zero => exact ⟨.nil,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨p,hp,hq⟩ := ih (fun j hj => he _ (by omega))
    let e := he k (by omega)
    refine ⟨p.append e.toWalk,by simp [hp],?_⟩
    rw [Walk.edges_append,List.toFinset_append,hq,range_add_one,image_insert]
    ext z
    simp [Adj.toWalk]

theorem exact_part (a : C.Demand) {i : ℕ} (hi : i < len C.ho a) :
    ∃ p : C.product.Walk (C.port a i) (C.port a (i+1)),
      p.length = len C.hi (C.label a) + (C.m+1) ∧ p.edges.toFinset = C.part a i := by
  have h := trace_edges (G := C.product) (C.localPoint a i) (len C.hi (C.label a))
    (fun j hj => (fromRel_adj _ _ _).mpr
      ⟨C.local_ne a i hj,.inl ⟨a,i,hi,.inl ⟨j,hj,rfl,rfl⟩⟩⟩)
  have h₁ : C.localPoint a i 0 = C.port a i :=
    congrArg (C.inside (C.loc a i)) (first_point C.hi (C.label a))
  have h₂ : C.localPoint a i (len C.hi (C.label a)) = C.stop a i :=
    congrArg (C.inside (C.loc a i)) (last_point C.hi (C.label a))
  rw [h₁,h₂] at h
  have k := trace_edges (G := C.product) (C.slot a i) (C.m+1)
    (fun j hj => (fromRel_adj _ _ _).mpr
      ⟨C.slot_ne hi hj,.inl ⟨a,i,hi,.inr ⟨j,hj,rfl,rfl⟩⟩⟩)
  have he : C.slot a i (C.m+1) = C.port a (i+1) := by rw [slot,dite_eq_right (lt_irrefl C.m)]
  rw [show C.slot a i 0 = C.stop a i from rfl,he] at k
  obtain ⟨p,hp,hq⟩ := h
  obtain ⟨q,hu,hv⟩ := k
  refine ⟨p.append q,by rw [Walk.length_append,hp,hu],?_⟩
  rw [Walk.edges_append,List.toFinset_append,hq,hv]
  rfl

theorem exact_prefix (a : C.Demand) (k : ℕ) (hk : k ≤ len C.ho a) :
    ∃ p : C.product.Walk (C.port a 0) (C.port a k),
      p.length = k*(len C.hi (C.label a) + (C.m+1)) ∧
      p.edges.toFinset = (range k).biUnion (C.part a) := by
  induction k with
  | zero => exact ⟨.nil,by simp⟩
  | succ k ih =>
    obtain ⟨p,hp,hq⟩ := ih (by omega)
    obtain ⟨q,hu,hv⟩ := C.exact_part a hk
    refine ⟨p.append q,by rw [Walk.length_append,hp,hu,Nat.succ_mul],?_⟩
    rw [Walk.edges_append,List.toFinset_append,hq,hv,range_add_one,biUnion_insert,union_comm]

def path (a : C.Demand) : C.product.Walk (C.pair a).1 (C.pair a).2 :=
  (C.exact_prefix a _ le_rfl).choose

theorem path_spec (a : C.Demand) :
    (C.path a).length = C.reference a ∧ (C.path a).edges.toFinset = C.route a :=
  (C.exact_prefix a _ le_rfl).choose_spec

theorem rel_route {u v : C.Node} (h : C.Rel u v) : s(u,v) ∈ univ.biUnion C.route := by
  obtain ⟨a,i,hi,h⟩ := h
  refine mem_biUnion.mpr ⟨a,mem_univ _,mem_biUnion.mpr ⟨i,mem_range.mpr hi,?_⟩⟩
  rcases h with ⟨j,hj,rfl,rfl⟩|⟨j,hj,rfl,rfl⟩
  · exact mem_union.mpr (.inl (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩))
  · exact mem_union.mpr (.inr (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩))

theorem partition : edges C.product = univ.biUnion C.route := by
  apply le_antisymm
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [edges,mem_edgeFinset,mem_edgeSet,product,fromRel_adj] at he
      rcases he.2 with h|h
      · exact C.rel_route h
      · rw [Sym2.eq_swap]
        exact C.rel_route h
  · intro e he
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    rw [← (C.path_spec a).2,List.mem_toFinset] at ha
    rw [edges,mem_edgeFinset]
    exact (C.path a).edges_subset_edgeSet ha

theorem total_edges (hm : 0 < C.m) :
    (edges C.product).card = ∑ a : C.Demand, (C.path a).length := by
  rw [C.partition,card_biUnion (C.disjoint_routes hm)]
  exact sum_congr rfl fun a _ => (C.full_card hm a).trans (C.path_spec a).1.symm

theorem shortest {a : C.Demand} {gap : ℕ} (P : C.Prices a gap)
    (p : C.product.Walk (C.pair a).1 (C.pair a).2) : (C.path a).length ≤ p.length := by
  have hi := P.basic C.product (P.along C.product (C.contract C.product a le_rfl p))
  rw [P.finish,P.zero,add_zero] at hi
  rw [(C.path_spec a).1]
  unfold reference
  unfold fee at hi
  exact_mod_cast hi

theorem simple {a : C.Demand} {gap : ℕ} (P : C.Prices a gap) : (C.path a).IsPath := by
  have hr := (C.path a).reachable
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  apply Walk.isPath_of_length_eq_dist
  exact le_antisymm ((C.shortest P p).trans_eq hp) (dist_le (C.path a))

end
end Unlayered.Product.Config

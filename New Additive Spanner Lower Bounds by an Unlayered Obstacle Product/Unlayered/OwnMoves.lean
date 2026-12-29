import Unlayered.RouteMarks
namespace Unlayered.Product.Config
open Grid SimpleGraph Finset Moves
open scoped Classical
noncomputable section
variable (C : Config) (a : C.Demand) {u v : C.Node}

/-- Each recorded move uses its own prescribed outer connector. -/
inductive Own : {u v : C.Node} → C.product.Walk u v → Prop
  | stop {u : C.Node} (h : C.Mark u) : Own (.nil : C.product.Walk u u)
  | step {u v w : C.Node} {p : C.product.Walk u v} {q : C.product.Walk v w}
      (h : IsMove C.Mark p) (hf : C.Forward u v p.edges)
      (i : ℕ) (hi : i < len C.ho a) (hu : u = C.port a i) (hv : v = C.port a (i+1))
      (hc : C.chain a i ⊆ p.edges.toFinset) (hq : Own q) : Own (p.append q)

theorem same_chain (hm : 0 < C.m) {b : C.Demand} {i : ℕ} (hi : i < len C.ho b)
    (h : C.chain b i ⊆ C.route a) : b = a := by
  have hh : (C.chain b i).Nonempty := card_pos.mp (by rw [C.chain_card hi];omega)
  obtain ⟨e,he⟩ := hh
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp (h he)
  exact (C.part_common hm hi (mem_range.mp hj) (mem_union_right _ he) hj').1

theorem follows (hm : 0 < C.m) {p : C.product.Walk u v} {b : Bool}
    (hs : C.Pieces a p b) (hb : b = false) (hp : p.IsPath)
    (he : ∀ e ∈ p.edges, e ∈ C.route a) : C.Own a p := by
  induction hs with
  | stop hu => exact .stop hu
  | costly => contradiction
  | @quiet u v w p q b h hq _ ih =>
    rw [Walk.edges_append] at he
    have he₁ : ∀ e ∈ p.edges, e ∈ C.route a := fun e h => he e (List.mem_append_left _ h)
    have ht := ih hb hp.of_append_right (fun e h => he e (List.mem_append_right _ h))
    rcases hq with hs|⟨d,i,hi,_,rfl,A,B,heq,ha,hb,hl⟩
    · exact (C.not_stationary p h hp.of_append_left he₁ hs).elim
    have hc : C.chain d i ⊆ p.edges.toFinset := by
      rw [heq,List.toFinset_append,hb]; exact subset_union_right
    have hd := C.same_chain a hm hi (fun e h => he₁ e (List.mem_toFinset.mp (hc h)))
    subst d
    have hf : C.Forward u (C.port a (i+1)) p.edges :=
      ⟨_,A,B,heq,ha,a,i,hi,rfl,rfl,hb,hl⟩
    obtain ⟨j,hj,rfl⟩ := C.marked_start p h.1 h.2.2.1 he₁
    obtain ⟨o,hu,hv,_⟩ := ha
    have ho := (C.copy_unique hu (C.in_copy (C.loc a j) (C.input a))).symm.trans
      (C.copy_unique hv (C.in_copy (C.loc a i) (C.output a)))
    obtain ⟨_,rfl⟩ := C.vertex_unique hj hi.le ho rfl
    exact .step h hf _ hi rfl rfl hc ht

theorem canonical_moves {gap : ℕ} (hm : 0 < C.m) (hg : 0 < gap) (M : C.MoveCosts a gap) :
    C.Own a (C.path a) := by
  have hp := C.simple M.sep.prices
  obtain ⟨_,hd,_⟩ := C.decomposition a (C.path a) hp
  obtain ⟨b,hb⟩ := C.pieces a hd
  apply C.follows a hm hb _ hp
  · intro e he
    rw [← (C.path_spec a).2]
    exact List.mem_toFinset.mpr he
  · cases b with
    | false => rfl
    | true =>
      have hh := M.lemma17 (C.path a) hb
      rw [(C.path_spec a).1] at hh
      omega
end
end Unlayered.Product.Config

namespace Unlayered.Round.Setup
open Unlayered.Pairwise
theorem own {P : Param} (R : Setup P) {n : ℕ} (hn : 4*R.ro ≤ n)
    (a : (R.config hn).Demand) : (R.config hn).Own a ((R.config hn).path a) :=
  (R.config hn).canonical_moves a (R.positive hn) R.dp (R.costs hn a)
end Unlayered.Round.Setup

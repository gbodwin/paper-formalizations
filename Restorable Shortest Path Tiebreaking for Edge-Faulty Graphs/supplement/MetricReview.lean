import RestorableShortestPaths.ShortCount
import RestorableShortestPaths.ExactOrderLower
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
namespace IndependentReview
open RestorableShortestPaths
variable {V : Type*} {G H : Graph V} {s t : V} {p : Route V}
    {S T : Finset V} {f : Nat}
def simple (G : Graph V) : SimpleGraph V :=
  ⟨G.adj,⟨fun _ _ h => G.symm h⟩,⟨fun _ => G.loopless⟩⟩
theorem simple_of (G : SimpleGraph V) : simple (Graph.ofSimpleGraph G) = G := rfl
theorem forward (h : Walk G s t p) :
    ∃ w : (simple G).Walk s t, w.length = p.length := by
  induction h with
  | nil => exact ⟨.nil,rfl⟩
  | cons ha _ ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨.cons ha w,congrArg Nat.succ hw⟩
theorem backward (w : (simple G).Walk s t) :
    ∃ p, Walk G s t p ∧ p.length = w.length := by
  induction w with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons ha _ ih =>
    obtain ⟨p,hp,hl⟩ := ih
    exact ⟨_,.cons ha hp,by simp [hl]⟩
def extended : Option Nat → ℕ∞
  | none => ⊤
  | some d => d
theorem metric (G : Graph V) (s t : V) :
    (simple G).edist s t = extended (distance G s t) := by
  by_cases hr : Reach G s t
  · obtain ⟨p,hp⟩ := hr.shortest
    obtain ⟨w,hw⟩ := forward hp.walk
    rw [hp.distance,extended]
    refine le_antisymm (hw ▸ SimpleGraph.edist_le w) ?_
    obtain ⟨m,hm⟩ := w.reachable.exists_walk_length_eq_edist
    obtain ⟨q,hq,hℓ⟩ := backward m
    rw [←hm,←hℓ]
    exact ENat.natCast_le_natCast.mpr (hp.min q hq)
  rw [distance_unreachable hr,extended]
  apply SimpleGraph.edist_eq_top_of_not_reachable
  rintro ⟨w⟩
  obtain ⟨_,hp,_⟩ := backward w
  exact hr hp.reach
theorem edge_set [Fintype V] [DecidableEq V] (G : Graph V) :
    (simple G).edgeSet = (edges G : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with
  | _ x y => exact (simple G).mem_edgeSet.trans mem_edges.symm
theorem edge_count [Fintype V] [DecidableEq V] (G : Graph V) :
    (simple G).edgeSet.ncard = (edges G).card := by
  rw [edge_set,Set.ncard_coe_finset]
theorem common_list (G : Graph V) (U : Finset (Sym2 V)) :
    ∃ F, Valid G F ∧ F.length ≤ U.card ∧
      ∀ H, Subgraph H G → simple (H.without F) = (simple H).deleteEdges ↑U := by
  classical
  have chooseArc (z : Sym2 V) : ∃ a : Arc V, undirected a = z := by
    induction z using Sym2.ind with
    | _ x y => exact ⟨(x,y),rfl⟩
  choose orient he using chooseArc
  let B := U.toList.map orient
  let F := B.filter fun e => decide (G.adj e.1 e.2)
  have mem (e : Arc V) : e ∈ F ↔ (∃ z ∈ U, orient z = e) ∧ G.adj e.1 e.2 := by
    simp [F,B]
  refine ⟨F,fun e h => ((mem e).mp h).2,?_,?_⟩
  · exact (List.length_filter_le _ _).trans (by simp [B])
  intro H hs
  ext x y
  rw [SimpleGraph.deleteEdges_adj]
  change (H.without F).adj x y ↔ H.adj x y ∧ s(x,y) ∉ U
  rw [Graph.without_adj]
  constructor
  · rintro ⟨ha,hf⟩
    refine ⟨ha,?_⟩
    intro hz
    have same : SameEdge (orient s(x,y)) (x,y) := undirected_eq.mp (he _)
    exact hf _ ((mem _).mpr ⟨⟨_,hz,rfl⟩,sameEdge_adj (sameEdge_symm same) (hs ha)⟩) same
  · rintro ⟨ha,hz⟩
    refine ⟨ha,?_⟩
    intro a hm same
    obtain ⟨⟨z,hzu,rfl⟩,_⟩ := (mem a).mp hm
    have hzxy : z = s(x,y) := (he z).symm.trans (undirected_eq.mpr same)
    exact hz (hzxy ▸ hzu)
theorem deleted_list (F : Route V) :
    ∃ U : Finset (Sym2 V), U.card ≤ F.length ∧
      ∀ H : Graph V, simple (H.without F) = (simple H).deleteEdges ↑U := by
  classical
  refine ⟨(F.map undirected).toFinset, (List.toFinset_card_le _).trans (by simp),?_⟩
  intro H
  ext x y
  rw [SimpleGraph.deleteEdges_adj]
  change (H.without F).adj x y ↔ H.adj x y ∧ s(x,y) ∉ (F.map undirected).toFinset
  rw [Graph.without_adj,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨ha,hf⟩
    refine ⟨ha,?_⟩
    rintro ⟨a,hm,he⟩
    exact hf a hm (undirected_eq.mp he)
  · exact fun ⟨ha,hf⟩ => ⟨ha,fun a hm he => hf ⟨a,hm,undirected_eq.mpr he⟩⟩
theorem extended_injective : Function.Injective extended := by
  intro a b
  cases a <;> cases b <;> simp [extended]
def Exact (G H : SimpleGraph V) (S T : Finset V) (f : Nat) : Prop :=
  H ≤ G ∧ ∀ U : Finset (Sym2 V), U.card ≤ f → ∀ s ∈ S, ∀ t ∈ T,
    (H.deleteEdges ↑U).edist s t = (G.deleteEdges ↑U).edist s t
theorem exact_iff : Preserver G H S T f ↔ Exact (simple G) (simple H) S T f := by
  constructor
  · intro h
    refine ⟨fun _ _ a => h.1 a,?_⟩
    intro U hu s hs t ht
    obtain ⟨F,hv,len,eq⟩ := common_list G U
    rw [←eq _ h.1,←eq G (fun a => a),metric,metric,h.2 F hv (len.trans hu) s hs t ht]
  · intro h
    refine ⟨fun a => h.1 a,?_⟩
    intro F _ len s hs t ht
    obtain ⟨U,hU,eq⟩ := deleted_list F
    apply extended_injective
    rw [←metric,←metric,eq,eq]
    exact h.2 U (hU.trans len) s hs t ht

theorem upper [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ∃ H, Exact G H S Finset.univ 2 ∧
      H.edgeSet.ncard^3 ≤ 156^3 * Fintype.card V^5 * S.card := by
  classical
  obtain ⟨H,h,p⟩ := theorem25_upper (Graph.ofSimpleGraph G) S
  exact ⟨simple H, exact_iff.mp h, by rw [edge_count]; exact p⟩

theorem lower (n σ : Nat) (hn : 2 ≤ n) (hp : 1 ≤ σ) (hs : σ ≤ n) (f : Nat) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (S : Finset W),
      Fintype.card W = n ∧ S.card = σ ∧ ∀ H, Exact G H S Finset.univ f →
      n^(2*f+1)*σ ≤ (PreserverLower.multiplier f * H.edgeSet.ncard)^(f+1) := by
  obtain ⟨W,fin,dec,G,S,hg,sc,prop⟩ := PreserverLower.lower_every_order hn hp hs f
  refine ⟨W,fin,simple G,S,hg,sc,?_⟩
  intro H h
  have hi := prop (Graph.ofSimpleGraph H) (exact_iff.mpr h)
  rw [←edge_count] at hi
  exact hi
#guard PreserverLower.multiplier 1 == 312
#guard PreserverLower.multiplier 2 == 1240
#print axioms metric
#print axioms exact_iff
#print axioms upper
#print axioms lower
end IndependentReview

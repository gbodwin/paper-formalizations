import RestorableShortestPaths.ExternalNames
import RestorableShortestPaths.CoreSpanner

/-! # Carrying a dense-address output back to the original network

Renaming commutes with undirected failures and preserves the cardinality
of the actual set of transmitted edges. Disconnected distances are included.
-/

namespace RestorableShortestPaths.Distributed.Preorder

variable {V W : Type*} {G H : Graph V} {f k : Nat} {s t : V}

theorem back_graph (G : Graph V) (e : V ≃ W) : rename (rename G e) e.symm = G := by
  ext a b;simp [rename]

theorem mapped_back (e : V ≃ W) (p : Route V) : mapped e.symm (mapped e p) = p := by
  induction p with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨u,v⟩;simp [mapped] at ih ⊢;exact ih

theorem delete_rename (G : Graph V) (e : V ≃ W) (F : Route V) :
    (rename G e).without (mapped e F) = rename (G.without F) e := by
  ext x y
  change _ ↔ (G.without F).adj (e.symm x) (e.symm y)
  rw [Graph.without_adj,Graph.without_adj]
  apply and_congr_right
  intro _
  constructor
  · intro h z hz he
    apply h (e z.1,e z.2) (List.mem_map.mpr ⟨z,hz,rfl⟩)
    rcases he with he|he
    · left; exact Prod.ext ((e.symm_apply_eq.mp (congrArg Prod.fst he))) ((e.symm_apply_eq.mp (congrArg Prod.snd he)))
    · right;exact Prod.ext ((e.symm_apply_eq.mp (congrArg Prod.fst he))) ((e.symm_apply_eq.mp (congrArg Prod.snd he)))
  · intro h z hz he
    obtain ⟨z,hm,rfl⟩ := List.mem_map.mp hz
    apply h z hm
    rcases he with he|he
    · left;exact Prod.ext ((e.symm_apply_eq.mpr (congrArg Prod.fst he))) ((e.symm_apply_eq.mpr (congrArg Prod.snd he)))
    · right;exact Prod.ext ((e.symm_apply_eq.mpr (congrArg Prod.fst he))) ((e.symm_apply_eq.mpr (congrArg Prod.snd he)))

theorem valid_rename (e : V ≃ W) {F : Route V} (h : Valid G F) : Valid (rename G e) (mapped e F) := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
  simpa only [rename,Equiv.symm_apply_apply] using h u hu

theorem distance_rename (e : V ≃ W) (G : Graph V) (s t : V) :
    distance (rename G e) (e s) (e t) = distance G s t := by
  have back {q : Route W} (hw : Walk (rename G e) (e s) (e t) q) : Walk G s t (mapped e.symm q) := by
    simpa only [back_graph,Equiv.symm_apply_apply] using walk_rename e.symm hw
  by_cases h : Reach G s t
  · obtain ⟨p,hp⟩ := h.shortest
    have he : Shortest (rename G e) (e s) (e t) (mapped e p) :=
      ⟨walk_rename e hp.walk,fun q hq => by simpa only [mapped,List.length_map] using hp.min _ (back hq)⟩
    rw [hp.distance,he.distance];simp [mapped]
  · rw [distance_unreachable h,distance_unreachable (fun ⟨_,hw⟩ => h (back hw).reach)]

theorem original_preserver (e : V ≃ W) (A : Graph W) (S T : Finset V)
    (h : Preserver (rename G e) A (S.map e.toEmbedding) (T.map e.toEmbedding) f) :
    Preserver G (rename A e.symm) S T f := by
  refine ⟨fun {u v} hu => ?_,?_⟩
  · simpa only [rename,Equiv.symm_apply_apply] using @h.1 (e u) (e v) hu
  · intro F hv hf u hu v hv'
    have hh := h.2 (mapped e F) (valid_rename e hv) (by simpa [mapped] using hf) _ (Finset.mem_map_of_mem _ hu) _ (Finset.mem_map_of_mem _ hv')
    simp only [Equiv.toEmbedding_apply,delete_rename,distance_rename] at hh
    have hk := distance_rename e.symm (A.without (mapped e F)) (e u) (e v)
    simp only [Equiv.symm_apply_apply] at hk
    rw [← mapped_back e F,delete_rename,hk]
    simpa only [mapped_back] using hh

theorem original_spanner (e : V ≃ W) (A : Graph W) (h : Spanner (rename G e) A f k) :
    Spanner G (rename A e.symm) f k := by
  apply spanner_iff.mpr
  obtain ⟨sub,good⟩ := spanner_iff.mp h
  refine ⟨fun {u v} hu => ?_,?_⟩
  · simpa only [rename,Equiv.symm_apply_apply] using @sub (e u) (e v) hu
  · intro F hv hf u v d he
    have hh := good (mapped e F) (valid_rename e hv) (by simpa [mapped] using hf) (e u) (e v) d
    rw [delete_rename,distance_rename] at hh
    obtain ⟨d',hd,hl⟩ := hh he
    refine ⟨d',?_,hl⟩
    have hk := distance_rename e.symm (A.without (mapped e F)) (e u) (e v)
    simp only [Equiv.symm_apply_apply] at hk
    rw [← mapped_back e F,delete_rename,hk,hd]

def oldEdges (e : V ≃ W) (A : Finset (Arc W)) : Finset (Arc V) :=
  A.map (e.symm.prodCongr e.symm).toEmbedding

theorem oldEdges_card (e : V ≃ W) (A : Finset (Arc W)) : (oldEdges e A).card = A.card := Finset.card_map _

theorem original_edges [DecidableEq V] [DecidableEq W] (e : V ≃ W) (A : Finset (Arc W)) :
    graphOf (oldEdges e A) = rename (graphOf A) e.symm := by
  ext x y
  simp [oldEdges,graphOf,rename,Finset.mem_map_equiv]

end RestorableShortestPaths.Distributed.Preorder


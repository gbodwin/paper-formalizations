import Spanning.DictPrep

namespace Spanning.Prepare
open Regular PairSet
variable {n : ℕ}

def stores (d : Tables n) := ∃ E F : Graph (Vertex n), Encodes d.saved E ∧ Encodes d.dict F

theorem store_next (m : Mode) (d : Tables n) (h : stores d) (e : Edge n) :
    stores (keepOne m d e).val := by
  obtain ⟨E,F,u,v⟩ := h
  unfold keepOne
  dsimp only
  split
  · exact ⟨E,F,u,v⟩
  · exact ⟨_,_,u.add (key e.1 e.2),v.add (m.key d.label e.1 e.2)⟩

theorem store_list (m : Mode) (d : Tables n) (h : stores d) (es : List (Edge n)) :
    stores (consume m d es).val := by
  induction es generalizing d with
  | nil => exact h
  | cons e es ih => exact ih _ (store_next m d h e)

theorem assemble_ready (m : Mode) (c : Vertex n → Vertex n) (es : List (Edge n)) :
    ready (some (assemble m c es).val) := by
  have a : stores (start c).val :=
    ⟨_,_,(deposited (spokesList c)).1,empty_encodes n⟩
  obtain ⟨_,_,s,t⟩ := store_list m _ a es
  intro d e
  cases e
  exact ⟨s.safe,t.safe⟩

end Spanning.Prepare

namespace Spanning.Regular
open Memory.CPU
variable {n : ℕ}

theorem check_swap (m : Mode) (d : Tables n) (u v : Vertex n) :
    (check m d u v).val = (check m d v u).val := by
  simp only [check,seq_val,min_comm u v,max_comm u v]

theorem promised_key (m : Mode) (q : Query n) (u v : Vertex n) :
    (promised m q (key u v).1 (key u v).2).val = (promised m q u v).val := by
  rcases le_total u v with h|h
  · rw [key,min_eq_left h,max_eq_right h]
  rw [key,min_eq_right h,max_eq_left h]
  cases q with
  | none => rfl
  | some d => exact check_swap m d v u

theorem decodes_any (m : Mode) (I : Input n) (q : Query n) (h : ready q) :
    ∃ H ⊆ I.graph, Decodes m I q H := by
  refine ⟨I.graph.filter (fun e => (promised m q e.1 e.2).val),Finset.filter_subset ..,
    of_ordinary m I q _ h ?_⟩
  intro u v
  change (I.adj u v && (promised m q u v).val) = true ↔ _
  rw [Finset.mem_filter,promised_key]
  simp [Input.adj]

end Spanning.Regular

import Spanning.BreadthRow

namespace Spanning.Breadth
open Finset
variable {n : ℕ} {I : Input n} {x y : Vertex n} {s : Data n} {T : Finset (Vertex n)}

theorem initial (I : Input n) : Valid I ⟨∅,[],∅⟩ ∅ := by
  constructor <;> simp [IsForest]

def restart (s : Data n) (v : Vertex n) :=
  if v ∈ s.seen then s else (⟨insert v s.seen,[v],s.edges⟩ : Data n)

theorem Valid.restart_ok (a : Valid I s T) (nil : s.queue = []) (x : Vertex n) :
    Valid I (restart s x) T ∧ s.seen ⊆ (restart s x).seen ∧ x ∈ (restart s x).seen := by
  unfold restart
  split
  · exact ⟨a,Subset.rfl,by assumption⟩
  rename_i fresh
  have nt : x ∉ T := fun h => fresh (a.done h)
  refine ⟨?_,subset_insert _ _,mem_insert_self _ _⟩
  constructor
  · exact Subset.trans a.done (subset_insert _ _)
  · intro v
    by_cases e : v = x
    · simp [e,nt]
    · have b := a.waiting v
      rw [nil] at b
      simpa [e] using b
  · simp
  · simp only [List.mem_singleton]
    rintro _ rfl _ rfl
    exact .refl _ _
  · intro u hu v hv
    obtain ⟨b,c⟩ := a.scanned u hu v hv
    exact ⟨mem_insert_of_mem b,c⟩
  · exact a.sub
  · exact fun e h => ⟨mem_insert_of_mem (a.ends e h).1,mem_insert_of_mem (a.ends e h).2⟩
  · exact a.size.trans (Nat.sub_le_sub_right (card_le_card (subset_insert _ _)) _)
  · exact a.forest

theorem queue_prefix (s : Data n) (x : Vertex n) (xs : List (Vertex n)) :
    ∃ ys, (scan x s xs).queue = s.queue ++ ys := by
  induction xs generalizing s with
  | nil => exact ⟨[],(List.append_nil _).symm⟩
  | cons y ys ih =>
    obtain ⟨z,e⟩ := ih (step s x y)
    change ∃ zs, (scan x (step s x y) ys).queue = s.queue ++ zs
    rw [e]
    unfold step
    split
    · exact ⟨z,rfl⟩
    · exact ⟨[y]++z,List.append_assoc ..⟩

def visit (I : Input n) (s : Data n) (x : Vertex n) :=
  let t := scan x s (I.neighbors x)
  {t with queue := t.queue.tail}

theorem Valid.visit_ok (a : Valid I s T) {q : List (Vertex n)} (e : s.queue = x::q) :
    Valid I (visit I s x) (insert x T) ∧ s.seen ⊆ (visit I s x).seen ∧ x ∉ T := by
  have p : x ∈ s.queue := by simp [e]
  obtain ⟨b,h,_,d,r⟩ := a.row p (I.neighbors x) (fun _ g => g)
  let t := scan x s (I.neighbors x)
  obtain ⟨z,f⟩ := queue_prefix s x (I.neighbors x)
  have eq : t.queue.tail = t.queue.erase x := by simp [t,f,e]
  refine ⟨?_,d,((a.waiting x).mp p).2⟩
  change Valid I {t with queue := t.queue.tail} _
  rw [eq]
  constructor
  · exact insert_subset ((b.waiting x).mp h).1 b.done
  · intro v
    change v ∈ t.queue.erase x ↔ v ∈ t.seen ∧ v ∉ insert x T
    rw [b.unique.mem_erase_iff,b.waiting,mem_insert]
    tauto
  · exact b.unique.erase _
  · exact fun u hu v hv => b.connected u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv)
  · intro u hu
    rcases mem_insert.mp hu with rfl|m
    · exact r
    · exact b.scanned u m
  · exact b.sub
  · exact b.ends
  · exact b.size
  · exact b.forest

end Spanning.Breadth

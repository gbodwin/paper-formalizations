import ShortcutComm.Bridge

/-! Arithmetic indices for a list of vertices. -/
namespace ShortcutComm.Paths
variable {V : Type} {x y : V} {L : ℕ} {f : ℕ → V}

def seq (f : ℕ → V) (L : ℕ) := (List.range (L+1)).map f

@[simp] theorem seq_length (f : ℕ → V) (L : ℕ) : (seq f L).length = L+1 := by simp [seq]

theorem seq_ne_nil (f : ℕ → V) (L : ℕ) : seq f L ≠ [] :=
  List.length_pos_iff.mp (by simp)

theorem seq_mem : x ∈ seq f L ↔ ∃ i ≤ L, f i = x := by
  simp only [seq,List.mem_map,List.mem_range,Nat.lt_succ_iff]

theorem seq_simple (h : ∀ i ≤ L, ∀ j ≤ L, f i = f j → i = j) : (seq f L).Nodup := by
  exact List.Nodup.map_on (fun i hi j hj => h i (Nat.le_of_lt_succ (List.mem_range.mp hi))
    j (Nat.le_of_lt_succ (List.mem_range.mp hj))) List.nodup_range

theorem seq_get (i : ℕ) (hi : i < (seq f L).length) : (seq f L)[i] = f i := by
  simp only [seq,List.getElem_map,List.getElem_range]

theorem seq_step (e : pathEdges (seq f L) x y) :
    ∃ i < L, f i = x ∧ f (i+1) = y := by
  obtain ⟨u,v,he⟩ := e
  have hl := congrArg List.length he
  simp only [seq_length,List.length_append,List.length_cons] at hl
  refine ⟨u.length,by omega,?_,?_⟩
  · rw [← seq_get (L := L) (f := f) u.length (by rw [seq_length]; omega)]
    simp [he,List.getElem_append_right]
  · rw [← seq_get (L := L) (f := f) (u.length+1) (by rw [seq_length]; omega)]
    simp [he,List.getElem_append_right]

theorem seq_first (f : ℕ → V) (hl : 1 ≤ L) : pathEdges (seq f L) (f 0) (f 1) := by
  cases L with
  | zero => omega
  | succ k =>
    unfold seq
    rw [List.range_succ_eq_map,List.range_succ_eq_map (n := k)]
    exact ⟨[],_,rfl⟩

end ShortcutComm.Paths

import PathDiscrepancy.Slots

/-! Separate investigation of the unnumbered stretch remark, v4 p. 40.
No change to the registered statement or to Theorem A.1. -/
namespace PathDiscrepancy.Ladder.Candidate
open Finset

def hops {α : Type*} (p : List α) := p.length - 1

def high : Sym2 V → ℕ := Sym2.lift ⟨fun u v => max u.1 v.1, fun u v => max_comm u.1 v.1⟩

theorem close {N : ℕ} {e : Sym2 V} {v : V} (h : e ∈ keys N) (m : v ∈ e) :
    v.1 ≤ high e ∧ high e ≤ v.1+1 := by
  obtain ⟨⟨i,_|s⟩,_,rfl⟩ := mem_image.mp h <;>
    simp [keyAt,Sym2.mem_iff] at m <;>
    rcases m with rfl|rfl <;> simp [high,keyAt]

theorem line_step {N : ℕ} {e f : Sym2 V} (he : e ∈ keys N) (hf : f ∈ keys N)
    (adj : line e f) : high e ≤ high f + 1 := by
  obtain ⟨_,x,a,b⟩ := adj
  exact (close he a).2.trans (Nat.succ_le_succ (close hf b).1)

theorem span {α : Type*} (h : α → ℕ) {R : α → α → Prop} (q : List α)
    (adj : q.IsChain R) (unit : ∀ x ∈ q, ∀ y ∈ q, R x y → h x ≤ h y+1)
    {a b : ℕ} (first : q.head?.map h = some a) (last : q.getLast?.map h = some b) :
    a ≤ b + hops q := by
  induction q using List.twoStepInduction generalizing a with
  | nil => simp at first
  | singleton x => simp at first last; omega
  | cons_cons x y t _ ih =>
    obtain ⟨edge,rest⟩ := List.isChain_cons_cons.mp adj
    rw [List.getLast?_cons_cons] at last
    have step := unit x (by simp) y (by simp) edge
    have next := ih y rest (fun p hp q hq => unit p (List.mem_cons_of_mem _ hp) q
      (List.mem_cons_of_mem _ hq)) (a := h y) rfl last
    simp only [List.head?_cons,Option.map_some,Option.some.injEq] at first
    simp only [hops,List.length_cons] at next ⊢
    omega

theorem size_path (X : Finset ℕ) (s : Bool) (n : ℕ) :
    (path X s n).length = n + (range n ∩ X).card := by
  induction n generalizing s with
  | zero => simp [path]
  | succ n ih =>
    rw [range_add_one,path]
    by_cases m : n ∈ X
    · simp only [m,↓reduceIte]
      rw [insert_inter_of_mem m,card_insert_of_notMem (by simp)]
      simp only [List.length_cons,ih]
      omega
    simp only [m,↓reduceIte]
    rw [insert_inter_of_notMem m,List.length_cons,ih]
    omega

theorem edge_len (p : List V) : (Edges.edges p).length = hops p := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y t _ ih =>
    change (Edges.edges (y::t)).length + 1 = _
    rw [ih]
    simp [hops]

theorem last_grid (X : Finset ℕ) (s : Bool) (m : ℕ) :
    (path X s (m+1)).getLast?.map Prod.fst = some 0 := by
  induction m generalizing s with
  | zero => rw [path]; split <;> rfl
  | succ m ih =>
    have drop (b : Bool) (x : V) :
        (x::path X b (m+1)).getLast?.map Prod.fst = some 0 := by
      obtain ⟨t,e⟩ := head X b m
      rw [e,List.getLast?_cons_cons,← e]
      exact ih b
    rw [path]
    split
    · rw [List.getLast?_cons_cons]; exact drop _ _
    exact drop _ _

def endCol (X : Finset ℕ) := if 0 ∈ X then 0 else 1

theorem last_line (X : Finset ℕ) (s : Bool) (m : ℕ) :
    (Edges.edges (path X s (m+2))).getLast?.map high = some (endCol X) := by
  induction m generalizing s with
  | zero =>
    by_cases a : 1 ∈ X <;> by_cases b : 0 ∈ X <;>
      simp [path,a,b,endCol,Edges.edges,pairs,Edges.key,high]
  | succ m ih =>
    have drop (b : Bool) (x : V) :
        (Edges.edges (x::path X b (m+2))).getLast?.map high = some (endCol X) := by
      have e := ih b
      obtain ⟨t,f⟩ := head X b (m+1)
      rw [f] at e ⊢
      have l := size_path X b (m+2)
      rw [f,List.length_cons] at l
      cases t with
      | nil => simp at l; omega
      | cons y t =>
        change (Edges.key (x,_) :: Edges.key (_,y) :: Edges.edges (y::t)).getLast?.map high = _
        rw [List.getLast?_cons_cons]
        exact e
    rw [path]
    split
    · change (Edges.key (_,_) :: Edges.edges (_::path X (!s) (m+2))).getLast?.map high = _
      obtain ⟨t,e⟩ := head X (!s) (m+1)
      have r := drop (!s) (m+2,!s)
      rw [e] at r ⊢
      simp only [Edges.edges,pairs,List.map_cons,List.getLast?_cons_cons] at r ⊢
      exact r
    exact drop _ _

theorem first_line (X : Finset ℕ) (s : Bool) (m : ℕ) :
    (Edges.edges (path X s (m+2))).head?.map high = some (m+1) := by
  rw [path]
  split
  · simp [Edges.edges,pairs,Edges.key,high]
  obtain ⟨t,e⟩ := head X s m
  simp [e,Edges.edges,pairs,Edges.key,high]

end PathDiscrepancy.Ladder.Candidate

import Spanning.PairFold

namespace Spanning.Prepare
open RAM PairSet Regular Finset
variable {n : ℕ} {G : Graph (Vertex n)} {c : Vertex n → Vertex n}

def spokesList (c : Vertex n → Vertex n) := starList c (List.finRange n)

theorem spokes_exact (s : Simple G) (h : Covered G c) (e : Edge n) :
    e ∈ spokesList c ↔ e ∈ spokes G c := by
  rw [spokesList,star_mem,spokes,mem_filter]
  constructor
  · rintro ⟨x,_,ne,rfl⟩
    rcases (h x).resolve_left ne with g|g
    · rw [canonical s g]
      exact ⟨g,Or.inl rfl⟩
    · rw [key_swap,canonical s g]
      exact ⟨g,Or.inr rfl⟩
  · rintro ⟨g,eq⟩
    have lt := (s e g).ne
    rcases eq with q|q
    · exact ⟨e.1,List.mem_finRange _,by rw [q]; exact lt,by rw [q,canonical s g]⟩
    · exact ⟨e.2,List.mem_finRange _,by rw [q]; exact Ne.symm lt,
        by rw [q,key_swap,canonical s g]⟩

def deposit : List (Edge n) → Memory.CPU.Task Heap
| [] => ⟨nilHeap,5⟩
| e::es =>
  let t := deposit es
  let p := addKey t.val e
  ⟨p.val,t.steps+p.steps+5⟩

theorem deposited (es : List (Edge n)) : Encodes (deposit es).val es.toFinset ∧
    (deposit es).steps ≤ es.length*(25*height n+29)+5 := by
  induction es with
  | nil =>
    rw [List.toFinset_nil]
    exact ⟨empty_encodes n,by simp [deposit]⟩
  | cons e es ih =>
    rw [List.toFinset_cons,List.length_cons,deposit,Nat.succ_mul es.length]
    refine ⟨ih.1.add e,?_⟩
    have t := ih.2
    have b := key_cost (deposit es).val e
    dsimp only
    omega

def start (c : Vertex n → Vertex n) : Memory.CPU.Task (Tables n) :=
  let t := deposit (spokesList c)
  ⟨⟨c,t.val,nilHeap⟩,t.steps+8*n+5⟩

theorem start_table (s : Simple G) (a : Covered G c) :
    Represents (start c).val c ⟨spokes G c,∅⟩ ∧
    (start c).steps ≤ n*(25*height n+37)+10 := by
  have eq : (spokesList c).toFinset = spokes G c := by ext e;rw [List.mem_toFinset,spokes_exact s a]
  obtain ⟨h,t⟩ := deposited (spokesList c)
  rw [eq] at h
  have le : (spokesList c).length ≤ n := by
    simpa [spokesList] using star_length c (List.finRange n)
  have p := t.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)
  refine ⟨⟨rfl,h,empty_encodes _⟩,?_⟩
  simp only [start,Nat.mul_add] at p ⊢
  omega

end Spanning.Prepare

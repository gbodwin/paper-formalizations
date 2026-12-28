import RestorableShortestPaths.CoreLocalWeights

/-!
# One-round setup on local neighbor lists

A mathematical numbering of undirected edges indexes the product
probability space. It is never sent or inspected by the processors.
The lower-ID endpoint owns the independent coordinate of each incident
edge it initiates. The local transition sees only that endpoint's own
samples, its port list, and one word on each port initiated by a neighbor.
-/

namespace RestorableShortestPaths.Distributed.Local

open Binary Randomized
open RestorableShortestPaths.Label (readID readID_code)

variable {n m c : Nat} {G : Graph (Fin n)} {edge : Fin m → Arc (Fin n)}
    {x y : Fin n}

abbrev Neighbors (n : Nat) := Fin n → List (Fin n)
abbrev Tape (n c : Nat) := Fin n → Fin n → Sample n c

def Input (G : Graph (Fin n)) (P : Neighbors n) : Prop :=
  ∀ x y, y ∈ P x ↔ G.adj x y

def Increasing (edge : Fin m → Arc (Fin n)) : Prop :=
  ∀ i, (edge i).1 < (edge i).2

def order (e : Arc (Fin n)) := if e.1 < e.2 then e else e.swap

theorem order_same (e : Arc (Fin n)) : SameEdge e (order e) := by
  unfold order
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem order_presentation (h : Presentation G (List.ofFn edge)) :
    Presentation G (List.ofFn (fun i => order (edge i))) ∧
    Increasing (fun i => order (edge i)) := by
  have hv (i : Fin m) := h.valid (edge i) (List.mem_ofFn.mpr ⟨_,rfl⟩)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact sameEdge_adj (order_same _) (hv i)
  · intro x y ha
    obtain ⟨i,hi⟩ := BFS.Word.cover h ha
    exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,sameEdge_trans (sameEdge_symm (order_same _)) hi⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp only [List.getElem_ofFn]
    intro he
    have hne : (⟨i,by simpa using hi⟩ : Fin m) ≠ ⟨j,by simpa using hj⟩ := fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq)
    exact BFS.Word.distinct h hne (sameEdge_trans (order_same _)
      (sameEdge_trans he (sameEdge_symm (order_same _))))
  · intro i
    have hne : (edge i).1 ≠ (edge i).2 := fun he => G.loopless (he ▸ hv i)
    simp only [order]
    split
    · assumption
    · exact lt_of_le_of_ne (le_of_not_gt ‹_›) (Ne.symm hne)

/-- Probability-space reindexing only. No processor needs an edge number. -/
def distribute (edge : Fin m → Arc (Fin n)) (a : Draws n m c) : Tape n c :=
  fun x y => (((List.finRange m).find? fun i => decide (edge i = (x,y))).map a).getD
    ⟨0,Nat.pow_pos (by decide)⟩

theorem distribute_at (h : Presentation G (List.ofFn edge)) (a : Draws n m c) (i : Fin m) :
    distribute edge a (edge i).1 (edge i).2 = a i := by
  unfold distribute
  cases he : (List.finRange m).find? (fun j => decide (edge j = ((edge i).1,(edge i).2))) with
  | none =>
    have hfalse := List.find?_eq_none.mp he i (List.mem_finRange _)
    simp at hfalse
  | some j =>
    have hj : edge j = edge i := by simpa using List.find?_some he
    have heq : j = i := by
      by_contra hne
      exact BFS.Word.distinct h hne (Or.inl hj.symm)
    subst j
    rfl

theorem private_only (edge : Fin m → Arc (Fin n)) (a b : Draws n m c) (x : Fin n)
    (he : ∀ i, (edge i).1 = x → a i = b i) : distribute edge a x = distribute edge b x := by
  funext y
  unfold distribute
  cases h : (List.finRange m).find? (fun i => decide (edge i = (x,y))) with
  | none => rfl
  | some i =>
    have hi : edge i = (x,y) := by simpa using List.find?_some h
    simp [he i (congrArg Prod.fst hi)]

def send (x y : Fin n) (mine : Fin n → Sample n c) : Option Bits :=
  if x < y then some (vertexCode (mine y)) else none

def loadWeight (x y : Fin n) (mine : Fin n → Sample n c) (msg : Option Bits) : Int :=
  if x < y then base n c + -((mine y).val : Int) else
    let received : Sample n c := (msg.bind (readID (2^drawSize n c))).getD
      ⟨0,Nat.pow_pos (by decide)⟩
    base n c + (received.val : Int)

def setupNode (x : Fin n) (ports : List (Fin n)) (mine : Fin n → Sample n c)
    (recv : Fin n → Option Bits) : Ports n :=
  ports.map fun y => (y,loadWeight x y mine (recv y))

def setup (P : Neighbors n) (t : Tape n c) : Inputs n :=
  fun x => setupNode x (P x) (t x) (fun y => send y x (t y))

theorem setup_local (x : Fin n) (ports : List (Fin n)) (mine : Fin n → Sample n c)
    {i j : Fin n → Option Bits} (h : ∀ y ∈ ports, i y = j y) :
    setupNode x ports mine i = setupNode x ports mine j := by
  apply List.map_congr_left
  intro y hy
  rw [h y hy]

theorem setup_length {bs : Bits} {mine : Fin n → Sample n c} (h : send x y mine = some bs) :
    bs.length = drawSize n c + 1 := by
  unfold send at h
  split at h
  · obtain rfl := Option.some.inj h
    rw [vertex_width,Nat.log2_two_pow]
  · contradiction

theorem load_correct (h : Presentation G (List.ofFn edge)) (ho : Increasing edge)
    (a : Draws n m c) (i : Fin m) :
    let e := edge i
    let t := distribute edge a
    loadWeight e.1 e.2 (t e.1) (send e.2 e.1 (t e.2)) = weight edge a e.swap ∧
    loadWeight e.2 e.1 (t e.2) (send e.1 e.2 (t e.1)) = weight edge a e := by
  have hi := ho i
  simp only [loadWeight,send,ite_eq_left hi,ite_eq_right hi.not_gt,distribute_at h,
    Option.bind_some,readID_code,Option.getD_some,weight,perturbed,numerator,
    BFS.Word.incidence_entry h,BFS.Word.incidence_reverse h,rawLabel,and_self]

theorem incoming (h : Presentation G (List.ofFn edge)) (ho : Increasing edge)
    {P : Neighbors n} (hp : Input G P) (a : Draws n m c) :
    Incoming G (weight edge a) (setup P (distribute edge a)) := by
  intro x y d
  have he (ha : G.adj y x) :
      loadWeight x y (distribute edge a x) (send y x (distribute edge a y)) =
        weight edge a (y,x) := by
    obtain ⟨i,hi⟩ := BFS.Word.cover h ha
    rcases hi with he | he
    · have h₁ : y = (edge i).1 := congrArg Prod.fst he
      have h₂ : x = (edge i).2 := congrArg Prod.snd he
      rw [h₁,h₂]
      exact (load_correct h ho a i).2
    · have h₁ : y = (edge i).2 := congrArg Prod.fst he
      have h₂ : x = (edge i).1 := congrArg Prod.snd he
      rw [h₁,h₂]
      exact (load_correct h ho a i).1
  rw [setup,setupNode,List.mem_map]
  constructor
  · rintro ⟨z,hz,hpair⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
    have ha := G.symm ((hp _ _).mp hz)
    exact ⟨ha,he ha⟩
  · rintro ⟨ha,rfl⟩
    exact ⟨_,(hp _ _).mpr (G.symm ha),Prod.ext rfl (he ha)⟩

end RestorableShortestPaths.Distributed.Local

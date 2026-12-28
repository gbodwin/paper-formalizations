import RestorableShortestPaths.CoreWordWidth

/-!
# Theorem 29 with short random words

One independent uniform word per input edge is enough. The same sample
works simultaneously for all ordered source lists, including repeated
sources. Correctness and the work bound are simultaneous high-probability
events. The bit width holds without a probability qualification. Sampling
one O(log n)-bit uniform word is a unit operation in the randomized RAM.
The fair-bit version below identifies the underlying probability space.
-/

namespace RestorableShortestPaths.BFS.Word

open Randomized Isolation

variable {n m c : Nat} {G : Graph (Fin n)} {edge : Fin m → Arc (Fin n)}

/-- Avoid constructing the adjacency table when no tree is needed. -/
def algorithm (edge : Fin m → Arc (Fin n)) (a : Draw n m c) (S : List (Fin n)) :
    Directory (Fin n) :=
  match S with
  | [] => fun _ _ => none
  | s::ss => compact n (adjacency edge a) (s::ss)

def work (edge : Fin m → Arc (Fin n)) (a : Draw n m c) (S : List (Fin n)) :=
  totalWork n (n+3*m) (adjacency edge a) S

def Success (G : Graph (Fin n)) (edge : Fin m → Arc (Fin n)) (a : Draw n m c) : Prop :=
  ∀ S, (∀ s t e, query (algorithm edge a S) s t e =
      if s ∈ S ∧ t ∈ S then some (distance (G.delete e) s t) else none) ∧
    work edge a S ≤ budget n m S.length

def Good (G : Graph (Fin n)) (edge : Fin m → Arc (Fin n)) (a : Draw n m c) : Prop :=
  ATW G 1 ((2 : Int)^shiftBits n m 1 c) (numerator edge a)

theorem success (h : Presentation G (List.ofFn edge)) (a : Draw n m c) (ha : Good G edge a) :
    Success G edge a := by
  obtain ⟨ρ,hρ⟩ := ATW.generate ha
  obtain ⟨hr,_,hc,hrest⟩ := theorem19 ha hρ
  have hg := hρ [] (by simp [Valid]) (by simp)
  have hn : Represents G (perturbed ((2 : Int)^shiftBits n m 1 c) (numerator edge a))
      (adjacency edge a) := represents h _ _
  have hv : volume (adjacency edge a) = 2*m := record_count _ _ _
  intro S
  constructor
  · intro s t e
    have he : algorithm edge a S = compact n (adjacency edge a) S := by cases S <;> rfl
    rw [he]
    simpa only [Fintype.card_fin,Graph.without_nil] using compact_correct hg hn hr hc hrest S s t e
  · have ht := total_work hg hn hv (setup := n+3*m) (by simp) S
    simpa only [work,Fintype.card_fin] using ht

theorem few_bad (h : Presentation G (List.ofFn edge)) (hn : 2 ≤ n)
    (hm : 2*m ≤ n*(n-1)) (c : Nat) :
    let bad := fun a : Draw n m c => ¬ Good G edge a
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^c ≤ (2^drawBits n m 1 c)^m := by
  intro bad _
  classical
  let enc := fun x : Fin (2^drawBits n m 1 c) => (x.val : Int)
  have hi : Function.Injective enc := fun x y h => Fin.ext (by simpa [enc] using h)
  apply le_trans _ (inverse_polynomial_failure (families G edge (min 1 m)) enc hi hn hm
    (draw_space n m 1 c))
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
  by_contra hbad
  exact ha (good_weight_capped (shift_large n m 1 c) (cover h) a hbad)

/-- At most an n^-c fraction of samples fail on even one ordered list
of sources. The bound is simultaneous over all faults and all source
lists. A packed register consists of at most (42+4c) log₂ n bits. -/
theorem theorem29_words (h : Presentation G (List.ofFn edge)) (hn : 2 ≤ n)
    (hm : 2*m ≤ n*(n-1)) (c : Nat) :
    wordBits n m c ≤ (42 + 4*c)*n.log2 ∧
    (∀ a : Draw n m c, Fits (adjacency edge a) n (wordBits n m c)) ∧
    let bad := fun a : Draw n m c => ¬ Success G edge a
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^c ≤ (2^drawBits n m 1 c)^m := by
  refine ⟨small_width hn hm _,registers h,?_⟩
  intro bad _
  classical
  apply le_trans _ (few_bad h hn hm c)
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
  exact fun hg => ha (success h a hg)

theorem fair_bits (h : Presentation G (List.ofFn edge)) (hn : 2 ≤ n)
    (hm : 2*m ≤ n*(n-1)) (c : Nat) :
    let b := drawBits n m 1 c
    let bad := fun tape : Fin m → Fin b → Bool =>
      ¬ Success (c := c) G edge (fun i => sampleIndex (tape i))
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^c ≤ (2^b)^m := by
  intro b bad _
  classical
  rw [bad_tapes_eq (fun a : Draw n m c => ¬ Success G edge a)]
  exact (theorem29_words h hn hm c).2.2

/-- The input edge bound and edge-array domain follow from a presentation
of a finite simple graph, without a separate edge-count hypothesis. -/
theorem theorem29_graph (H : SimpleGraph (Fin n)) [Fintype H.edgeSet]
    (h : Presentation (Graph.ofSimpleGraph H) (List.ofFn edge)) (hn : 2 ≤ n) (c : Nat) :
    wordBits n m c ≤ (42 + 4*c)*n.log2 ∧
    (∀ a : Draw n m c, Fits (adjacency edge a) n (wordBits n m c)) ∧
    let bad := fun a : Draw n m c => ¬ Success (Graph.ofSimpleGraph H) edge a
    ∀ [DecidablePred bad], (Finset.univ.filter bad).card * n^c ≤ (2^drawBits n m 1 c)^m := by
  have hm : 2*m ≤ n*(n-1) := by
    have hE := H.card_edgeFinset_le_card_choose_two
    rw [← h.size,List.length_ofFn,Fintype.card_fin,Nat.choose_two_right] at hE
    omega
  exact theorem29_words h hn hm c

end RestorableShortestPaths.BFS.Word

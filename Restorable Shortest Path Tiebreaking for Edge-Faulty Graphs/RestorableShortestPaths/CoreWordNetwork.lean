import RestorableShortestPaths.CoreTheorem29
import RestorableShortestPaths.Sampler

/-!
# Bounded-word adjacency weights

This alternative constructor takes an array of m edge records and m
independent bounded uniform words. It pairs them in one scan and makes
two indexed adjacency insertions per record. The signed weights inserted
at the endpoints agree with the full signed incidence sum used for
Corollary 22, including arbitrary orientations of the input records.
-/

namespace RestorableShortestPaths.BFS.Word

open Randomized

universe u
variable {V : Type u} [DecidableEq V] {G : Graph V} {m n : Nat}
    {edge : Fin m → Arc V}

omit [DecidableEq V] in
theorem distinct (h : Presentation G (List.ofFn edge)) {i j : Fin m} (hne : i ≠ j) :
    ¬ SameEdge (edge i) (edge j) := by
  have hl {u v : Fin m} (huv : u < v) : ¬SameEdge (edge u) (edge v) := by
    have h₁ : u.val < (List.ofFn edge).length := by simp
    have h₂ : v.val < (List.ofFn edge).length := by simp
    have hh := List.pairwise_iff_getElem.mp h.unique u.val v.val h₁ h₂ huv
    simpa only [List.getElem_ofFn,Fin.eta] using hh
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hl hlt
  · exact fun he => hl hgt (sameEdge_symm he)

omit [DecidableEq V] in
theorem cover (h : Presentation G (List.ofFn edge)) : Incidence.Cover G edge := by
  intro s t ha
  obtain ⟨e,hm,he⟩ := h.cover ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
  exact ⟨_,he⟩

theorem incidence_entry (h : Presentation G (List.ofFn edge)) (a : Fin m → Int) (i : Fin m) :
    Incidence.delta edge a (edge i) = a i := by
  have hh := h.valid (edge i) (List.mem_ofFn.mpr ⟨_,rfl⟩)
  have hne : edge i ≠ (edge i).swap := fun he =>
    G.loopless ((show (edge i).1 = (edge i).2 from congrArg Prod.fst he) ▸ hh)
  unfold Incidence.delta
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [Ternary.direction,Ternary.indicator,hne]
  · intro j _ hj
    have hd := distinct h hj
    have h₁ : edge i ≠ edge j := fun he => hd (Or.inl he)
    have h₂ : edge i ≠ (edge j).swap := fun he => hd (Or.inr he)
    simp [Ternary.direction,Ternary.indicator,h₁,h₂]

theorem incidence_reverse (h : Presentation G (List.ofFn edge)) (a : Fin m → Int) (i : Fin m) :
    Incidence.delta edge a (edge i).swap = -a i := by
  rw [← incidence_entry h a i]
  simp only [Incidence.delta,Ternary.direction_swap,Int.mul_neg,Finset.sum_neg_distrib]

def records (edge : Fin m → Arc V) (a : Fin m → Int) : Records V :=
  List.ofFn fun i => (edge i,a i)

def fromWords (base : Int) (edge : Fin m → Arc V) (a : Fin m → Int) : Network V :=
  pack base (records edge a)

theorem represents (h : Presentation G (List.ofFn edge)) (a : Fin m → Int) (base : Int) :
    Represents G (perturbed base (Incidence.delta edge a)) (fromWords base edge a) := by
  intro x y d
  rw [fromWords,pack_mem]
  constructor
  · rintro ⟨e,c,hm,he⟩
    obtain ⟨i,hrec⟩ := List.mem_ofFn.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hrec
    have ha := h.valid (edge i) (List.mem_ofFn.mpr ⟨_,rfl⟩)
    refine ⟨sameEdge_adj (a := edge i) (e := (x,y)) (he.imp And.left And.left) ha,?_⟩
    unfold perturbed
    rcases he with ⟨he,rfl⟩ | ⟨he,rfl⟩
    · rw [he,incidence_entry h]
    · rw [he,incidence_reverse h]
  · rintro ⟨ha,rfl⟩
    obtain ⟨i,he⟩ := cover h ha
    refine ⟨edge i,a i,List.mem_ofFn.mpr ⟨_,rfl⟩,?_⟩
    unfold perturbed
    rcases he with he | he
    · exact Or.inl ⟨he,by rw [he,incidence_entry h]⟩
    · exact Or.inr ⟨he,by rw [he,incidence_reverse h]⟩

theorem record_count [Fintype V] (edge : Fin m → Arc V) (a : Fin m → Int) (base : Int) :
    volume (fromWords base edge a) = 2*m := by
  simp [fromWords,pack_volume,records]

/-- An unsigned sampled word uses b bits. A single shared shift d gives
the integer base 2^d. Both operations use an ordinary word for fixed c. -/
abbrev Draw (n m c : Nat) := Fin m → Fin (2^(drawBits n m 1 c))

def adjacency {c : Nat} (edge : Fin m → Arc (Fin n)) (a : Draw n m c) : Network (Fin n) :=
  fromWords (2^shiftBits n m 1 c) edge (rawLabel a)

end RestorableShortestPaths.BFS.Word

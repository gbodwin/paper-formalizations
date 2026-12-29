import Notes.Matrix
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

noncomputable section
namespace Notes
open Finset
open scoped Classical

abbrev Parts (V : Type*) := Finset (Finset V)
abbrev Pair (V : Type*) := Finset V × Finset V

variable {V : Type*}

def Separated (P : Parts V) := (↑P : Set (Finset V)).PairwiseDisjoint id

def Proper (P : Parts V) := Separated P ∧ ∀ U ∈ P, U.Nonempty

def Partition (P : Parts V) := Proper P ∧ ∀ x : V, ∃ U ∈ P, x ∈ U

def OnBlocks (B : Mat V V) (P : Parts V) (c : Pair V → ℝ) :=
  ∀ U ∈ P, ∀ W ∈ P, ∀ x ∈ U, ∀ y ∈ W, B x y = c (U,W)

theorem same_part {P : Parts V} (h : Separated P) {U W : Finset V}
    (hu : U ∈ P) (hw : W ∈ P) {x : V} (hx : x ∈ U) (hy : x ∈ W) : U = W := by
  by_contra ne
  exact disjoint_left.mp (h hu hw ne) hx hy

def Compatible (B : Mat V V) {ι : Type} (l : V → ι) :=
  ∀ x y x' y', l x = l x' → l y = l y' → B x y = B x' y'

theorem labels {k : ℕ} {B : Mat V V} (h : Cut k B) :
    ∃ (ι : Type) (_ : Fintype ι) (l : V → ι), Fintype.card ι ≤ 4^k ∧ Compatible B l := by
  induction h with
  | zero k =>
    exact ⟨Unit,inferInstance,fun _ => (),by simp; exact Nat.one_le_pow _ _ (by decide),fun _ _ _ _ _ _ => rfl⟩
  | @one a ha r =>
    obtain ⟨S,T,rfl⟩ := ha
    refine ⟨Bool × Bool,inferInstance,fun x => (decide (x ∈ S), decide (x ∈ T)),by simp,?_⟩
    intro x y u v hx hy
    have hs : x ∈ S ↔ u ∈ S := by simpa using congrArg Prod.fst hx
    have ht : y ∈ T ↔ v ∈ T := by simpa using congrArg Prod.snd hy
    simp [box,hs,ht]
  | @add i j a b _ _ ih jh =>
    obtain ⟨α,_,l,hl,cl⟩ := ih
    obtain ⟨β,_,r,hr,cr⟩ := jh
    refine ⟨α × β,inferInstance,fun x => (l x,r x),?_,?_⟩
    · rw [Fintype.card_prod, pow_add]
      exact Nat.mul_le_mul hl hr
    · intro x y u v hx hy
      rw [Matrix.add_apply, Matrix.add_apply,cl x y u v (congrArg Prod.fst hx) (congrArg Prod.fst hy),
          cr x y u v (congrArg Prod.snd hx) (congrArg Prod.snd hy)]
  | mono h _ ih =>
    obtain ⟨α,t,l,hl,cl⟩ := ih
    exact ⟨α,t,l,hl.trans (Nat.pow_le_pow_right (by decide) h),cl⟩

variable [Fintype V]

theorem refine_cut {k : ℕ} {B : Mat V V} (h : Cut k B) :
    ∃ P : Parts V, Partition P ∧ P.card ≤ 4^k ∧ ∃ c, OnBlocks B P c := by
  obtain ⟨ι,_,l,hl,cl⟩ := labels h
  let part (i : ι) := univ.filter fun x => l x = i
  let P := (univ.image l).image part
  have mem (U : Finset V) (hu : U ∈ P) : ∃ x, U = part (l x) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact ⟨x,rfl⟩
  have ne (U : Finset V) (hu : U ∈ P) : U.Nonempty := by
    obtain ⟨x,rfl⟩ := mem U hu
    exact ⟨x,by simp [part]⟩
  have eq (U : Finset V) (hu : U ∈ P) (x : V) (hx : x ∈ U) : U = part (l x) := by
    obtain ⟨y,rfl⟩ := mem U hu
    rw [(mem_filter.mp hx).2]
  refine ⟨P,⟨⟨?_,ne⟩,?_⟩,card_image_le.trans ((card_le_univ _).trans hl),?_⟩
  · intro U hu W hw hh
    apply disjoint_left.mpr
    intro x hx hy
    exact hh ((eq U hu x hx).trans (eq W hw x hy).symm)
  · intro x
    exact ⟨part (l x),mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _)),by simp [part]⟩
  · let c (p : Pair V) := if h : p.1 ∈ P ∧ p.2 ∈ P then
        B (ne _ h.1).choose (ne _ h.2).choose else 0
    refine ⟨c,?_⟩
    intro U hu W hw x hx y hy
    simp only [c, dite_eq_left (And.intro hu hw)]
    apply cl
    · have hh := (ne _ hu).choose_spec
      have hh := (congrArg (fun s => (ne _ hu).choose ∈ s) (eq U hu x hx)).mp hh
      exact (mem_filter.mp hh).2.symm
    · have hh := (ne _ hw).choose_spec
      have hh := (congrArg (fun s => (ne _ hw).choose ∈ s) (eq W hw y hy)).mp hh
      exact (mem_filter.mp hh).2.symm

def rect (A : Mat V V) (S T : Finset V) := ∑ x ∈ S, ∑ y ∈ T, A x y

theorem dot_box (A : Mat V V) (S T : Finset V) :
    (frob V V).dot (box S T) A = rect A S T := by
  change (∑ x, ∑ y, box S T x y * A x y) = _
  simp [box, ite_mul, ite_and, rect]

omit [Fintype V] in
theorem sum_parts {P : Parts V} (hp : Partition P) (S : Finset V) (f : V → ℝ) :
    ∑ U ∈ P, ∑ x ∈ U ∩ S, f x = ∑ x ∈ S, f x := by
  have d : (↑P : Set (Finset V)).PairwiseDisjoint (fun U => U ∩ S) := by
    intro U hu W hw h
    exact disjoint_left.mpr fun _ hx hy => h (same_part hp.1.1 hu hw
      (mem_inter.mp hx).1 (mem_inter.mp hy).1)
  have eq : P.biUnion (fun U => U ∩ S) = S := by
    ext x
    obtain ⟨U,hu,hx⟩ := hp.2 x
    exact ⟨fun h => by obtain ⟨_,_,h'⟩ := mem_biUnion.mp h; exact (mem_inter.mp h').2,
      fun hs => mem_biUnion.mpr ⟨_,hu,mem_inter.mpr ⟨hx,hs⟩⟩⟩
  rw [← sum_biUnion d, eq]

def estimate (P : Parts V) (c : Pair V → ℝ) (S T : Finset V) :=
  ∑ p ∈ P ×ˢ P, c p * (p.1 ∩ S).card * (p.2 ∩ T).card

omit [Fintype V] in
theorem representation {P : Parts V} (hp : Partition P) {B : Mat V V} {c : Pair V → ℝ}
    (hb : OnBlocks B P c) (S T : Finset V) : rect B S T = estimate P c S T := by
  rw [rect, ← sum_parts hp S, estimate, sum_product]
  refine sum_congr rfl fun U hu => ?_
  simp_rw [← sum_parts hp T (B _)]
  rw [sum_comm]
  refine sum_congr rfl fun W hw => ?_
  calc
    _ = ∑ _x ∈ U ∩ S, ∑ _y ∈ W ∩ T, c (U,W) := by
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      exact hb U hu W hw x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
    _ = _ := by simp; ring

def adj (G : SimpleGraph V) : Mat V V := G.adjMatrix ℝ

theorem adj_size (G : SimpleGraph V) [Nonempty V] : F (adj G) < (Fintype.card V : ℝ) := by
  change Real.sqrt (∑ x, ∑ y, adj G x y * adj G x y) < _
  apply (Real.sqrt_lt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) (by positivity)).mpr
  calc
    _ < ∑ _x : V, ∑ _y : V, (1 : ℝ) := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro x _
      apply sum_lt_sum
      · intro y _
        simp [adj,SimpleGraph.adjMatrix_apply]
        split <;> norm_num
      · exact ⟨x,mem_univ _,by simp [adj]⟩
    _ = _ := by simp [sq]

theorem box_size (S T : Finset V) : F (box S T) ≤ (Fintype.card V : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  change (∑ x, ∑ y, box S T x y * box S T x y) ≤ _
  calc
    _ ≤ ∑ _x : V, ∑ _y : V, (1 : ℝ) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      simp [box]
      split <;> norm_num
    _ = _ := by simp [sq]

theorem theorem7 (G : SimpleGraph V) [Nonempty V] {e : ℝ} (he : 0 < e) :
    ∃ P : Parts V, Partition P ∧ (P.card : ℝ) ≤ (4:ℝ) ^ (1/e^2 : ℝ) ∧
      ∃ c, ∀ S T, |rect (adj G) S T - estimate P c S T| < e * (Fintype.card V : ℝ)^2 := by
  obtain ⟨j,hj,B,hB,h⟩ := theorem4 (adj G) he
  obtain ⟨P,hp,hc,c,hb⟩ := refine_cut hB
  refine ⟨P,hp,?_,c,?_⟩
  · apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hj.le)
    rw [Real.rpow_natCast]
    exact_mod_cast hc
  intro S T
  rw [← representation hp hb, ← dot_box, ← dot_box, (frob V V).comm, (frob V V).comm (box S T) B,
    ← Geometry.sub, Geometry.comm]
  have hbox : Cut 1 (box S T) := by simpa using cut_one S T 1
  refine lt_of_le_of_lt ((frob V V).test (atomic (boxes V V)) hbox (adj G - B)) ?_
  calc
    _ ≤ e * F (adj G) * F (box S T) := mul_le_mul_of_nonneg_right h ((frob V V).size_nn _)
    _ ≤ e * F (adj G) * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_left (box_size S T) (mul_nonneg he.le ((frob V V).size_nn _))
    _ < e * (Fintype.card V : ℝ) * Fintype.card V :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (adj_size G) he) (by positivity)
    _ = _ := by ring
end Notes

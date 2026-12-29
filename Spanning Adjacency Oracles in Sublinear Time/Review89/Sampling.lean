import Spanning.Light
import Spanning.Paint

/-! PDF p. 18. Diagnostic for a single application of the three-stretch
algorithm with a fixed center assignment. The sampling law is the
project's independent clipped subsets, not independent edge bits. -/
namespace Spanning.Review89.Sampling
open Finset
variable {V : Type} [DecidableEq V]

/-- Multiply the single-row inclusion probability by the positive degree.
The two sides have been multiplied by the size of the uniform sample space. -/
theorem inclusion {E : Finset V} {x : V} (hx : x ∈ E) (k : ℕ) :
    E.card * ((draw E k).filter fun T => x ∈ T).card =
    (draw E k).card * min k E.card := by
  have miss : ((draw E k).filter fun T => x ∉ T) =
      (E.erase x).powersetCard (min k E.card) := by
    ext T
    simp only [draw,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨s,c⟩,z⟩
      exact ⟨fun y hy => mem_erase.mpr ⟨fun e => z (e ▸ hy),s hy⟩,c⟩
    · rintro ⟨s,c⟩
      exact ⟨⟨s.trans (erase_subset ..),c⟩,fun h => (mem_erase.mp (s h)).1 rfl⟩
  have total := card_filter_add_card_filter_not (fun T => x ∈ T) (s:=draw E k)
  rw [miss,card_powersetCard,card_erase_of_mem hx] at total
  generalize hit : ((draw E k).filter fun T => x ∈ T).card = a at *
  rw [draw,card_powersetCard] at total ⊢
  have pos := card_pos.mpr (show E.Nonempty from ⟨x,hx⟩)
  generalize b : min k E.card = t at *
  generalize E.card = d at *
  cases d with
  | zero => omega
  | succ d =>
    cases t with
    | zero => simp at total; simp [total]
    | succ t =>
      rw [Nat.choose_succ_succ] at total
      change a + d.choose (t+1) = d.choose t + d.choose (t+1) at total
      rw [Nat.add_right_cancel total]
      exact Nat.add_one_mul_choose_eq _ _

variable {n r j : ℕ} {G : Graph (Vertex n)} {c : Vertex n → Vertex n}
  {A : Finset (Vertex n)} {w : Vertex n → Finset (Vertex n)}

def good (G : Graph (Vertex n)) (c : Vertex n → Vertex n) (r : ℕ)
    (w : Vertex n → Finset (Vertex n)) :=
  ∀ v a, (fiber G c v a).Nonempty → (nb G v).card ≤ r*(fiber G c v a).card →
    ¬Disjoint (w v) (fiber G c v a)

open Classical in
theorem tail (G : Graph (Vertex n)) (c : Vertex n → Vertex n) (rp : 0 < r) (j : ℕ) :
    2^j * ((pool G (r*j)).filter fun w => ¬good G c r w).card ≤
    n^2 * (pool G (r*j)).card := by
  classical
  let I := (univ : Finset (Vertex n × Vertex n)).filter fun p =>
    (fiber G c p.1 p.2).Nonempty ∧ (nb G p.1).card ≤ r*(fiber G c p.1 p.2).card
  let sets := fun p : Vertex n × Vertex n => missed G c (r*j) p.1 p.2
  have sub : ((pool G (r*j)).filter fun w => ¬good G c r w) ⊆ I.biUnion sets := by
    intro w h
    obtain ⟨a,b⟩ := mem_filter.mp h
    unfold good at b
    push Not at b
    obtain ⟨v,x,l,d,z⟩ := b
    exact mem_biUnion.mpr ⟨(v,x),mem_filter.mpr ⟨mem_univ _,l,d⟩,mem_filter.mpr ⟨a,z⟩⟩
  have b (p) (hp : p ∈ I) : 2^j * (sets p).card ≤ (pool G (r*j)).card :=
    pair_miss c _ _ rp (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2 j
  have size : I.card ≤ n^2 := by simpa [pow_two,Vertex] using card_le_univ I
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans
    ((finite_union I sets b).trans (Nat.mul_le_mul_right _ size))

def small (G : Graph (Vertex n)) (c : Vertex n → Vertex n) (r : ℕ) (v a : Vertex n) :=
  if r*(fiber G c v a).card < (nb G v).card then
    (fiber G c v a).image (fun y => (v,y)) else ∅

theorem count (G : Graph (Vertex n)) (c : Vertex n → Vertex n) (r : ℕ)
    (A : Finset (Vertex n)) :
    r*(univ.biUnion fun v => A.biUnion (small G c r v)).card ≤
    A.card * Scan.volume G := by
  apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
  rw [mul_sum,Scan.volume,mul_sum]
  apply sum_le_sum
  intro v _
  have per (a) (_ : a ∈ A) : r*(small G c r v a).card ≤ (nb G v).card := by
    unfold small
    split
    · exact (Nat.mul_le_mul_left r card_image_le).trans (by omega)
    · simp
  exact finite_union A _ per

noncomputable def output (G : Graph (Vertex n)) (c : Vertex n → Vertex n)
    (w : Vertex n → Finset (Vertex n)) :=
  let R := build G .three c (stream w)
  G.filter fun e => e ∈ R.edges ∨ (c e.1 ≠ c e.2 ∧
    (e.1,c e.2) ∉ R.dict ∧ (e.2,c e.1) ∉ R.dict)

theorem upper (s : Simple G) (ha : ∀ v, c v ∈ A) (ok : w ∈ pool G (r*j))
    (h : good G c r w) :
    r*(output G c w).card ≤ r*(n+n*A.card)+A.card*Scan.volume G := by
  let R := build G .three c (stream w)
  have sub : output G c w ⊆ R.edges ∪
      (univ.biUnion fun v => A.biUnion (small G c r v)) := by
    intro e he
    obtain ⟨g,saved|⟨ne,absent,_⟩⟩ := mem_filter.mp he
    · exact mem_union_left _ saved
    have f : e.2 ∈ fiber G c e.1 (c e.2) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inl g⟩,rfl⟩
    have lt : r*(fiber G c e.1 (c e.2)).card < (nb G e.1).card := by
      by_contra! b
      obtain ⟨z,hz,hf⟩ := not_disjoint_iff.mp (h e.1 (c e.2) ⟨_,f⟩ b)
      have eq := (mem_filter.mp hf).2
      apply absent
      rw [← eq]
      apply scanned_three _ _ _ (in_stream.mpr hz)
      rwa [eq]
    refine mem_union_right _ (mem_biUnion.mpr ⟨e.1,mem_univ _,
      mem_biUnion.mpr ⟨c e.2,ha _,?_⟩⟩)
    rw [small,ite_eq_left lt]
    exact mem_image.mpr ⟨e.2,f,rfl⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))).trans
  rw [mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (saved_three s
    (build_ok _ _ _ _ (stream_ok ok)) ha)) (count ..)

open Classical in
theorem page18 (s : Simple G) (ha : ∀ v, c v ∈ A) (rp : 0 < r) (j : ℕ) :
    2^j * ((pool G (r*j)).filter fun w =>
      r*(n+n*A.card)+A.card*Scan.volume G < r*(output G c w).card).card ≤
      n^2 * (pool G (r*j)).card := by
  classical
  apply le_trans _ (tail G c rp j)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w hw
  obtain ⟨ok,bad⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨ok,fun h => (not_lt.mpr (upper s ha ok h)) bad⟩

/-- When r=√n, D≥r and δ times the center count is ≤nL, this
reads |H|≤3L n^(3/2)D/δ on the same good event. -/
theorem density {δ L : ℕ} (s : Simple G) (ha : ∀ v, c v ∈ A)
    (ok : w ∈ pool G (r*j)) (h : good G c r w)
    (band : r*n ≤ Scan.volume G) (d : δ ≤ n*L) (centers : δ*A.card ≤ n*L) :
    δ*r*(output G c w).card ≤ 3*(n*L)*Scan.volume G := by
  have term (b : ℕ) (l : b ≤ n*L) :
      b*(r*n) ≤ n*L*Scan.volume G := Nat.mul_le_mul l band
  rw [mul_assoc δ]
  apply (Nat.mul_le_mul_left δ (upper s ha ok h)).trans
  linarith only [term δ d,term _ centers,Nat.mul_le_mul_right (Scan.volume G) centers]

end Spanning.Review89.Sampling

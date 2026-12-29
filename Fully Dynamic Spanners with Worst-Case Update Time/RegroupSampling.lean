import RegroupScale
import DynamicSpanners.Buffered.Copies
namespace DynamicSpanners.Regroup
open Finset Buffered
open scoped Classical
variable {V : Type*} [LinearOrder V] [Fintype V]

theorem reliable_book (F : Book V) (x d : ℕ) :
    Reliable V x F.card (fun xs => Hit d F (seed x xs d)) := by
  let R := fun (u : Block V) (xs : List V) => d < u.2.card →
    (u.2 ∩ seed x xs d).Nonempty
  have h (u : Block V) : Reliable V x 1 (R u) := by
    by_cases big : d < u.2.card
    · let t := x * (Fintype.card V + 1)
      have len : draws (Fintype.card V) x d ≤ t :=
        Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.div_le_self ..))
      have sub : bad (tapes V t) (R u) ⊆
          misses u.2 (draws (Fintype.card V) x d) t := by
        intro xs e
        have memBad (P : List V → Prop) (h : xs ∈ bad (tapes V t) P) : xs ∈ tapes V t ∧ ¬P xs := mem_filter.mp h
        obtain ⟨a,b⟩ := memBad _ e
        exact mem_filter.mpr ⟨a,disjoint_left.mpr fun v hv hu =>
          b (fun _ => ⟨v,mem_inter.mpr ⟨hu,hv⟩⟩)⟩
      unfold Reliable
      dsimp only
      rw [Nat.one_mul]
      exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (miss_rate _ d x t big len)
    · simp [bad,Reliable,R,big]
  have z := reliable_all F R h
  rw [Nat.mul_one] at z
  exact z


variable (E : ℕ → V × V) (d x B : ℕ)
def Success (F : Book V) (t : ℕ) (us : List (List V)) :=
  (∃ xs ∈ us, debt E (draws (Fintype.card V) x d) B xs t = 0) ∧
    ∀ xs ∈ us, Hit d F (seed x xs d)

theorem reliability (F : Book V) (t b r q N : ℕ) (ht : t < 2^b)
    (pos : 0 < B) (work : q * (b * (4*draws (Fintype.card V) x d)) ≤ B)
    (amp : 2*N ≤ q^r) (hit : 2*N*(r*F.card) ≤ 2^x) :
    let U := copies (tapes V (x * (Fintype.card V + 1))) r
    N * (bad U (Success E d x B F t)).card ≤ U.card := by
  intro U
  let n := Fintype.card V
  let T := tapes V (x*(n+1))
  let D := fun xs => 0 < debt E (draws n x d) B xs t
  let P := fun xs => Hit d F (seed x xs d)
  let C := U.filter fun us => ∀ xs ∈ us, D xs
  let A := bad U fun us => ∀ xs ∈ us, P xs
  have once : q * (T.filter D).card ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm]
    refine (Nat.mul_le_mul_left _ (queue_bound E (draws n x d) B (x*(n+1)) t b ht)).trans ?_
    rw [← Nat.mul_assoc b,← Nat.mul_assoc q]
    exact Nat.mul_le_mul_right _ work
  have late : 2*N*C.card ≤ U.card :=
    (Nat.mul_le_mul_right _ amp).trans (all_late (D := D) (q := q) (T := T) once r)
  have wrong : 2*N*A.card ≤ U.card := by
    have a := any_wrong (reliable_book F x d) r
    by_cases h : 0 < r*F.card
    · apply Nat.le_of_mul_le_mul_left _ h
      rw [← Nat.mul_assoc,Nat.mul_comm (r*F.card)]
      exact (Nat.mul_le_mul_right _ hit).trans a
    · have z : r*F.card = 0 := by omega
      change 2^x*A.card ≤ r*F.card*U.card at a
      rw [z,Nat.zero_mul] at a
      have zero : A.card = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left a
        (Nat.pow_pos (by decide : 0 < 2)))
      rw [zero,Nat.mul_zero]; exact Nat.zero_le _
  have sub : bad U (Success E d x B F t) ⊆ C ∪ A := by
    intro us h
    obtain ⟨mem,no⟩ := mem_bad_iff.mp h
    by_cases yes : ∀ xs ∈ us, P xs
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem,fun xs m =>
        Nat.pos_of_ne_zero fun z => no ⟨⟨xs,m,z⟩,yes⟩⟩))
    · exact mem_union.mpr (.inr (mem_bad_iff.mpr ⟨mem,yes⟩))
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))).trans
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at late wrong
  omega


/-- Use one tape for the pooled pair table in a layer and its child.
This selector reads only the scalar service counters. -/
noncomputable def select (t : ℕ) (us : List (List V)) :=
  (us.find? (fun xs => decide (debt E (draws (Fintype.card V) x d) B xs t = 0))).getD []

theorem selected {F : Book V} {t : ℕ} {us : List (List V)}
    (yes : Success E d x B F t us) :
    let xs := select E d x B t us
    debt E (draws (Fintype.card V) x d) B xs t = 0 ∧ Hit d F (seed x xs d) := by
  induction us with
  | nil => simp [Success] at yes
  | cons y ys ih =>
    by_cases ok : debt E (draws (Fintype.card V) x d) B y t = 0
    · simpa [select,ok] using yes.2 y (List.mem_cons_self ..)
    · have h : Success E d x B F t ys := by
        refine ⟨?_,fun z m => yes.2 z (List.mem_cons_of_mem _ m)⟩
        obtain ⟨z,m,w⟩ := yes.1
        rcases List.mem_cons.mp m with rfl | a
        · exact False.elim (ok w)
        · exact ⟨z,a,w⟩
      simpa [select,ok] using ih h

end DynamicSpanners.Regroup

import Better.Delete

namespace Better.Delete
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Count candidate vertex pairs in each round, before short circuiting.
Every actual adjacency lookup is among these pairs. -/
def slots (A : Edges V) (x : V) (k : ℕ) : ℕ :=
  (List.range k).foldl (fun z i => z + (univ ×ˢ front A x i : Finset (V × V)).card) 0

theorem slots_step (A : Edges V) (x : V) (k : ℕ) :
    slots A x (k+1) = slots A x k + (univ ×ˢ front A x k : Finset (V × V)).card := by
  simp only [slots,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem slots_bound (A : Edges V) (x : V) (i : ℕ) :
    slots A x i ≤ i*(Fintype.card V)^2 := by
  induction i with
  | zero => simp [slots]
  | succ i ih =>
    rw [slots_step,card_product,card_univ,Nat.succ_mul]
    exact Nat.add_le_add ih (by rw [sq]; exact Nat.mul_le_mul_left _ (card_le_univ _))

def testWork (A B : Edges V) (P : Finset (V × V)) : ℕ :=
  ∑ z ∈ P ×ˢ range (Fintype.card V+1), (slots A z.1.1 z.2 + slots B z.1.1 z.2)

theorem testWork_bound (A B : Edges V) (P : Finset (V × V)) :
    testWork A B P ≤ P.card*(Fintype.card V+1)*(2*(Fintype.card V)^3) := by
  let n := Fintype.card V
  unfold testWork
  calc
    _ ≤ ∑ _z ∈ P ×ˢ range (n+1), 2*n^3 := by
      apply sum_le_sum
      intro z hz
      have zi : z.2 ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hz).2)
      have lim (T : Edges V) : slots T z.1.1 z.2 ≤ n*n^2 :=
        (slots_bound T _ _).trans (Nat.mul_le_mul_right _ zi)
      exact (Nat.add_le_add (lim A) (lim B)).trans (by ring_nf; exact le_rfl)
    _ = _ := by rw [sum_const,card_product,card_range,smul_eq_mul]

/-- A costed semantics following the very same decisions as sweep. -/
def metered (A : Edges V) (P : Finset (V × V)) (B : Edges V) (es : List (Sym2 V)) :
    Edges V × ℕ :=
  es.foldr (fun e (rest : Edges V → Edges V × ℕ) D =>
    let C := D.erase e
    let tail := rest (if passes A C P then C else D)
    (tail.1, testWork A C P + tail.2)) (fun D => (D,0)) B

theorem metered_step (A : Edges V) (P : Finset (V × V)) (B : Edges V) (e : Sym2 V)
    (es : List (Sym2 V)) :
    metered A P B (e::es) =
    let C := B.erase e
    let tail := metered A P (if passes A C P then C else B) es
    (tail.1, testWork A C P + tail.2) := rfl

theorem metered_spec (A B : Edges V) (P : Finset (V × V)) (es : List (Sym2 V)) :
    (metered A P B es).1 = sweep A P B es ∧
    (metered A P B es).2 ≤ es.length * (P.card*(Fintype.card V+1)*(2*(Fintype.card V)^3)) := by
  induction es generalizing B with
  | nil => simp [metered,sweep]
  | cons e es ih =>
    rw [metered_step,sweep_step,List.length_cons,Nat.succ_mul,add_comm (es.length*_)]
    exact ⟨(ih _).1,Nat.add_le_add (testWork_bound _ _ _) (ih _).2⟩

theorem runtime (es : List (Sym2 V)) (P : Finset (V × V)) :
    let res := metered es.toFinset P es.toFinset es
    res.1 = output es P ∧ res.2 ≤ 2*es.length*P.card*(Fintype.card V+1)*(Fintype.card V)^3 := by
  obtain ⟨eq,le⟩ := metered_spec es.toFinset es.toFinset P es
  exact ⟨eq,le.trans (by ring_nf; exact le_rfl)⟩
end Better.Delete

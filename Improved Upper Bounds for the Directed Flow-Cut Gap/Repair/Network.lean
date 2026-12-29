import Repair.Optimize
namespace Directed.Difference
open Finset Potential
abbrev Node (V : Type) := Option (V ⊕ V)
variable {V : Type} [LinearOrder V] [Fintype V] (G : V → V → Prop) [DecidableRel G]
    (U : Finset V) (a b : V) (B : ℚ)

def pre (x : V) : Node V := some (.inl x)
def post (x : V) : Node V := some (.inr x)
def ids (V : Type) [LinearOrder V] [Fintype V] :=
  let l := (univ : Finset V).sort (· ≤ ·)
  none :: (l.map pre ++ l.map post)

theorem ids_all (i : Node V) : i ∈ ids V := by
  rcases i with _|x|x <;> simp [ids,pre,post]

@[instance_reducible] def ordering : LinearOrder (Node V) :=
  letI : BEq (Node V) := ⟨fun x y => decide (x=y)⟩
  letI : LawfulBEq (Node V) := by constructor; intros; exact of_decide_eq_true (by assumption)
  LinearOrder.lift' (fun i => (ids V).idxOf i)
    (fun x _ => (List.idxOf_inj (ids_all x)).mp)

def matrix : Node V → Node V → ℚ
  | none, some (.inl i) => limit G a i
  | some (.inl i), none => if i=b then -1 else 0
  | some (.inl i), some (.inr j) => if i=j then 4*B else 1+4*B
  | some (.inr i), some (.inl j) => if i=j ∨ i ∈ U ∧ G i j then 0 else 1+4*B
  | _,_ => 1+4*B

def encode (x d : V → ℚ) : Node V → ℚ
  | none => 0
  | some (.inl i) => d i
  | some (.inr i) => d i + x i

def costOf (y : Node V → ℚ) (i : V) := y (post i) - y (pre i)
def labelOf (y : Node V → ℚ) (i : V) := y (pre i) - y none

omit [Fintype V] in
theorem forward {x d : V → ℚ} (h : Shape G U a b B x d) (hb : 0 ≤ B) :
    Fits (matrix G U a b B) (encode x d) := by
  have hi (i) : d i ≤ 1 := (h.start i).trans (by unfold limit; split <;> norm_num)
  have span (j) : 0 ≤ encode x d j ∧ encode x d j ≤ 1+4*B := by
    rcases j with _|i|i
    · simp only [encode]; constructor <;> linarith
    · exact ⟨h.nn i,by change d i ≤ _; linarith [hi i]⟩
    simp only [encode]
    constructor <;> linarith [h.nn i,h.lo i,hi i,h.cap i]
  intro u v
  by_cases std : matrix G U a b B u v = 1+4*B
  · linarith [(span u).1,(span v).2]
  rcases u with _|i|i <;> rcases v with _|j|j <;> simp only [matrix,encode] at std ⊢ <;> try contradiction
  · simpa using h.start j
  · split
    next e => subst i; linarith [h.last]
    simpa using h.nn i
  · split at std
    next e =>
      subst j
      simp only [↓reduceIte]
      linarith [h.cap i]
    contradiction
  split at std
  next e =>
    rw [ite_eq_left e,add_zero]
    rcases e with rfl|⟨m,g⟩
    · linarith [h.lo i]
    exact h.arc i j m g
  contradiction

omit [Fintype V] in
theorem backward {y : Node V → ℚ} (h : Fits (matrix G U a b B) y) :
    Shape G U a b B (costOf y) (labelOf y) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_,fun i j m g => ?_,?_⟩
  · apply sub_nonneg.mpr
    simpa [post,pre,matrix] using h (post i) (pre i)
  · apply sub_le_iff_le_add'.mpr
    simpa [pre,post,matrix] using h (pre i) (post i)
  · apply sub_nonneg.mpr
    have u := h (pre i) none
    simp only [pre,matrix] at u ⊢
    split at u <;> linarith
  · apply sub_le_iff_le_add'.mpr
    exact h none (pre i)
  · have u := h (post i) (pre j)
    simp [pre,post,matrix,m,g] at u
    unfold labelOf costOf post pre
    linarith
  have u := h (pre b) none
  simp [pre,matrix] at u
  unfold labelOf pre
  linarith
end Directed.Difference

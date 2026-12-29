import Mathlib.Data.Finset.Powerset
import PathDiscrepancy.Ladder
import PathDiscrepancy.Trace
/-! Appendix A, Theorem A.1. Both starts, plus the two paths with no
switches. Endpoint orientation is irrelevant for the unordered sums.
The vertex version reads the same columns on a line graph path. -/
namespace PathDiscrepancy.Ladder
open Finset Ordered
def family (n : ℕ) (F : Finset (Finset ℕ)) : Finset (List V) :=
  ((insert ∅ F) ×ˢ (univ : Finset Bool)).image (fun e => path e.1 e.2 n)

theorem size (n : ℕ) (F : Finset (Finset ℕ)) : (family n F).card ≤ 2*(F.card+1) := by
  apply card_image_le.trans
  rw [card_product,card_univ,Fintype.card_bool,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (card_insert_le _ _)

theorem valid {n : ℕ} {F : Finset (Finset ℕ)} {p : List V} (hp : p ∈ family n F) :
    p.Nodup ∧ p.IsChain grid ∧ ∀ u ∈ p, u.1 < n := by
  obtain ⟨⟨X,s⟩,_,rfl⟩ := mem_image.mp hp
  exact ⟨(simple X s n).1,walk _ _ _,(simple X s n).2⟩

def line (a b : Sym2 V) := a ≠ b ∧ ∃ v, v ∈ a ∧ v ∈ b

theorem companion (p : List V) (nd : p.Nodup) :
    (Edges.edges p).Nodup ∧ (Edges.edges p).IsChain line := by
  refine ⟨Edges.simple nd,?_⟩
  induction p using List.twoStepInduction with
  | nil => exact .nil
  | singleton => exact .nil
  | cons_cons x y p _ ih =>
    cases p with
    | nil => exact .singleton _
    | cons z t =>
      have fresh := (List.nodup_cons.mp (Edges.simple nd)).1
      exact List.isChain_cons_cons.mpr
        ⟨⟨fun e => fresh (List.mem_cons.mpr (.inl e)),y,by simp [Edges.key],by simp [Edges.key]⟩,
         ih y nd.tail⟩

theorem edge_cost (c : Sym2 V → Bool) (p : List V) :
    cost (weight c) p = score c (Edges.edges p) := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y t _ ih =>
    change weight c x y + cost (weight c) (y::t) = weight c x y + score c (Edges.edges (y::t))
    rw [ih]

theorem sum_path (c : Sym2 V → Bool) (X : Finset ℕ) (s : Bool) (n : ℕ) :
    value c X s n = ∑ e ∈ Edges.row (path X s n), sign (c e) := by
  rw [value,edge_cost,score,← List.sum_toFinset _ (Edges.simple (simple X s n).1)]
  rfl

def hard (n : ℕ) (F : Finset (Finset ℕ)) (d : ℤ) :=
  ∀ c : ℕ → Bool, ∃ X ∈ F, d ≤ |linearAnswer (range n) X c|

theorem embed {n : ℕ} {F : Finset (Finset ℕ)} {d : ℤ} (h : hard n F d)
    (c : Sym2 V → Bool) :
    ∃ p ∈ family n F, (Edges.edges p).IsChain line ∧ (Edges.edges p).Nodup ∧
      d ≤ 2 * |∑ e ∈ Edges.row p, sign (c e)| := by
  obtain ⟨X,hx,lb⟩ := h (rung c)
  have present : ∀ Y ∈ insert ∅ F, ∀ s, path Y s n ∈ family n F :=
    fun Y hy s => mem_image.mpr ⟨(Y,s),mem_product.mpr ⟨hy,mem_univ _⟩,rfl⟩
  let imbalance := fun p => |∑ e ∈ Edges.row p, sign (c e)|
  obtain ⟨p,hp,maxim⟩ := exists_max_image (family n F) imbalance
    ⟨_,present X (mem_insert_of_mem hx) true⟩
  have top : ∀ Y ∈ insert ∅ F, ∀ s, |value c Y s n| ≤ imbalance p := by
    intro Y hy s
    rw [sum_path]
    exact maxim _ (present Y hy s)
  have a := top X (mem_insert_of_mem hx) true
  have b := top X (mem_insert_of_mem hx) false
  have t := top ∅ (mem_insert_self _ _) true
  have z := top ∅ (mem_insert_self _ _) false
  obtain ⟨nd,chain⟩ := companion p (valid hp).1
  refine ⟨p,hp,chain,nd,lb.trans ?_⟩
  change _ ≤ 2 * imbalance p
  have eq := twins c X n
  rw [abs_le] at a b t z ⊢
  omega

theorem exponential (n : ℕ) :
    hard n (range n).powerset ((n:ℤ) / 2) := by
  intro c
  let P := (range n).filter (fun i => c i = true)
  let M := (range n).filter (fun i => ¬c i = true)
  have sizes : P.card + M.card = n := by
    simpa only [card_range] using card_filter_add_card_filter_not (s := range n) (fun i => c i = true)
  have pos : linearAnswer (range n) P c = P.card := by
    rw [linearAnswer_eq,inter_eq_right.mpr (filter_subset _ _)]
    calc
      _ = ∑ _ ∈ P, (1:ℤ) := sum_congr rfl (fun i hi => by simp [sign,(mem_filter.mp hi).2])
      _ = _ := by simp
  have neg : linearAnswer (range n) M c = -(M.card:ℤ) := by
    rw [linearAnswer_eq,inter_eq_right.mpr (filter_subset _ _)]
    calc
      _ = ∑ _ ∈ M, (-1:ℤ) := sum_congr rfl (fun i hi => by simp [sign,(mem_filter.mp hi).2])
      _ = _ := by simp
  by_cases h : M.card ≤ P.card
  · exact ⟨P,mem_powerset.mpr (filter_subset _ _),by rw [pos,abs_of_nonneg (by omega)]; omega⟩
  exact ⟨M,mem_powerset.mpr (filter_subset _ _),by rw [neg,abs_of_nonpos (by omega)]; omega⟩

end PathDiscrepancy.Ladder

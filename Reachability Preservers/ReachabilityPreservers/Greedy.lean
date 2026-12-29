import ReachabilityPreservers.Search
import Mathlib.Data.Finset.Sort
namespace ReachabilityPreservers.Search
open Finset
variable {V ι : Type*} [LinearOrder V] [Fintype V] [Nonempty V]

def select (w : V → ℕ) : V :=
  (univ.filter (fun x => ∀ y, w y ≤ w x)).min' (by
    obtain ⟨x,h,b⟩ := exists_max_image univ w univ_nonempty
    exact ⟨x,mem_filter.mpr ⟨h,fun y => b y (mem_univ y)⟩⟩)

theorem selected (w : V → ℕ) (v : V) : w v ≤ w (select w) := by
  have h : select w ∈ univ.filter (fun x => ∀ y, w y ≤ w x) := min'_mem _ _
  exact (mem_filter.mp h).2 v

def batch (T : ι → Finset V) : ℕ → Finset ι → Finset V
  | 0, _ => ∅
  | k+1, P =>
    let w := select fun v => (P.filter (fun i => v ∈ T i)).card
    insert w (batch T k (P.filter (fun i => w ∉ T i)))

theorem batch_spec (T : ι → Finset V) (P : Finset ι) (k : ℕ) :
    (batch T k P).card ≤ k ∧
    ∀ v : V, (k+1) * ((leftOver T P (batch T k P)).filter (fun i => v ∈ T i)).card ≤ P.card := by
  classical
  induction k generalizing P with
  | zero =>
    rw [batch]
    refine ⟨by simp,fun v => ?_⟩
    rw [zero_add,one_mul]
    exact card_le_card ((filter_subset _ _).trans (filter_subset _ _))
  | succ k ih =>
    let score := fun v => (P.filter (fun i => v ∈ T i)).card
    let w := select score
    let Q := P.filter (fun i => w ∉ T i)
    let R := batch T k Q
    have e : batch T (k+1) P = insert w R := rfl
    rw [e]
    obtain ⟨hR,hr⟩ := ih Q
    refine ⟨(card_insert_le _ _).trans (Nat.succ_le_succ hR),fun v => ?_⟩
    have eq : leftOver T P (insert w R) = leftOver T Q R := by
      ext i
      simp [leftOver,misses,Q,and_assoc]
    rw [eq,add_mul,one_mul]
    have le : ((leftOver T Q R).filter (fun i => v ∈ T i)).card ≤
        (P.filter (fun i => w ∈ T i)).card := by
      apply le_trans _ (selected score v)
      exact card_le_card fun i hi => by
        obtain ⟨h1,h2⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h1).1).1,h2⟩
    apply (Nat.add_le_add (hr v) le).trans
    rw [add_comm]
    exact (card_filter_add_card_filter_not (s := P) (fun i => w ∈ T i)).le

theorem hits (T : ι → Finset V) (P : Finset ι) (k : ℕ) :
    (batch T k P).card ≤ k ∧
      (k+1) * (∑ i ∈ leftOver T P (batch T k P), (T i).card) ≤ Fintype.card V * P.card := by
  obtain ⟨hR,h⟩ := batch_spec T P k
  refine ⟨hR,?_⟩
  rw [sum_incidence,mul_sum]
  simpa using sum_le_sum (s := univ) (fun v _ => h v)

def rest (T : ι → Finset V) (P : Finset ι) (R : Finset V) :=
  P.filter fun i => ∀ v ∈ R, v ∉ T i

omit [Nonempty V] in
theorem rest_eq (T : ι → Finset V) (P : Finset ι) (R : Finset V) :
    rest T P R = leftOver T P R := by ext; simp [rest,leftOver,misses]

def phases (T : ι → Finset V) (r : ℕ) : ℕ → Finset ι → Finset V
  | 0, _ => ∅
  | L+1, P =>
    let R := batch T r P
    phases T r L (rest T P R) ∪ R

theorem phases_spec (T : ι → Finset V) (k r L : ℕ) (hk : 0 < k)
    (hr : 2 * Fintype.card V ≤ (r+1) * k)
    (P : Finset ι) (small : P.card < 2^L) (fat : ∀ i ∈ P, k ≤ (T i).card) :
    (phases T r L P).card ≤ r * L ∧ ∀ i ∈ P, ∃ v ∈ phases T r L P, v ∈ T i := by
  classical
  induction L generalizing P with
  | zero =>
    simp only [pow_zero] at small
    have eq : P = ∅ := card_eq_zero.mp (by omega)
    simp [phases,eq]
  | succ L ih =>
    let R := batch T r P
    obtain ⟨hR,b⟩ := hits T P r
    let Q := leftOver T P R
    have f : ∀ i ∈ Q, k ≤ (T i).card := fun i hi => fat i (mem_filter.mp hi).1
    have t : Q.card * k ≤ ∑ i ∈ Q, (T i).card := by
      simpa using sum_le_sum (s := Q) f
    have q : Q.card < 2^L := by
      by_cases hv : Fintype.card V = 0
      · have e : Q = ∅ := eq_empty_of_forall_notMem fun i hi =>
          (show k ≤ 0 from (f i hi).trans ((card_le_univ _).trans hv.le)).not_gt hk
        simp [e]
      have a : Fintype.card V * (Q.card * 2) ≤ Fintype.card V * P.card := by
        calc
          _ = Q.card * (2 * Fintype.card V) := by ring
          _ ≤ Q.card * ((r+1)*k) := Nat.mul_le_mul_left _ hr
          _ = (r+1) * (Q.card * k) := by ring
          _ ≤ _ := (Nat.mul_le_mul_left _ t).trans b
      rw [pow_succ] at small
      have := Nat.le_of_mul_le_mul_left a (Nat.pos_of_ne_zero hv)
      omega
    let U := phases T r L Q
    obtain ⟨hu,w⟩ := ih Q q f
    rw [phases]
    simp only [rest_eq]
    refine ⟨(card_union_le U R).trans (by rw [mul_add,mul_one]; exact Nat.add_le_add hu hR),fun i hi => ?_⟩
    by_cases h : i ∈ Q
    · obtain ⟨v,a,b⟩ := w i h
      exact ⟨v,mem_union_left _ a,b⟩
    by_contra hn
    exact h (mem_filter.mpr ⟨hi,fun v hv u => hn ⟨v,mem_union_right _ hv,u⟩⟩)

end ReachabilityPreservers.Search

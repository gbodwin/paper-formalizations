import Spanning.Kernel

/-! State-specific distribution of a vertex trial. Bins are chosen using
their actual header weights, then held fixed while vertices are rejected. -/
namespace Spanning.Sampling
open Finset

structure Lottery (A : Type) where
  edges : Finset A
  bins : Finset ℕ
  w : ℕ → ℚ
  accept : ℕ → ℚ
  propose : ℕ → A → ℚ
  keep : A → ℚ
  wpos : ∀ i ∈ bins, 0 ≤ w i
  wsum : ∑ i ∈ bins, w i = 1
  inner : ∀ i ∈ bins, 1/2 ≤ accept i ∧ accept i ≤ 1
  nonneg : ∀ i ∈ bins, ∀ e ∈ edges, 0 ≤ propose i e
  distrib : ∀ i ∈ bins, ∑ e ∈ edges, propose i e = 1
  correction : ∀ e ∈ edges, 1/2 ≤ keep e ∧ keep e ≤ 1
  unif : ∃ p : ℚ, ∀ e ∈ edges,
    (∑ i ∈ bins, w i * propose i e) * keep e = p / edges.card ∧
      ∑ f ∈ edges, (∑ i ∈ bins, w i * propose i f) * keep f = p

variable {n : ℕ} {I : Input n} {s : State (Vertex n)} {b L : ℕ}
  {a : Index (Vertex n)}

theorem bin_lt (large : n ≤ 2^L) {i : ℕ} (hi : i ∈ indices (vertices s b) I.degree) :
    i < L := by
  obtain ⟨x,m,rfl⟩ := mem_image.mp hi
  exact Nat.log_lt_of_lt_pow (mem_filter.mp m).2 ((I.degree_small x).trans_le large)

theorem bin_pos (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    {i : ℕ} (hi : i ∈ indices (vertices s b) I.degree) : 0 < groupProb a L i := by
  have small : ∀ x ∈ vertices s b, I.degree x < 2^L := fun x _ =>
    (I.degree_small x).trans_le large
  rw [ok.group_mass small (bin_lt large hi)]
  have live := (band_of_index hi).live
  obtain ⟨x,hx⟩ := live
  obtain ⟨h,ne,_⟩ := mem_group.mp hx
  have p : 0 < I.degree x := Nat.pos_of_ne_zero ne
  have z : ∀ S : Finset (Vertex n), x ∈ S → (0:ℚ) < total S I.degree := by
    intro S mem
    exact_mod_cast p.trans_le (single_le_sum (f := I.degree) (fun _ _ => Nat.zero_le _) mem)
  exact div_pos (z _ hx) (z _ h)

theorem bin_sum (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    (live : (State.pool I.graph s b).Nonempty) :
    ∑ i ∈ indices (vertices s b) I.degree, groupProb a L i = 1 := by
  rw [sum_congr rfl (fun _ hi => (row_total ok large (bin_lt large hi)).symm)]
  rw [sum_comm,sum_congr rfl (fun _ he => regroup I s b L a he)]
  exact raw_total ok large live

def actual (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    (live : (State.pool I.graph s b).Nonempty) : Lottery (Edge n) where
  edges := State.pool I.graph s b
  bins := indices (vertices s b) I.degree
  w := groupProb a L
  accept := accepted a (vertices s b) I.degree
  propose i e := rowMass I s b L a i e / groupProb a L i
  keep e := 1/(copies s b e : ℚ)
  wpos _ hi := (bin_pos ok large hi).le
  wsum := bin_sum ok large live
  inner i hi := by rw [ok.accept_eq]; exact (band_of_index hi).accept
  nonneg i hi _ he := div_nonneg (row_nonneg ok large i he) (bin_pos ok large hi).le
  distrib i hi := by
    rw [sum_rat_div,row_total ok large (bin_lt large hi),div_self (bin_pos ok large hi).ne']
  correction e he := by
    have lo : (1:ℚ) ≤ copies s b e := by exact_mod_cast (copies_valid he).1
    have hi : (copies s b e : ℚ) ≤ 2 := by exact_mod_cast (copies_valid he).2
    have p := zero_lt_one.trans_le lo
    rw [le_div_iff₀ p,div_le_iff₀ p]
    constructor <;> linarith
  unif := by
    let E := State.pool I.graph s b
    let f := attempt I s b L a
    let p := ∑ e ∈ E, f e
    have h := uniform_return ok large live
    have pos : 0 < p := lt_of_lt_of_le (by norm_num) h.1.1
    have eq : ∀ e ∈ E, (∑ i ∈ indices (vertices s b) I.degree, groupProb a L i *
        (rowMass I s b L a i e / groupProb a L i)) * (1/(copies s b e : ℚ)) = f e := by
      intro e he
      rw [sum_congr rfl (fun i hi => mul_div_cancel₀ (rowMass I s b L a i e)
        (bin_pos ok large hi).ne'),regroup I s b L a he]
      rfl
    refine ⟨p,fun e he => ⟨?_,sum_congr rfl eq⟩⟩
    rw [eq e he]
    have z : f e / p = 1/(E.card : ℚ) := h.2 e he
    rw [div_eq_iff pos.ne'] at z
    rw [z,mul_comm,mul_one_div]

end Spanning.Sampling

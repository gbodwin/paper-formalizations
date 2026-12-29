import PolynomialVFT.ResourceTail
import PolynomialVFT.Small
noncomputable section
namespace PolynomialVFT
open SimpleGraph Finset VFTSpanners
open scoped ENNReal
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V]

variable [Fintype V] {I : Type} [Fintype I]

def co (S : I → Finset V) (U : Finset V) := count fun i => U ⊆ S i
def mass (S : I → Finset V) (U : Finset V) := ∑ v, co S (insert v U)

/-- Total size of the graphs containing U. -/
theorem mass_eq (S : I → Finset V) (U : Finset V) :
    mass S U = ∑ i : I, if U ⊆ S i then (S i).card else 0 := by
  simp only [mass,co,count_def,card_filter,insert_subset_iff]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hh : U ⊆ S i <;> simp [hh]

theorem squares (S : I → Finset V) :
    ∑ u : V, mass S {u} = ∑ i, (S i).card^2 := by
  simp_rw [mass_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [singleton_subset_iff,pow_two]

/-- Charges in normalized units under Theorem 4.1. The list term pays for
two sorted list scans and the queries. Each inserted edge adds two arcs
per transition, each charged the number of layered vertices. -/
def work (G H : SimpleGraph V) (k prep : ℕ) (S : I → Finset V) :=
  prep + 8*k^2 * (∑ u : V, mass S {u}) +
  3*G.edgeFinset.card * (univ.sup fun u => co S {u}) +
  8*k^2 * ∑ e ∈ H.edgeFinset, mass S e.toFinset

structure Profile (S : I → Finset V) (f Z : ℕ) : Prop where
  vertex : ∀ u, co S {u} ≤ f*Z
  initial : ∀ u, mass S {u} ≤ Fintype.card V*Z
  update : ∀ e : Sym2 V, ¬e.IsDiag → f*mass S e.toFinset ≤ Fintype.card V*Z

def target (n m k f U : ℕ) := k^2*n*U + m*f^2

theorem work_bound (G H : SimpleGraph V) (S : I → Finset V)
    {k f Z U prep : ℕ} (hs : Profile S f Z) (_hm : f*Fintype.card V ≤ G.edgeFinset.card)
    (hu : f*Fintype.card V ≤ U) (_hf : 1 ≤ f) (hh : H.edgeFinset.card ≤ U)
    (hp : prep ≤ G.edgeFinset.card*f*Z) :
    f*work G H k prep S ≤ 16*Z*target (Fintype.card V) G.edgeFinset.card k f U := by
  have hs1 : univ.sup (fun u => co S {u}) ≤ f*Z := Finset.sup_le fun u _ => hs.vertex u
  have hi := sum_le_sum (s := univ) fun u _ => hs.initial u
  rw [sum_const,card_univ,smul_eq_mul] at hi
  have he := sum_le_sum (s := H.edgeFinset) fun e h =>
    hs.update e (H.not_isDiag_of_mem_edgeFinset h)
  rw [← mul_sum,sum_const,smul_eq_mul] at he
  let n := Fintype.card V
  let m := G.edgeFinset.card
  have h1 := hp
  have h2 := (Nat.mul_le_mul_left f hi).trans (c := n*Z*U)
    (by change f*(n*(n*Z)) ≤ _; nlinarith only [Nat.mul_le_mul_left (n*Z) hu])
  have h3 := he.trans (Nat.mul_le_mul_right _ hh)
  unfold work target
  nlinarith only [Nat.mul_le_mul_left f h1,Nat.mul_le_mul_left (8*k^2) h2,
    Nat.mul_le_mul_left (3*f*m) hs1,Nat.mul_le_mul_left (8*k^2) h3,
    Nat.zero_le (m*f^2*Z)]

theorem scale {n f k : ℕ} (hn : f ≤ n) (hk : 1 ≤ k) :
    (f*n)^k ≤ f^(k-1)*n^(k+1) := by
  rw [mul_pow,pow_succ,show f^k = f^(k-1)*f by rw [← pow_succ,Nat.sub_add_cancel hk]]
  nlinarith only [Nat.mul_le_mul_left (f^(k-1)*n^k) hn]

theorem units {G H : SimpleGraph V} {w : Sym2 V → ℝ} {k f U C : ℕ}
    (hk : 1 ≤ k) (hc : Result G H w k f C)
    (hu : f^(k-1)*Fintype.card V^(k+1) ≤ U^k) : H.edgeFinset.card ≤ C*U := by
  apply (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
  rw [mul_pow]
  exact hc.2.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hu)

theorem mass_size (S : I → Finset V) (U : Finset V) (f M : ℕ)
    (h : ∀ i, f*(S i).card ≤ M) : f * mass S U ≤ co S U * M := by
  rw [mass_eq,mul_sum,co,count_def,card_filter,sum_mul]
  apply sum_le_sum
  intro i _
  split
  · simpa using h i
  · simp

theorem crude (S : I → Finset V) {f : ℕ} (hf : 1 ≤ f) : Profile S f (f*Fintype.card I) := by
  have hl (U : Finset V) : co S U ≤ Fintype.card I := card_le_univ _
  have hh (U : Finset V) : mass S U ≤ Fintype.card V * Fintype.card I := by
    have h := sum_le_sum (s := univ) fun x _ => hl (insert x U)
    simpa [mass] using h
  constructor
  · intro u
    exact (hl _).trans ((Nat.le_mul_of_pos_left _ hf).trans (Nat.le_mul_of_pos_left _ hf))
  · intro u
    exact (hh _).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hf))
  · intro e _
    exact (Nat.mul_le_mul_left f (hh _)).trans (le_of_eq (by ring))
end PolynomialVFT

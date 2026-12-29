import ApprovedRational
import Strong19
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Algorithmic
open GraphRegularity.Uniform
variable {V J : Type} [Fintype V] [Fintype J]

def blockCut (f : V → J) (b : J × J) : Cut V :=
  (fun x => decide (f x = b.1),fun x => decide (f x = b.2))

def encode (A : Mat V) (e : V → ℝ) (f : V → J) : Output V :=
  ⟨e,Fintype.card (J × J),fun i => blockCut f (index J i),fun i => density A e f (index J i)⟩

theorem encode_eq (A : Mat V) (e : V → ℝ) (f : V → J) :
    (encode A e f).F = averaged A e f := by
  funext p
  change (∑ i, if inside (blockCut f (index J i)) p then density A e f (index J i) else 0) = _
  rw [Equiv.sum_comp (index J) (fun b => if inside (blockCut f b) p then density A e f b else 0)]
  have eq (b : J × J) : inside (blockCut f b) p ↔ block f p = b := by
    simp [inside,blockCut,Prod.ext_iff,block]
  simp only [eq,averaged,sum_ite_eq,mem_univ,ite_true]

theorem encode_pos (G : Graph V) (e : V → ℝ) (f : V → J) (i) :
    0 ≤ (encode G.adj e f).coef i :=
  div_nonneg (sum_nonneg fun p _ => G.adj_nonneg p) (weight_nonneg _ _ _)

variable [Nonempty V] (G : Graph V) (α : ℝ) (Q : Mat V → Cut V)
theorem any_minimum {η B K : ℝ} (he : 0 < η) (ha : 0 < α) (hu : (Fintype.card V:ℝ)*α ≤ η)
    {k : ℕ} (hk : 0 < k) (pr : ∃ d, Pseudo G.adj d (roundsNeeded k) B)
    (cal : B ≤ Real.sqrt k * η) (hK : 0 ≤ K) (oracle : Oracle.Guarantee Q K)
    {t : ℕ} (ht : t < k)
    (minim : ∀ i < k, amount G α Q (iterate G α Q t) ≤ amount G α Q (iterate G α Q i)) :
    let P := iterate G α Q t
    let D := encode G.adj (observed G.adj α) P.f
    Fintype.card P.J ≤ min (tw (5*k)) (Fintype.card V) ∧
    D.len ≤ Fintype.card V ^ 2 ∧ (∀ i, 0 < D.e i) ∧ (∀ i, 0 ≤ D.coef i) ∧
    G.adj = full D.e D.F + D.R G.adj ∧ D.F = averaged G.adj D.e P.f ∧
    (∀ b, ∑ p ∈ cell P.f b, full D.e D.F p = ∑ p ∈ cell P.f b, G.adj p) ∧
    ∀ C, Within P.f C → tests (D.R G.adj) C ≤ K * (11 * η) := by
  intro P D
  have nn := count G α Q t
  have card : Fintype.card P.J ≤ min (tw (5*k)) (Fintype.card V) :=
    le_min ((width G α Q _).trans (tw_mono.monotone (Nat.mul_le_mul_left 5 ht.le))) nn
  have hd : ∀ i, 0 < D.e i := fun i =>
    add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => G.adj_nonneg _) ha
  have eq : D.F = averaged G.adj D.e P.f := encode_eq _ _ _
  refine ⟨card,?_,hd,encode_pos G _ P.f,D.identity _,eq,fun b => ?_,fun C hc => ?_⟩
  · change Fintype.card (P.J × P.J) ≤ _
    rw [Fintype.card_prod,pow_two]
    exact Nat.mul_le_mul nn nn
  · rw [eq]; exact preserve _ hd _ b
  · rw [Output.R,eq]
    have sc : amount G α Q P ≤ 11*η :=
      (minim _ (chosen_bounds G α Q hk).1).trans (reached G α Q he ha hu hk pr cal)
    exact (compete (err G α P) hc oracle).trans (mul_le_mul_of_nonneg_left sc hK)

end GraphRegularity.Algorithmic

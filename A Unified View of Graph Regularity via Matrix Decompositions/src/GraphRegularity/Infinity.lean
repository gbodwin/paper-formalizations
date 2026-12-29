import GraphRegularity.Matching
noncomputable section
open Finset
open scoped Classical
namespace GraphRegularity.Infinity
variable {V : Type} [Fintype V]

def volume (d : V → ℝ) (S : Finset V) := ∑ v ∈ S, d v

def Large (G : Graph V) (η C : ℝ) : Prop :=
  ∀ S T : Finset V, η * mass G.node ≤ volume G.node S →
    η * mass G.node ≤ volume G.node T →
    (∑ p ∈ S ×ˢ T, G.adj p) * mass G.node ^ 2 ≤
      C * total G.adj * (volume G.node S * volume G.node T)

def spike (x : V) (η : ℝ) (v : V) : ℝ :=
  1 + if v = x then (Fintype.card V : ℝ) + Fintype.card V / η else 0

omit [Fintype V] in
theorem change_weights (A : Mat V) (hn : ∀ p, 0 ≤ A p) (hs : ∀ p, A p.swap = A p)
    (d : V → ℝ) (hd : ∀ v, 0 < d v) :
    ∃ G : Graph V, G.node = d ∧ G.adj = A := by
  refine ⟨⟨d,(fun p => A p / (d p.1 * d p.2)),hd,
    fun p => div_nonneg (hn p) (mul_pos (hd _) (hd _)).le,fun p => ?_⟩,rfl,?_⟩
  · simp [hs,mul_comm]
  · funext p
    exact mul_div_cancel₀ _ (mul_pos (hd p.1) (hd p.2)).ne'

theorem concentrate (x : V) (η : ℝ) (he : 0 < η) :
    (∀ v, 0 < spike x η v) ∧
    ∀ S, η * mass (spike x η) ≤ volume (spike x η) S →
      mass (spike x η) ≤ 2 * volume (spike x η) S := by
  have : Nonempty V := ⟨x⟩
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd (v) : 0 < spike x η v := by unfold spike; split <;> positivity
  refine ⟨hd,fun S hS => ?_⟩
  have hm : mass (spike x η) = Fintype.card V + ((Fintype.card V:ℝ) + Fintype.card V / η) := by
    simp [mass,spike,sum_add_distrib]
  have hx : x ∈ S := by
    by_contra h
    have hu : volume (spike x η) S ≤ Fintype.card V := by
      simpa [volume,spike,sum_add_distrib,h] using
        (Nat.cast_le.mpr S.card_le_univ : (S.card:ℝ) ≤ Fintype.card V)
    rw [hm,mul_add,mul_add,mul_div_cancel₀ _ he.ne'] at hS
    linarith only [hS,hu,mul_pos he hn]
  have hl : spike x η x ≤ volume (spike x η) S :=
    single_le_sum (f := spike x η) (fun v _ => (hd v).le) hx
  simp only [spike,ite_true] at hl
  rw [hm]
  linarith only [hl,div_pos hn he]

theorem theorem13_counterexample (C : ℝ) :
    ∃ n : ℕ, let V := Fin n × Bool
      ∀ η : ℝ, 0 < η → ∃ G : Graph V, Large G η 4 ∧ (∀ v, G.adj (v,v) = 0) ∧
        ∀ r ≥ Fintype.card V ^ 2, ∀ d, ¬Pseudo G.adj d r (C * total G.adj) := by
  obtain ⟨n,A,hn,hs,hz,_,hbad⟩ := Matching.theorem14_counterexample C
  have hv : Nonempty (Fin n × Bool) := by
    by_contra hem
    have : IsEmpty (Fin n × Bool) := not_nonempty_iff.mp hem
    apply hbad (fun _ => 1)
    refine ⟨fun _ => zero_lt_one,?_⟩
    simp [total,mass]
  obtain ⟨x⟩ := hv
  refine ⟨n,fun η hη => ?_⟩
  obtain ⟨hd,hv⟩ := concentrate x η hη
  obtain ⟨G,hg,ha⟩ := change_weights A hn hs _ hd
  refine ⟨G,?_,ha.symm ▸ hz,fun r hr d h => hbad d ?_⟩
  · intro S T hS hT
    rw [hg] at hS hT ⊢
    rw [ha]
    have hu : (∑ p ∈ S ×ˢ T, A p) ≤ total A := sum_le_univ_sum_of_nonneg hn
    have hm := mass_nn hd
    have h1 := hv S hS
    have h2 := hv T hT
    apply (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans
    have h3 := mul_le_mul h1 h2 hm (hm.trans h1)
    rw [sq]
    apply (mul_le_mul_of_nonneg_left h3 (show 0 ≤ total A from sum_nonneg fun p _ => hn p)).trans
    exact le_of_eq (by ring)
  · rw [ha] at h
    exact pseudo_mono _ h hr

end GraphRegularity.Infinity


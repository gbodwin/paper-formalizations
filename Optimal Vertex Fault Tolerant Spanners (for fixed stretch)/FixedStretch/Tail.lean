import FixedStretch.BudgetSum
namespace FixedStretch.Transfer
open Finset SimpleGraph Grouping
attribute [local instance] Classical.propDecidable
variable {X : Type} [Fintype X] [DecidableEq X]

def Pay (P : Finset (X × X)) (f L K : ℕ) :=
  ∃ b : ℕ, ∃ c : SimpleGraph X → Fin (2^b), ∀ H, ∃ Z ⊆ P,
    0 < Z.card ∧ b*L ≤ K*Z.card ∧
    ∀ G J, c G = c H → c J = c H → ∀ e ∈ Z, Settled f G J e

def Tariff (A : ℕ) : Prop :=
  ∃ H : ℕ, ∀ h ≥ H, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V],
    N ≤ Fintype.card V → ∀ (P : Finset (V × V)) (u : ℕ),
    h ≤ u^10 → 1024*u^10*grid (Fintype.card V) ≤ P.card →
    P.card ≤ cap (Fintype.card V) u → Pay P (h^4) (u^11) (A*h)

omit [Fintype X] in
theorem cash {P : Finset (X × X)} {n h A i f : ℕ}
    (H : Pay P f ((2^i)^11) (A*h)) (hi : i ≤ n) (hu : P.card ≤ cap n (2^i)) :
    ∃ b : ℕ, ∃ (c : SimpleGraph X → Fin (2^b)) (rest : Fin (2^b) → Finset (X × X)),
    (∀ z, rest z ⊆ P ∧ (rest z).card < P.card ∧
      b + bill A h n (rest z).card ≤ bill A h n P.card) ∧
    ∀ G J, c G = c J → ∀ e ∈ P, e ∉ rest (c G) → Settled f G J e := by
  obtain ⟨b,c,hc⟩ := H
  have spec (z : Fin (2^b)) : ∃ Z ⊆ P, 0 < Z.card ∧ b*(2^i)^11 ≤ A*h*Z.card ∧
      ∀ G J, c G = z → c J = z → ∀ e ∈ Z, Settled f G J e := by
    by_cases hx : ∃ G, c G = z
    · obtain ⟨G,rfl⟩ := hx
      exact hc G
    obtain ⟨Z,hs,hp,hb,_⟩ := hc ⊥
    exact ⟨Z,hs,hp,hb,fun G _ he => (hx ⟨G,he⟩).elim⟩
  choose Z sub pos cost ok using spec
  refine ⟨b,c,fun z => P \ Z z,?_,?_⟩
  · intro z
    have hp := pos z
    have hl := card_le_card (sub z)
    rw [card_sdiff_of_subset (sub z)]
    refine ⟨sdiff_subset,by omega,deduct _ _ _ _ _ _ _ hi hu (by omega) ?_⟩
    rw [Nat.sub_sub_self hl]
    exact cost z
  intro G J he e hp hn
  exact ok (c G) G J rfl he.symm e (by by_contra hh; exact hn (mem_sdiff.mpr ⟨hp,hh⟩))

theorem billing (A h : ℕ) (hh : 0 < h)
    (step : ∀ (P : Finset (X × X)) (u : ℕ),
      h ≤ u^10 → 1024*u^10*grid (Fintype.card X) ≤ P.card →
      P.card ≤ cap (Fintype.card X) u → Pay P (h^4) (u^11) (A*h)) :
    Local X (h^4) (bill A h (Fintype.card X)) := by
  intro P hp
  let n := Fintype.card X
  by_cases small : P.card ≤ base h n
  · obtain ⟨c,hc⟩ := Rectangle.shrink
      (fun (G : SimpleGraph X) (e : P) => decide (G.Adj e.val.1 e.val.2))
      (b := P.card) (by simp)
    refine ⟨P.card,c,fun _ => ∅,?_,?_⟩
    · intro z
      refine ⟨empty_subset _,card_pos.mpr hp,?_⟩
      have h₀ : bill A h n 0 = 0 := by simp [bill,tax]
      change P.card + bill A h n 0 ≤ bill A h n P.card
      rw [h₀,add_zero,bill,min_eq_left small]
      exact Nat.le_add_right _ _
    intro G J eq e hem _ D _ hedge
    obtain ⟨he,hf⟩ := deleteEdges_adj.mp hedge
    have hj : J.Adj e.1 e.2 := of_decide_eq_true
      ((congrFun (hc G J eq) ⟨e,hem⟩).symm.trans (decide_eq_true he))
    exact ⟨.cons (deleteEdges_adj.mpr ⟨hj,hf⟩) .nil,by simp⟩
  have hm : P.card ≤ n^2 := by simpa [Fintype.card_prod,n,sq] using card_le_univ P
  obtain ⟨i,hi,hv,hl,hu⟩ := band hh hm (lt_of_not_ge small)
  exact cash (step P _ hv hl hu) hi hu

theorem total_rate (A : ℕ) (hA : Tariff A) :
    ∃ H : ℕ, ∀ h ≥ H, ∃ N : ℕ, ∃ bits : ℕ → ℕ,
    Fits .edge 3 (h^4) bits ∧
    ∀ n ≥ N, (bits n)^2 ≤ 4*(multiplier A)^2*h^2*n^3 := by
  obtain ⟨H,hH⟩ := hA
  refine ⟨H+1,?_⟩
  intro h hh
  obtain ⟨N,hN⟩ := hH h (by omega)
  let bits := fun n => if N+1 ≤ n then bill A h n (n^2) else Rectangle.bits (h^4) n
  refine ⟨N+1,bits,?_,?_⟩
  · intro V _ _
    unfold bits
    split
    · rename_i hn
      obtain ⟨enc,read,hlen,ok⟩ := all_graphs (h^4) _ (billing A h (by omega) (hN V (by omega)))
      exact ⟨enc,read,fun G => (hlen G).le,fun G => ok G le_top⟩
    exact Rectangle.fits _ _
  intro n hn
  unfold bits
  rw [ite_eq_left hn]
  apply le_trans (Nat.pow_le_pow_left (bill_bound A h n (n^2)) 2)
  rw [mul_pow,mul_pow]
  exact (Nat.mul_le_mul_left _ (grid_size (by omega : 0 < n)).2).trans_eq (by ring)

theorem suffice (A : ℕ) (hA : Tariff A) : ¬ Uniform := by
  rintro ⟨C,hC,h⟩
  obtain ⟨H,hH⟩ := total_rate A hA
  let z := C*(4*multiplier A^2)
  let j := H+z+1
  have hj : H ≤ j ∧ z < j ∧ 0 < j := by unfold j; omega
  obtain ⟨N,b,fit,hb⟩ := hH j hj.1
  obtain ⟨n,hn,hc⟩ := h (j^4) (by have := hj.2.2; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    b fit (N+1)
  have h' : z < j^2 := hj.2.1.trans_le (Nat.le_self_pow (by decide) j)
  have hp : 0 < j^2*n^3 := by
    have := hj.2.2
    have : 0 < n := by omega
    positivity
  apply hc.not_gt
  calc
    _ ≤ C*(4*multiplier A^2*j^2*n^3) := Nat.mul_le_mul_left _ (hb n (by omega))
    _ = z*(j^2*n^3) := by unfold z;ring
    _ < j^2*(j^2*n^3) := Nat.mul_lt_mul_of_pos_right h' hp
    _ = j^4*n^3 := by ring
end FixedStretch.Transfer

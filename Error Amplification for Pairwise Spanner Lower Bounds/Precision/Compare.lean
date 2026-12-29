import Precision.Required
open SimpleGraph Finset Amplification Extension
open scoped Classical
namespace Consequences
noncomputable section

/-- Cite the p. 842 upper estimate only at n=t⁶, s=t³ and p=s².
The two displayed summands there both have size t⁸. -/
theorem incompatible {a b C L : ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hc : 0 < C) (hl : 0 < L) (B : ℝ) (t₀ : ℕ)
    (bw : ∀ t : ℕ, t₀ ≤ t → ∀ (G : SimpleGraph (Fin (t^6))) (S : Finset (Fin (t^6))),
      S.card = t^3 → ∃ H, Spans G H (S ×ˢ S) 0 ∧ (H.edgeFinset.card:ℝ) ≤ B*(t:ℝ)^8) :
    ¬ (Upper a b C d ∧ Family a b L d) := by
  rintro ⟨up,low⟩
  obtain ⟨t,ht⟩ := exists_nat_gt (max (4*C*L*B) ((d+t₀:ℕ):ℝ))
  have l := (le_max_left ..).trans_lt ht
  have r : d+t₀ < t := by exact_mod_cast (le_max_right ..).trans_lt ht
  have tp : 0 < t := by omega
  have ds : d ≤ t^3 := (show d ≤ t by omega).trans
    (by simpa using Nat.pow_le_pow_right tp (by decide : 1 ≤ 3))
  have sn : t^3 ≤ t^6 := Nat.pow_le_pow_right tp (by decide)
  obtain ⟨G,S,sz,h⟩ := low _ _ ds sn
  obtain ⟨H,sp,small⟩ := bw t (by omega) G S sz
  have bound := (product hd hc up ds sn).trans (mul_le_mul_of_nonneg_left
    ((h H sp).trans (mul_le_mul_of_nonneg_left small hl.le)) (by positivity))
  push_cast at bound
  have strict := mul_lt_mul_of_pos_right l (by positivity : (0:ℝ) < (t:ℝ)^8)
  apply strict.not_ge
  calc
    _ = (t:ℝ)^6*(t:ℝ)^3 := by ring
    _ ≤ _ := bound
    _ = _ := by ring

/-- Compare the printed estimates as exponents, for p = n^x. -/
def oldRate (x : ℝ) := min (1+x/2) (max 1 (1/2+x))
def newRate (x : ℝ) := max (2/3+(2/3)*x) (1+x/3)

theorem comparison {x : ℝ} (lo : 0 ≤ x) :
    newRate x < oldRate x ↔ 3/4 < x ∧ x < 2 := by
  unfold oldRate newRate
  constructor
  · intro h
    have f := (max_lt_iff.mp (lt_min_iff.mp h).1).1
    have g := (max_lt_iff.mp (lt_min_iff.mp h).2).2
    rcases lt_max_iff.mp g with h'|h' <;> constructor <;> linarith
  · rintro ⟨a,b⟩
    apply lt_min
    · apply max_lt <;> linarith
    exact lt_of_lt_of_le (max_lt (by linarith) (by linarith)) (le_max_right ..)

theorem endpoint : newRate 2 = 2 ∧ oldRate 2 = 2 := by
  norm_num [newRate,oldRate,max_def,min_def]


/-- For every feasible pair count the minimum is the least t with p ≤ t². -/
theorem attainable {V : Type} [Fintype V] {p t : ℕ} (room : t ≤ Fintype.card V)
    (enough : p ≤ t^2) (least : ∀ c : ℕ, p ≤ c^2 → t ≤ c) :
    ∃ P : Finset (V × V), P.card = p ∧ (terminals P).card = t ∧
      ∀ Q : Finset (V × V), Q.card = p → t ≤ (terminals Q).card := by
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq
    (show t ≤ (univ : Finset V).card by rwa [card_univ])
  obtain ⟨P,sub,hp⟩ := exists_subset_card_eq
    (show p ≤ (S ×ˢ S).card by rw [card_product,sz,← sq]; exact enough)
  have lower (Q : Finset (V × V)) (q : Q.card = p) :=
    least _ (q.symm.trans_le (terminal_min Q).1)
  refine ⟨P,hp,le_antisymm (le_trans (card_le_card ?_) sz.le) (lower P hp),lower⟩
  intro x hx
  rcases Detail.terminal_iff.mp hx with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
  · exact (mem_product.mp (sub hq)).1
  · exact (mem_product.mp (sub hq)).2
end
end Consequences

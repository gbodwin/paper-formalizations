import OnlineReachabilityPreservers.SingleLogCleaning
import OnlineReachabilityPreservers.DiagonalGrowth

/-! A single logarithm of the two-sided concentration parameter. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
variable {n p k C : ℕ} {half : Bool} {paths : Fin p → List (Fin n)}

def IncidenceSpread (paths : Fin p → List (Fin n)) (C : ℕ) : Prop :=
  ∀ T ⊆ pieceIncidences paths univ,
    C*(T.image Prod.fst).card ≤ p ∨ C*(T.image Prod.snd).card ≤ n →
      4*T.card ≤ ∑ i, (paths i).length

def spreadLoss (C : ℕ) := 25600*(2*(1024*(Nat.log 2 (32*C)+1)))

private theorem band_of_weak {E A : Type*} [DecidableEq A] {S : Finset E} {f : E → A}
    (h : ProjectionWeakUniform S f (2*C)) : BandLimit S f (32*C) := by
  right
  intro y
  exact (Nat.mul_le_mul_left 16 (h y)).trans_eq (by ring)

theorem regularization_of_spread (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (positive : 0 < ∑ i, (paths i).length)
    (spread : IncidenceSpread paths C) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ spreadLoss C*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  let S := pieceIncidences paths univ
  have equal : S.card = M := pieceIncidences_card simple univ
  have first : ∀ R ⊆ S, C*(R.image Prod.fst).card ≤ (S.image Prod.fst).card → 4*R.card ≤ S.card :=
    fun R sub cap => (spread R sub (.inl (cap.trans (by simpa using card_le_univ (S.image Prod.fst))))).trans_eq equal.symm
  have second : ∀ R ⊆ S, C*(R.image Prod.snd).card ≤ (S.image Prod.snd).card → 4*R.card ≤ S.card :=
    fun R sub cap => (spread R sub (.inr (cap.trans (by simpa using card_le_univ (S.image Prod.snd))))).trans_eq equal.symm
  obtain ⟨R,rsub,rcap,rt⟩ := stripe_tail first
  obtain ⟨V,vsub,vcap,vt⟩ := stripe_tail second
  let T := S \ (R ∪ V)
  have sub : T ⊆ S := sdiff_subset
  have mass : S.card ≤ 2*T.card := by
    have eq : T.card+(R ∪ V).card = S.card := card_sdiff_add_card_eq_card (union_subset rsub vsub)
    have := card_union_le R V
    omega
  have rf := weak_of_stripe sub mass (fun _ h r => (mem_sdiff.mp h).2 (mem_union_left _ r)) rt
  have rg := weak_of_stripe sub mass (fun _ h v => (mem_sdiff.mp h).2 (mem_union_right _ v)) vt
  rw [equal] at mass
  change 0<M at positive
  have present : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨V,inside,hit,rows,vertices,rd,vd⟩ :=
    exists_band_density_block Prod.fst Prod.snd present (band_of_weak rf) (band_of_weak rg)
  let B := 1024*(Nat.log 2 (32*C)+1)
  have transfer {a : ℕ} {f : Fin p × Fin n → Fin a} (d : BandDensity (32*C) T V f) :
      M*(V.image f).card ≤ 2*B*V.card*a := calc
    _ ≤ 2*T.card*(V.image f).card := Nat.mul_le_mul_right _ mass
    _ = 2*(T.card*(V.image f).card) := by ring
    _ ≤ 2*(B*V.card*a) := Nat.mul_le_mul_left _
      (d.trans (Nat.mul_le_mul_left _ (by simpa using card_le_univ (T.image f))))
    _ = _ := by ring
  exact regularization_list_output_average_of_density_block half paths simple allowed positive V
    (inside.trans sub) hit rows vertices (by unfold B; positivity : 0<2*B)
    (transfer rd) (transfer vd)

end OnlineReachabilityPreservers

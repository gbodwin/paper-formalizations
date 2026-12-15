import OnlineReachabilityPreservers.StraitFit

/-! Quantitative separation with arbitrary shared vertices and paths. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Separator
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p k C B : ℕ} {rows : Family n p} {S T : Finset (Fin p × Fin n)}

theorem Minimum.fitted (h : Minimum n p k C (mass rows) B)
    (ss : ∀ i, (rows i).Nodup) (legal : HalfBridgeFree (Before rows) k)
    (sl : S ⊆ pieceIncidences rows univ) (tr : T ⊆ pieceIncidences rows univ)
    (verts : (S.image Prod.snd).card + (T.image Prod.snd).card ≤ n)
    (paths : (S.image Prod.fst).card + (T.image Prod.fst).card ≤ p) :
    min S.card T.card ≤ 2*divisor (mass rows)*(mass rows-S.card-T.card) := by
  by_cases l : S.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp l]
  by_cases r : T.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp r]
  let v := (S.image Prod.snd).card
  let q := (S.image Prod.fst).card
  have vp : 0 < v := card_pos.mpr (l.image Prod.snd)
  have up : 0 < (T.image Prod.snd).card := card_pos.mpr (r.image Prod.snd)
  change v + _ ≤ n at verts
  change q + _ ≤ p at paths
  obtain ⟨less,ineq⟩ := h.separate ss legal sl tr (le_refl v) (le_refl q)
    (u := n-v) (r := p-q) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  apply le_of_lt
  apply gain_lt (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  have nonneg := mul_nonneg (show 0 ≤ 2*(C : ℚ) by positivity)
    (gain_nonneg (min (v+q) (n-v+(p-q))))
  linarith

theorem Minimum.masked (h : Minimum n p k C (mass rows) B)
    (ss : ∀ i, (rows i).Nodup) (legal : HalfBridgeFree (Before rows) k)
    (sl : S ⊆ pieceIncidences rows univ) (tr : T ⊆ pieceIncidences rows univ)
    (total : S.card + T.card ≤ mass rows)
    {X : Finset (Fin n)} {I : Finset (Fin p)}
    (vx : S.image Prod.snd ∩ T.image Prod.snd ⊆ X)
    (pi : S.image Prod.fst ∩ T.image Prod.fst ⊆ I) :
    let M := mass rows
    let q := toll M X I
    min S.card T.card ≤ 2*divisor M*(M-S.card-T.card) + (2*divisor M+1)*q := by
  intro M q
  obtain ⟨A,asub,D,dsub,vok,pok,price⟩ := fit_labels total vx pi
  have bound := h.fitted ss legal (asub.trans sl) (dsub.trans tr) vok pok
  have left := card_le_card asub
  have right := card_le_card dsub
  change S.card + T.card ≤ A.card + D.card + q at price
  change min A.card D.card ≤ 2*divisor M*(M-A.card-D.card) at bound
  have pay := Nat.mul_le_mul_left (2*divisor M)
    (show M-A.card-D.card ≤ M-S.card-T.card + q by omega)
  rw [Nat.mul_add] at pay
  rw [Nat.add_mul,one_mul]
  omega

end OnlineReachabilityPreservers.Comparison.Separator

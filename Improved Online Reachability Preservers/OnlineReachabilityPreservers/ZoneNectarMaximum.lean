import OnlineReachabilityPreservers.ZoneNectarScale

/-! Apply the scale test to exact indexed maxima in either orientation. A small hypothetical full maximum would give a strictly larger system. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Nectar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r H A G a b h j q : ℕ}


theorem orient (ha : 0 < max n p) (hq : 0 < q) (pos : 0 < G) (small : G ≤ A)
    (size : max n p ≤ q^A) (gap : q^G*max n p ≤ (min n p)^2)
    (mass : M^(4*A^2+2*G^2) ≤ q^(A*G^2)*(max n p)^(4*A^2+2*G^2)) :
    Prism.Test n p M ∨ Prism.Test p n M := by
  have test := scale ha hq pos small size gap mass
  rcases le_total n p with le|le
  · exact .inl (by rwa [min_eq_left le,max_eq_right le] at test)
  exact .inr (by rwa [min_eq_right le,max_eq_left le] at test)

theorem maximum (hn : 0 < n) (hp : 0 < p) (top : Weave.Ceiling n p M) (big : max n p ≤ M)
    (hq : 0 < q) (pos : 0 < G) (small : G ≤ A)
    (size : max n p ≤ q^A) (gap : q^G*max n p ≤ (min n p)^2) :
    q^(A*G^2)*(max n p)^(4*A^2+2*G^2) ≤ (9*M)^(4*A^2+2*G^2) := by
  by_contra! high
  have test := orient (hn.trans_le (le_max_left n p)) hq pos small size gap high.le
  obtain ⟨v,hv,t,ht,out,_,ss,free,lo,_⟩ := Prism.frozen hn hp (by omega) (by omega) test
  have := top.smaller hv ht out (fun i => (ss i).2) free
  omega

theorem reference (hn : 0 < n) (hp : 0 < p) (denseV : 8*n ≤ H) (denseP : 8*p ≤ H)
    (hq : 0 < q) (pos : 0 < G) (small : G ≤ A)
    (size : max n p ≤ q^A) (gap : q^G*max n p ≤ (min n p)^2)
    (mass : H^(4*A^2+2*G^2) ≤ q^(A*G^2)*(max n p)^(4*A^2+2*G^2)) :
    ∃ v ≤ n, ∃ t ≤ p, ∃ clean : Fin t → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      BridgeFree (Before clean) 3 ∧
      H ≤ 8*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ H ∧ frozenListCaps n p H clean :=
  Prism.frozen hn hp denseV denseP (orient (hn.trans_le (le_max_left n p)) hq pos small size gap mass)

end OnlineReachabilityPreservers.Nectar

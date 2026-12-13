import OnlineReachabilityPreservers.ProfileJoin

/-! Two different sampling rates. Always keep the rare row labels of
the first part and the rare vertex labels of the second. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Profile
open Finset
variable {n p N P t i j k : ℕ} {half : Bool}

private theorem room {x y z w : ℕ} (rare : t*w ≤ x) (many : z ≤ x)
    (fit : (i+1)*x ≤ t*y) :
    i*z ≤ t*(y-w) ∧ t*w ≤ t*y := by
  have := Nat.mul_le_mul_left i many
  rw [add_mul,one_mul] at fit
  rw [Nat.mul_sub]
  omega

theorem pack (paths : Fin P → List (Fin N))
    (ss : ∀ a, (paths a).Nodup) (ok : localOrderAdmissible half k paths)
    (R V : Finset (Fin P × Fin N)) (dis : Disjoint R V)
    (rs : R ⊆ pieceIncidences paths univ) (vs : V ⊆ pieceIncidences paths univ)
    (rc : t*(R.image Prod.fst).card ≤ P) (vc : t*(V.image Prod.snd).card ≤ N)
    (pt : 0 < t) (it : i ≤ t) (jt : j ≤ t)
    (nf : (i+1)*N ≤ t*n) (pf : (j+1)*P ≤ t*p) :
    ∃ out : Fin p → List (Fin n), (∀ a, (out a).Nodup) ∧
      localOrderAdmissible half k out ∧ i*R.card + j*V.card ≤ t*∑ a, (out a).length := by
  obtain ⟨rn,vsmall⟩ := room vc (by simpa using card_le_univ (R.image Prod.snd) :
    (R.image Prod.snd).card ≤ N) nf
  obtain ⟨vp,rsmall⟩ := room rc (by simpa using card_le_univ (V.image Prod.fst) :
    (V.image Prod.fst).card ≤ P) pf
  obtain ⟨X,xs,xn,xmass⟩ := Joint.trim R Prod.snd it rn
  obtain ⟨Y,ys,yp,ymass⟩ := Joint.trim V Prod.fst jt vp
  have col : ((X ∪ Y).image Prod.snd).card ≤ n := by
    rw [image_union]
    apply (card_union_le _ _).trans
    have := card_le_card (image_mono Prod.snd ys)
    have := Nat.le_of_mul_le_mul_left vsmall pt
    omega
  have row : ((X ∪ Y).image Prod.fst).card ≤ p := by
    rw [image_union]
    apply (card_union_le _ _).trans
    have := card_le_card (image_mono Prod.fst xs)
    have := Nat.le_of_mul_le_mul_left rsmall pt
    omega
  obtain ⟨part,nd,legal,count⟩ := power_restrict_incidences paths ss ok (X ∪ Y)
    (union_subset (xs.trans rs) (ys.trans vs))
  obtain ⟨out,so,lo,total⟩ := exists_disjoint_copies_with_budgets (t := 1) part nd legal
    (by simpa using col : 1*((X ∪ Y).image Prod.snd).card ≤ n)
    (by simpa using row : 1*((X ∪ Y).image Prod.fst).card ≤ p)
  refine ⟨out,so,lo,?_⟩
  rw [total,one_mul,count,card_union_of_disjoint (dis.mono xs ys),mul_add]
  exact Nat.add_le_add xmass ymass

end OnlineReachabilityPreservers.Profile

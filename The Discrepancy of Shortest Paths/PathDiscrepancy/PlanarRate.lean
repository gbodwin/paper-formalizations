import PathDiscrepancy.PlanarLower

/-! The last conversion of §6, p. 30. No lower bound on the number of
crossings is required. The parameter g can be any positive integer upper
bound for the logarithmic scale of the original graph. -/
namespace PathDiscrepancy.Grid
open Finset
universe v
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {I : Type v}

theorem count_rate {N n D U g : ℕ} (bound : N ≤ n + n*(D+1)*((2*D+1)*(D+1)))
    (positive : 1 ≤ g) (degree : D ≤ U*g^2) :
    N ≤ n * (3*(U+1)^3*g^6) := by
  let h := (U+1)*g^2
  have gp : 1 ≤ g^2 := by simpa using Nat.pow_le_pow_left positive 2
  have a : D+1 ≤ h := by unfold h; rw [Nat.add_mul,one_mul]; omega
  have b : 2*D+1 ≤ 2*h := by omega
  have small : n ≤ n*h*(h*h) := by
    have p : 0 < h := by omega
    exact (Nat.le_mul_of_pos_right n p).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos p p))
  apply bound.trans
  apply (Nat.add_le_add small (Nat.mul_le_mul (Nat.mul_le_mul_left n a)
    (Nat.mul_le_mul b a))).trans
  unfold h
  exact le_of_eq (by ring)

theorem rate_conversion {N n D U g F A t : ℕ}
    (bound : N ≤ n + n*(D+1)*((2*D+1)*(D+1)))
    (positive : 1 ≤ g) (degree : D ≤ U*g^2) (layers : F ≤ U*g)
    (lb : n ≤ F^2 * (24*(A+2))^4 * t^4) :
    N ≤ (3*(U+1)^3*U^2*(24*(A+2))^4*g^8)*t^4 := by
  have improved := lb.trans (Nat.mul_le_mul_right (t^4)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left layers 2)))
  apply (count_rate bound positive degree).trans
  apply (Nat.mul_le_mul_right _ improved).trans
  exact le_of_eq (by ring)

/-- The compressed size N itself occurs in the numerator. Taking g of
order log N gives the fourth power of the claimed log² denominator. -/
theorem planar_rate (ext : LarsenTrace.{0,v}) {E : Finset Edge} {D L M : ℕ}
    {S : Finset Node} {P : Finset I} {paths : I → List Node} {ψ : ℕ → R}
    (valid : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ≤ D)
    (rows : ∀ i ∈ P, ∃ b s t, Ordered.route (step S E ψ b) s t (paths i))
    (h : LayeredInput P S (fun i => (paths i).toFinset) Prod.fst L M)
    (j A F : ℕ) (size : L ≤ 2^j) (many : S.card * (j+1) ≤ P.card)
    (degree : S.card * M ≤ A * (P.card * L))
    (scale : S.card ≤ (F*L)^2) (pPos : 0 < P.card) (len : 0 < L)
    (U g : ℕ) (positive : 1 ≤ g) (riseCap : D ≤ U*g^2) (layers : F ≤ U*g) :
    ∃ (C : Finset R) (K : Finset (Site C)) (W : R) (Q : I → List (Site C)),
      S.card ≤ K.card ∧ K.card ≤ S.card * (3*(U+1)^3*g^6) ∧ Plane E ψ K ∧
      (∀ x y, compressed E ψ K x y → 0 < tariff W x y) ∧
      (∀ x y : Site C, tariff W x y = tariff W y x) ∧
      (∀ i ∈ P, ∃ x y, Ordered.uniqueSimple (compressed E ψ K) (tariff W) x y (Q i) ∧
        (Q i).toFinset ⊆ K ∧ (Q i).IsChain (fun u v => level u < level v)) ∧
      lowerWitness P K (fun i => (Q i).toFinset) K.card (3*(U+1)^3*U^2*(24*(A+2))^4*g^8) := by
  obtain ⟨C,loc,K,W,Q,draw,sub,plan,bound,_,pos,sym,table,Y,hy,hard⟩ :=
    planar_six_one ext valid rows h j A F size many degree scale pPos len
  have lo := card_le_card sub
  rw [card_image_of_injOn draw.inj] at lo
  refine ⟨C,K,W,Q,lo,count_rate bound positive riseCap,plan,pos,sym,?_,Y,hy,?_⟩
  · intro i hi
    obtain ⟨x,y,q,_,subq,inc⟩ := table _ hi
    exact ⟨x,y,q,subq,inc⟩
  intro c
  obtain ⟨i,hi,lb⟩ := hard c
  exact ⟨i,hi,rate_conversion bound positive riseCap layers lb⟩

end PathDiscrepancy.Grid

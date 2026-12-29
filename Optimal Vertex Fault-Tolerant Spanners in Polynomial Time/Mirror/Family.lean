import Mirror.Distinct
import Generate.Chunks

namespace PolynomialVFT.Mirror
open Module Finset Generate Generate.Field
variable {p r q d n D : ℕ} [Fact p.Prime]

def run (q p : ℕ) [Fact p.Prime] (T : Tensor (r+1)) (d i x : ℕ) : ZMod q :=
  let v := value p T d i (pad p (p/2) x)
  reduce (p:=p) q (fun j : Fin (r+1) => ↑v[j.val])

noncomputable section
attribute [local instance] Classical.propDecidable

def Meets (p r q n D d : ℕ) [Fact p.Prime] [NeZero q] (T : Tensor (r+1)) :=
  let H := fun (i : Fin (p^(r+1))) (x : Fin n) => run q p T d i.val x.val
  Fintype.card (ZMod q) = q ∧
  0 < p^(r+1) ∧ p^(r+1) < 2*q ∧
  (∀ i j k : Fin (r+1), T[i.val][j.val][k.val] < p) ∧
  terms (r+1) d ≤ 6*(D+2)*(r+1)^3 ∧
  Function.Injective H ∧
  (∀ x y, x ≠ y → count (fun i => H i x = H i y) ≤ 2*d ∧
    q*count (fun i => H i x = H i y) ≤ D*p^(r+1)) ∧
  (∀ i y, count (fun x => H i x = y) ≤ 2*((n-1)/spanSize p r (p/2)+1) ∧
    q*count (fun x => H i x = y) ≤ 6*n)

variable {K : Type} [Field K] [Algebra (ZMod p) K]
variable (b : Basis (Fin (r+1)) (ZMod p) K)

theorem run_eq (i : Fin (p^(r+1))) (x : ℕ) :
    run q p (coeff b) d i.val x = result b q (p/2) d (points b i) x := by
  unfold run
  rw [point_eval]
  unfold result
  apply congrArg (reduce (p:=p) (r:=r+1) q)
  funext j
  simp only [reprV,Vector.getElem_ofFn,ZMod.natCast_zmod_val]
  rfl

variable [NeZero q]

theorem basis_spec [Fintype K] (hp : 3 ≤ p) (hd : 1 ≤ d) (hd' : d ≤ D)
    (hq : p^(r+1) < 2*q) (hu : q ≤ 2*spanSize p r (p/2)) (hn : q ≤ n)
    (hb : 2 ≤ spanSize p r (p/2)) (hl : spanSize p r (p/2)+1 < n)
    (hv : n ≤ (p^(r+1))^d*spanSize p r (p/2)) (hc : 2*q*d ≤ D*p^(r+1)) :
    Meets p r q n D d (coeff b) := by
  obtain ⟨k,hk⟩ := Nat.Prime.odd_of_ne_two (Fact.out : p.Prime) (by omega)
  have hh : 2*(p/2) < p := by omega
  have hs : 0 < p/2 := by omega
  let H := fun (i : Fin (p^(r+1))) (x : Fin n) => run q p (coeff b) d i.val x.val
  have he (i : Fin (p^(r+1))) (x : Fin n) : H i x =
      result b q (p/2) d (points b i) x.val := run_eq b i x.val
  refine ⟨ZMod.card q,NeZero.pos _,hq,bounded b,?_,?_,?_,?_⟩
  · exact (cubic _ _ (by omega)).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by omega)))
  · intro i j hij
    apply (points b).injective
    apply distinct b hh hs hq hd hb hl
    funext x
    dsimp only
    rw [← he,← he]
    exact congrFun hij x
  · intro x y hxy
    have ht : count (fun i => H i x = H i y) ≤ 2*d := by
      refine le_trans ?_ (collisions b hh hs hq hv x y hxy)
      rw [count_def,count_def]
      apply card_le_card_of_injOn (points b)
      · intro i hi
        have hi' : H i x = H i y := (mem_filter.mp hi).2
        rw [he,he] at hi'
        exact mem_filter.mpr ⟨mem_univ _,hi'⟩
      · exact (points b).injective.injOn
    exact ⟨ht,(Nat.mul_le_mul_left q ht).trans (by nlinarith only [hc])⟩
  · intro i y
    have ht : count (fun x => H i x = y) ≤ 2*((n-1)/spanSize p r (p/2)+1) := by
      simp only [he]
      exact bucket b hh hs hq _ _
    refine ⟨ht,(Nat.mul_le_mul_left q ht).trans ?_⟩
    nlinarith only [Nat.mul_le_mul_right ((n-1)/spanSize p r (p/2)) hu,
      Nat.mul_div_le (n-1) (spanSize p r (p/2)),Nat.sub_le n 1,hn]

theorem criterion (hp : 3 ≤ p) (hd : 1 ≤ d) (hd' : d ≤ D)
    (hq : p^(r+1) < 2*q) (hu : q ≤ 2*spanSize p r (p/2)) (hn : q ≤ n)
    (hb : 2 ≤ spanSize p r (p/2)) (hl : spanSize p r (p/2)+1 < n)
    (hv : n ≤ (p^(r+1))^d*spanSize p r (p/2)) (hc : 2*q*d ≤ D*p^(r+1)) :
    ∃ T : Tensor (r+1), Meets p r q n D d T := by
  let K := GaloisField p (r+1)
  let : Fintype K := Fintype.ofFinite K
  let b : Basis (Fin (r+1)) (ZMod p) K :=
    Module.finBasisOfFinrankEq _ _ (GaloisField.finrank p (by omega : r+1 ≠ 0))
  exact ⟨_,basis_spec b hp hd hd' hq hu hn hb hl hv hc⟩

end
end PolynomialVFT.Mirror

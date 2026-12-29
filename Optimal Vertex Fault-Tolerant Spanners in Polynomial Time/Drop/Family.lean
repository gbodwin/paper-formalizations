import Drop.Distinct
import Drop.Counts

namespace PolynomialVFT.Drop
open Module Finset Generate Generate.Field
variable {p r q d n D : ℕ}

/-- Canonical alphabet with unused symbols at the end. -/
abbrev Alphabet (p r q : ℕ) := (Fin r → ZMod p) ⊕ Fin (q-p^r)

/-- Keep coordinates 1 through r, after reserving coordinate 0 of the
constant coefficient. -/
def run (q p : ℕ) (T : Tensor (r+1)) (d i x : ℕ) : Alphabet p r q :=
  let v := value p T d i (p*x)
  .inl (fun j : Fin r => ↑v[j.val+1])

noncomputable section
attribute [local instance] Classical.propDecidable
variable [Fact p.Prime]

def Meets (p r q n D d : ℕ) [Fact p.Prime] (T : Tensor (r+1)) :=
  let H := fun (i : Fin (p^(r+1))) (x : Fin n) => run q p T d i.val x.val
  Fintype.card (Alphabet p r q) = q ∧
  0 < p^(r+1) ∧ p^(r+1) ≤ p*q ∧
  (∀ i j k : Fin (r+1), T[i.val][j.val][k.val] < p) ∧
  terms (r+1) d ≤ 6*(D+2)*(r+1)^3 ∧
  Function.Injective H ∧
  (∀ x y, x ≠ y → count (fun i => H i x = H i y) ≤ p*d ∧
    q*count (fun i => H i x = H i y) ≤ D*p^(r+1)) ∧
  (∀ i y, count (fun x => H i x = y) ≤ (n-1)/p^r+1 ∧
    q*count (fun x => H i x = y) ≤ 3*n)

variable {K : Type} [Field K] [Algebra (ZMod p) K]
variable (b : Basis (Fin (r+1)) (ZMod p) K)

theorem run_eq (i : Fin (p^(r+1))) (x : ℕ) :
    run q p (coeff b) d i.val x = .inl (view b d (points b i) x) := by
  unfold run
  rw [point_eval]
  apply congrArg Sum.inl
  funext j
  simp only [reprV,Vector.getElem_ofFn,ZMod.natCast_zmod_val]
  rfl

variable [Fintype K]

theorem meets_basis (hr : 0 < r) (hd : 1 ≤ d) (hd' : d ≤ D)
    (hq : p^r ≤ q) (hu : q ≤ 2*p^r) (hn : q ≤ n)
    (hl : p^(r+1)*p^r ≤ n) (hv : n ≤ (p^(r+1))^d*p^r)
    (hc : q*d ≤ D*p^r) : Meets p r q n D d (coeff b) := by
  let H := fun (i : Fin (p^(r+1))) (x : Fin n) => run q p (coeff b) d i.val x.val
  have he (i : Fin (p^(r+1))) (x : Fin n) : H i x =
      Sum.inl (view b d (points b i) x.val) := run_eq b i x.val
  refine ⟨?_,NeZero.pos _,?_,bounded b,?_,?_,?_,?_⟩
  · simp only [Alphabet,Fintype.card_sum,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    omega
  · rw [pow_succ']
    exact Nat.mul_le_mul_left p hq
  · exact (cubic _ _ (by omega)).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by omega)))
  · intro i j hij
    apply (points b).injective
    apply separate b hr hd hl
    funext x
    apply Sum.inl.inj (β:=Fin (q-p^r))
    rw [← he,← he]
    exact congrFun hij x
  · intro x y hxy
    have hs : count (fun i => H i x = H i y) ≤ p*d := by
      refine le_trans ?_ (collisions b (x.isLt.trans_le hv) (y.isLt.trans_le hv) (Fin.val_ne_of_ne hxy))
      rw [count_def,count_def]
      apply card_le_card_of_injOn (points b)
      · intro i hi
        have hi' : H i x = H i y := (mem_filter.mp hi).2
        rw [he,he] at hi'
        exact mem_filter.mpr ⟨mem_univ _,Sum.inl.inj hi'⟩
      · exact (points b).injective.injOn
    refine ⟨hs,(Nat.mul_le_mul_left q hs).trans ?_⟩
    rw [pow_succ']
    nlinarith only [Nat.mul_le_mul_left p hc]
  · intro i y
    have hs : count (fun x => H i x = y) ≤ (n-1)/p^r+1 := by
      cases y with
      | inl z =>
        refine le_trans (count_mono ?_) (bucket (d:=d) (n:=n) b (points b i) z)
        intro x hx
        rw [he] at hx
        exact Sum.inl.inj hx
      | inr z => simp [count,he]
    refine ⟨hs,(Nat.mul_le_mul_left q hs).trans ?_⟩
    nlinarith only [Nat.mul_le_mul_right ((n-1)/p^r) hu,Nat.mul_div_le (n-1) (p^r),
      Nat.sub_le n 1,hn]

theorem criterion (hr : 0 < r) (hd : 1 ≤ d) (hd' : d ≤ D)
    (hq : p^r ≤ q) (hu : q ≤ 2*p^r) (hn : q ≤ n)
    (hl : p^(r+1)*p^r ≤ n) (hv : n ≤ (p^(r+1))^d*p^r)
    (hc : q*d ≤ D*p^r) :
    ∃ T : Tensor (r+1), Meets p r q n D d T := by
  let K := GaloisField p (r+1)
  let : Fintype K := Fintype.ofFinite K
  let b : Basis (Fin (r+1)) (ZMod p) K :=
    Module.finBasisOfFinrankEq _ _ (GaloisField.finrank p (by omega : r+1 ≠ 0))
  exact ⟨_,meets_basis b hr hd hd' hq hu hn hl hv hc⟩

end
end PolynomialVFT.Drop

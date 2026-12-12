import OnlineReachabilityPreservers.RavelPack

/-! Concatenate the local pieces in parent order and control the
total number of occupied and unoccupied slots. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
open scoped Sigma.Lex
variable {n p L M : ℕ} {rows : Fin p → List (Fin n)}

structure Pool (rows : Fin p → List (Fin n)) (L : ℕ) (J : Type) [LinearOrder J] where
  parts : J → List (Fin n)
  parent : J → Fin p
  label : J → Fin (n+1)
  mono : Monotone parent
  sub : ∀ j, (parts j).Sublist (rows (parent j))
  width : ∀ j, (parts j).length ≤ L
  mark : ∀ ⦃j x⦄, x ∈ parts j →
    x ∈ rest rows L (parent j) ∧ 0 < early rows (parent j) x ∧ label j = key rows L (parent j) x
  identify : ∀ ⦃j k x y⦄, parent j = parent k → x ∈ parts j → y ∈ parts k →
    (x = y ∨ (rows (parent j)).idxOf x/L = early rows (parent j) y/L) → j = k

theorem assemble (nd : ∀ i, (rows i).Nodup) (pos : 0 < L) (budget : p*L ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M)
    (many : M ≤ 20*∑ i, (rest rows L i).card) :
    ∃ (J : Type) (_ : LinearOrder J) (_ : Fintype J) (a : Pool rows L J),
      Fintype.card J * L ≤ 3*M ∧ M ≤ 100*∑ j, (a.parts j).length := by
  choose parts label sub size pay mark identify using fun i => pack i (nd i) pos
  let q (i) := 2*((rows i).length/L)+1
  let J := Σₗ i : Fin p, Fin (q i)
  let parent (j : J) := j.fst
  have mono : Monotone parent := by
    rintro ⟨i,a⟩ ⟨j,b⟩ le
    rcases Sigma.Lex.le_def.mp le with h | ⟨h,_⟩
    · exact h.le
    · exact h.le
  let a : Pool rows L J := {
    parts := fun j => parts j.fst j.snd
    parent := parent
    label := fun j => label j.fst j.snd
    mono := mono
    sub := fun j => sub _ _
    width := fun j => size _ _
    mark := fun {j x} => mark j.fst j.snd x
    identify := by
      rintro ⟨i,a⟩ ⟨j,b⟩ x y eq hx hy same
      change i = j at eq
      subst j
      have e : a = b := identify i hx hy same
      subst b
      rfl }
  refine ⟨J,inferInstance,inferInstance,a,?_,?_⟩
  · simp only [J,q,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin,sum_mul,
      Nat.add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul]
    have le := (sum_le_sum (s := univ) fun i _ => Nat.div_mul_le_self (rows i).length L).trans upper
    omega
  have total : (∑ j, (a.parts j).length) = ∑ i, ∑ j, (parts i j).length := by
    rw [Fintype.sum_equiv (ofLex : J ≃ (Σ i : Fin p, Fin (q i)))
      (fun j => (a.parts j).length) (fun j => (parts j.fst j.snd).length) (fun _ => rfl),
      Fintype.sum_sigma]
  have gain := sum_le_sum (s := univ) fun i _ => pay i
  rw [← mul_sum,← total] at gain
  omega

end OnlineReachabilityPreservers.Ravel

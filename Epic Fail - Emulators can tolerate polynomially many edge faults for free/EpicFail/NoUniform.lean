import EpicFail.LongFamily
noncomputable section
namespace EpicFail.Pack
open EpicFail.Odd EpicFail.LongLegs

/-- An actual family over prime fields, with a common subset of size floor(q/8). -/
theorem prime_family (q : ℕ) [Fact q.Prime] (hq : 16 ≤ q) :
    ∃ S : Finset (ZMod q), S.card = q/8 ∧ Family (graph S) q := by
  obtain ⟨S,_,sz⟩ := Finset.exists_subset_card_eq
    (show q/8 ≤ (Finset.univ : Finset (ZMod q)).card by rw [Finset.card_univ,ZMod.card]; omega)
  exact ⟨S,sz,family (ZMod.card q) hq sz⟩

/-- C is the density constant in §4.1, A is a proposed constant in
Lemma 6.3, and N is an arbitrary starting size. Both n and L₂ exceed N. -/
theorem counterexample (C A : ℝ) (hc : 0 < C) (ha : 0 ≤ A) (N : ℕ) :
    ∃ q : ℕ, Nat.Prime q ∧ N < q/2 ∧
    ∃ (U : Type) (_ : DecidableEq U) (_ : Fintype U) (H : Edges U),
      N < Fintype.card U ∧ Family H q ∧ 1 ≤ mean H/(C*3) ∧
      ∃ s t : U, s ≠ t ∧ ∃ P : Finset (List U × List U),
        (∀ p ∈ P, Pair H s t (q/2) p) ∧
        A < (2:ℝ)^(q/2)/(8*(q:ℝ)^2) ∧
        (2:ℝ)^(q/2)/(8*(q:ℝ)^2) ≤ (P.card:ℝ)/mean H^(q/2-1) ∧
        A*(1:ℝ)^(0:ℕ)*mean H^(q/2-1) < P.card := by
  obtain ⟨a,aa⟩ := exists_nat_gt (72*A)
  obtain ⟨c,cc⟩ := exists_nat_gt (48*C)
  obtain ⟨q,hq,prime⟩ := Nat.exists_infinite_primes (20+2*N+2*a+c)
  let _ : Fact q.Prime := ⟨prime⟩
  obtain ⟨S,_,good⟩ := prime_family q (by omega)
  let H := graph S
  let _ : DecidableEq (V S) := inferInstance
  have large : A < (2:ℝ)^(q/2)/(8*(q:ℝ)^2) :=
    escape ha (by omega) (aa.trans_le (by exact_mod_cast (show a ≤ q/2 by omega)))
  have hd : C*3 ≤ mean H := by
    have b := cc.trans_le (show (c:ℝ) ≤ q by exact_mod_cast (show c ≤ q by omega))
    exact le_trans (by linarith : C*3 ≤ (q:ℝ)/16) good.avg.1
  have dpos : 0 < mean H := lt_of_lt_of_le (by positivity) hd
  have nbig : N < Fintype.card (V S) := by
    rw [good.order]
    have hp : 0 < q := by omega
    exact lt_of_lt_of_le (show N < q+128*(q/8) by omega)
      (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨s,t,P,pairs,_,le⟩ := good.pairs
  have bad : A*mean H^(q/2-1) < P.card :=
    (lt_div_iff₀ (by positivity : 0 < mean H^(q/2-1))).mp (large.trans_le le)
  have ne : s ≠ t := by
    intro eq
    have pos : (0:ℝ) < P.card := lt_of_le_of_lt (by positivity) bad
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (by exact_mod_cast pos : 0 < P.card)
    have h := pairs p hp
    have len := h.diverge.right
    obtain ⟨l,hl⟩ := peel_last (by omega : 0 < p.2.length) h.second.finish
    have nd := (List.nodup_cons.mp h.second.simple).1
    exact nd (by rw [hl,eq]; simp)
  refine ⟨q,prime,by omega,V S,inferInstance,inferInstance,H,nbig,good,?_,
    s,t,ne,P,pairs,large,le,?_⟩
  · exact (le_div_iff₀ (by positivity)).mpr (by simpa using hd)
  · simpa using bad

/-- A necessary special case of the uniform reading. Here k = 3, f = 1,
L₁ = 0, B is empty, and the vertices have degree between d/4 and 16d.
Only finite subfamilies of the admissible pairs need to be tested. -/
def Uniform (C A : ℝ) (N : ℕ) : Prop :=
  ∀ (U : Type) [DecidableEq U] [Fintype U] (H : Edges U), N < Fintype.card U →
    (∀ x, s(x,x) ∉ H) →
    ∀ ρ : Sym2 U → ℕ, Set.InjOn ρ (H : Set _) → Double H ρ 3 ∅ →
    (∅ : Blocks U).card ≤ 1*H.card → (∀ e ∈ H, (partners ∅ e).card ≤ 1) →
    (∀ u, mean H/4 ≤ (incident H u).card ∧ ((incident H u).card : ℝ) ≤ 16*mean H) →
    1 ≤ mean H/(C*3) →
    ∀ (s t : U), s ≠ t → ∀ m : ℕ, 1 ≤ m →
    ∀ P : Finset (List U × List U), (∀ p ∈ P, Pair H s t m p) →
      (P.card:ℝ) ≤ A*(1:ℝ)^(0:ℕ)*mean H^(m-1)

theorem no_uniform (C : ℝ) (hc : 0 < C) :
    ¬ ∃ A : ℝ, 0 ≤ A ∧ ∃ N : ℕ, Uniform C A N := by
  rintro ⟨A,ha,N,bound⟩
  obtain ⟨q,_,big,U,d,f,H,n,good,dense,s,t,ne,P,pairs,_,_,bad⟩ :=
    counterexample C A hc ha N
  obtain ⟨ρ,hi,hd⟩ := good.ranked
  exact bad.not_ge (bound U H n good.simple ρ hi hd good.budgets.1 good.budgets.2
    good.degrees dense s t ne (q/2) (by omega) P pairs)

end EpicFail.Pack

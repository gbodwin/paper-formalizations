import Directed.PolyRay
namespace Directed.Poly
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
    {A : I → J → ℚ} {b : I → ℚ} {d x : J → ℚ}

theorem saturated (h : optimal A b d x) :
    ∃ u, optimal A b d u ∧ ∀ z, fixedOn A b u z → ∀ i, dot (A i) z = 0 := by
  let P (n : ℕ) := ∃ u, optimal A b d u ∧ (tight A b u).card = n
  have e (v : J → ℚ) : (tight A b v).card ≤ Fintype.card I := card_le_univ _
  obtain ⟨u,o,eu⟩ := Nat.findGreatest_spec (P:=P) (e x) ⟨x,h,rfl⟩
  have no (z : J → ℚ) (g : fixedOn A b u z) (i : I) : dot (A i) z ≤ 0 := by
    by_contra! pos
    obtain ⟨t,_,a,_,p⟩ := ray o.1 g
    have opt : optimal A b d (shift u z t) :=
      ⟨a,fun w hw => by rw [dot_shift,flat o g,mul_zero,add_zero]; exact o.2 _ hw⟩
    have lt := card_lt_card (p ⟨i,pos⟩)
    rw [eu] at lt
    exact lt.not_ge (Nat.le_findGreatest (P:=P) (e _) ⟨_,opt,rfl⟩)
  refine ⟨u,o,?_⟩
  intro z g i
  have e (a : J → ℚ) : dot a (fun j => -z j) = -dot a z := by simp [dot,sum_neg_distrib]
  have v := no (fun j => -z j) (fun k hk => by rw [e,g k hk,neg_zero]) i
  rw [e] at v
  exact le_antisymm (no z g i) (neg_nonpos.mp v)

noncomputable def full (A : I → J → ℚ) : I ⊕ J → J → ℚ :=
  Sum.elim A (fun k j => if k = j then -1 else 0)
def extRhs (b : I → ℚ) : I ⊕ J → ℚ := Sum.elim b (fun _ => 0)

def rigid (A : I → J → ℚ) (b : I → ℚ) (x : J → ℚ) : Prop :=
  ∀ z, (∀ j, x j = 0 → z j = 0) → fixedOn A b x z → ∀ j, z j = 0

omit [Fintype I] in
theorem coord (A : I → J → ℚ) (x : J → ℚ) (k : J) :
    dot (full A (.inr k)) x = -x k := by simp [dot,full,ite_mul]

omit [Fintype I] in
theorem primal_full : feasible (full A) (extRhs b) x ↔ LP.Primal A b x := by
  constructor
  · intro h
    refine ⟨fun j => ?_,fun i => h (.inl i)⟩
    have q := h (.inr j)
    rw [coord] at q
    exact neg_nonpos.mp q
  rintro ⟨p,q⟩ (i|j)
  · exact q _
  rw [coord]
  exact neg_nonpos.mpr (p _)

theorem vertex (h : LP.Primal A b x) (o : ∀ y, LP.Primal A b y → dot d y ≤ dot d x) :
    ∃ u, LP.Primal A b u ∧ dot d u = dot d x ∧ rigid A b u := by
  obtain ⟨u,p,k⟩ := saturated (A:=full A) (b:=extRhs b) (d:=d) (x:=x)
    ⟨primal_full.mpr h,fun v hv => o v (primal_full.mp hv)⟩
  have a := primal_full.mp p.1
  refine ⟨u,a,le_antisymm (o u a) (p.2 x (primal_full.mpr h)),?_⟩
  intro z zero fixed j
  have e : fixedOn (full A) (extRhs b) u z := by
    rintro (i|l) eq
    · exact fixed i eq
    rw [coord] at eq ⊢
    exact neg_eq_zero.mpr (zero l (neg_eq_zero.mp eq))
  have m := k z e (.inr j)
  rw [coord] at m
  exact neg_eq_zero.mp m
end Directed.Poly

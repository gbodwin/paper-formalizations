import Ledger.Build
import Auxiliary.B6
import Auxiliary.B3
set_option exponentiation.threshold 62000
namespace VeryFaulty.Unit.Identify
open Appendix Finset
attribute [local instance] instVertex
variable {A : Appendix.Core} {g k n : ℕ}

def Outcome (n β k : ℕ) :=
  ∃ B : Block, n ≤ Fintype.card B.V ∧ Fintype.card B.V ≤ 33*n ∧ Clean B.E ∧ B.s ≠ B.t ∧
    ∀ H, FT B.E H one {(B.s,B.t)} 2 β → k ≤ H.card

theorem realize (h : A.Hard g k) (pos : 0 < A.d) (hg : 0 < g)
    (cap : (A.d*g)^2 ≤ 4*A.n) : Outcome A.n (g-1) k := by
  classical
  let d := A.d*g
  have hd : 0 < d := Nat.mul_pos pos hg
  obtain ⟨sz,G,c,s,t,st,p⟩ := build A.xi A.yi A.apart h (Nat.sub_lt hg (by decide : 0 < 1))
    hd hd le_rfl le_rfl
  let B : Block := ⟨_,G,s,t⟩
  have sz' : 2*Fintype.card B.V = 2*A.n+(3*d^2+5*d)+(3*d^2+5*d) := sz
  have hh : d ≤ d^2 := Nat.le_pow (by decide)
  change d^2 ≤ 4*A.n at cap
  refine ⟨B,by omega,by omega,c,st,fun H pres => ?_⟩
  exact (p H pres).trans (card_le_card inter_subset_left)

theorem viaB3 (h : Forced A.E A.X A.Y A.L) (pos : 0 < A.d)
    (size : Exact.Floor A.d A.n) : Outcome A.n 0 A.E.card := by
  apply realize (A := A) h.inner pos (by decide)
  rw [mul_one]
  exact size.1.trans (Nat.le_mul_of_pos_left _ (by decide))

/-- Narrow the raw gap before spacing the leaves. A linear budget for
the widened-selector proof alone would not bound the present tree size. -/
theorem viaB6 (h : A.Hard g k) (pos : 0 < A.d) (hn : 0 < A.n)
    (size : Additive.Sized A.d A.n) (larger : A.n < g^30734) :
    ∃ β, β^30734 ≤ A.n ∧ A.n < (β+1)^30734 ∧ Outcome A.n β k := by
  obtain ⟨b,lo,hi⟩ := Appendix.root A.n 30734 (by decide)
  have bp : 0 < b := by
    by_contra! fail
    rw [Nat.eq_zero_of_le_zero fail,zero_add,one_pow] at hi; omega
  have bg : b+1 ≤ g := by
    by_contra! fail
    exact larger.not_ge ((Nat.pow_le_pow_left (show g ≤ b by omega) _).trans lo)
  have h' : A.Hard (b+1) k := by
    refine ⟨h.1,h.2.1,?_⟩
    intro H sub sm
    obtain ⟨i,j,p,far⟩ := h.2.2 H sub sm
    exact ⟨i,j,p,fun a q => (Nat.add_le_add_left bg _).trans (far a q)⟩
  have p : (b*A.d)^30734 ≤ A.n^15367 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul lo size.1).trans (by rw [← pow_succ'])
  have q : (b*A.d)^2 ≤ A.n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 15367 ≠ 0)).mp
    rwa [← pow_mul]
  refine ⟨b,lo,hi,realize h' pos (Nat.succ_pos _) ?_⟩
  calc
    _ ≤ (A.d*(2*b))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = 4*(b*A.d)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ q

theorem additive {u : ℕ} (hu : 2^15364+3000000 ≤ u) (hn : u^30734 ≤ n) :
    ∃ β k, β^30734 ≤ n ∧ n < (β+1)^30734 ∧ n^20001 ≤ k^20000 ∧ Outcome n β k := by
  obtain ⟨A,g,k,_,v,d,h,l,r,_,_,_,pos⟩ := Additive.build hu hn
  subst n
  obtain ⟨b,lo,hi,o⟩ := viaB6 h pos (lt_of_lt_of_le (Nat.pow_pos (by omega)) hn) d l
  exact ⟨b,k,lo,hi,r,o⟩
end VeryFaulty.Unit.Identify

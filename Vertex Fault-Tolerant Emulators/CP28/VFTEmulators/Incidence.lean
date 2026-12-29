import VFTEmulators.Parameters
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section

variable {V : Type*} [DecidableEq V] {G : Graph V}

theorem girth_three (noLoops : ∀ x y, s(x,y) ∈ G → x ≠ y)
    (noTriangles : ∀ x y z, Adj G x y → Adj G y z → Adj G x z → False)
    (squares : ∀ x y z w, Adj G x y → Adj G y z → Adj G z w → Adj G x w → x = z ∨ y = w) :
    girthAbove G 3 := by
  intro a b hab
  have ne := noLoops a b hab
  have edgeAB : Adj G a b := ⟨ne,hab⟩
  refine ⟨ne,lt_of_not_ge ?_⟩
  intro bound
  obtain ⟨n,eq,p⟩ := attained (fun _ _ _ => unit_nat)
    (lt_of_le_of_lt bound (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _)))
  obtain ⟨m,em,S,q,_⟩ := expand_input p
  rw [eq,em] at bound
  have small : m ≤ 3 := by exact_mod_cast bound
  have sub := erase_subset s(a,b) G
  cases q with
  | nil => contradiction
  | @cons a x b i j _ _ hx q =>
    have hi := hx.2.1
    cases q with
    | nil => exact (notMem_erase _ _) hx.1.2
    | @cons _ y _ k l _ _ hy r =>
      have hk := hy.2.1
      rcases hop_small r (by omega) with ⟨_,h⟩ | ⟨_,hz⟩
      · subst y
        exact noTriangles _ _ _ (hx.1.mono sub) (hy.1.mono sub) edgeAB
      · rcases squares _ _ _ _ (hx.1.mono sub) (hy.1.mono sub) (hz.mono sub) edgeAB with h | h
        · subst y
          exact (notMem_erase _ _) hz.2
        · subst x
          exact (notMem_erase _ _) hx.1.2

section
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

abbrev Plane (K : Type*) := Bool × K × K

def incEdge (z : K × K × K) : Sym2 (Plane K) :=
  s((false,z.1,z.2.1*z.1+z.2.2),(true,z.2.1,z.2.2))

def plane (K : Type*) [Field K] [DecidableEq K] [Fintype K] : Graph (Plane K) :=
  univ.image incEdge

theorem plane_card : (plane K).card = Fintype.card K ^ 3 := by
  have hi : Function.Injective (incEdge (K := K)) := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simp [incEdge] at h
    exact Prod.ext h.1.1 (Prod.ext h.2.1 h.2.2)
  unfold plane
  rw [card_image_of_injective _ hi]
  simp [pow_succ,mul_assoc]

theorem incident {x y : Plane K} (h : s(x,y) ∈ plane K) :
    (x.1 = false ∧ y.1 = true ∧ x.2.2 = y.2.1*x.2.1+y.2.2) ∨
    (x.1 = true ∧ y.1 = false ∧ y.2.2 = x.2.1*y.2.1+x.2.2) := by
  obtain ⟨⟨a,b,c⟩,_,eq⟩ := mem_image.mp h
  unfold incEdge at eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

omit [DecidableEq K] [Fintype K] in
theorem rectangle {x y a b : K × K}
    (h1 : x.2 = a.1*x.1+a.2) (h2 : y.2 = a.1*y.1+a.2)
    (h3 : y.2 = b.1*y.1+b.2) (h4 : x.2 = b.1*x.1+b.2) :
    x = y ∨ a = b := by
  have eq : (a.1-b.1)*(x.1-y.1) = 0 := by
    calc
      _ = (a.1*x.1+a.2)-(a.1*y.1+a.2)+(b.1*y.1+b.2)-(b.1*x.1+b.2) := by ring
      _ = 0 := by rw [← h1,← h2,← h3,← h4]; ring
  rcases mul_eq_zero.mp eq with h | h
  · have same := sub_eq_zero.mp h
    right
    apply Prod.ext same
    rw [same] at h1
    exact add_left_cancel (h1.symm.trans h4)
  · have same := sub_eq_zero.mp h
    left
    apply Prod.ext same
    rw [h1,h2,same]

theorem plane_girth : girthAbove (plane K) 3 := by
  apply girth_three
  · intro x y h he
    subst y
    rcases incident h with ⟨a,b,_⟩ | ⟨a,b,_⟩ <;> simp_all
  · intro x y z h1 h2 h3
    have e1 := incident h1.2
    have e2 := incident h2.2
    have e3 := incident h3.2
    rcases e1 with ⟨a,b,_⟩ | ⟨a,b,_⟩ <;> simp [a,b] at e2 e3 <;> simp_all
  · intro x y z w h1 h2 h3 h4
    have e2 := incident h2.2
    have e3 := incident h3.2
    have e4 := incident h4.2
    rcases incident h1.2 with ⟨a,b,c⟩ | ⟨a,b,c⟩
    · simp [b] at e2
      simp [a] at e4
      simp [e2.1,e4.1] at e3
      exact (rectangle (x := x.2) (y := z.2) (a := y.2) (b := w.2) c e2.2 e3 e4.2).imp
        (Prod.ext (a.trans e2.1.symm)) (Prod.ext (b.trans e4.1.symm))
    · simp [b] at e2
      simp [a] at e4
      simp [e2.1,e4.1] at e3
      exact (rectangle (x := y.2) (y := w.2) (a := x.2) (b := z.2) c e4.2 e3 e2.2).symm.imp
        (Prod.ext (a.trans e2.1.symm)) (Prod.ext (b.trans e4.1.symm))

end

theorem supply_three : Supply 2 32 := by
  intro N hN
  by_cases big : 8 ≤ N
  · let r := Nat.sqrt (N/8)
    have hr : 0 < r := Nat.sqrt_pos.mpr (by omega)
    obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul r hr.ne'
    let : Fact (Nat.Prime p) := ⟨hp⟩
    have a : r*r ≤ N/8 := Nat.sqrt_le _
    have b : N/8 < (r+1)*(r+1) := Nat.lt_succ_sqrt _
    have c : 2*(p*p) ≤ N := by
      have := Nat.mul_le_mul hi hi
      have bnd : 8*(r*r) ≤ N := by omega
      nlinarith only [this,bnd]
    have d : N ≤ 8*p^2 := by
      have := Nat.mul_le_mul (show r+1 ≤ p from lo) (show r+1 ≤ p from lo)
      rw [pow_two]
      omega
    refine ⟨Plane (ZMod p),inferInstance,inferInstance,?_,plane (ZMod p),plane_girth,?_⟩
    · simpa [Plane,ZMod.card] using c
    · rw [plane_card,ZMod.card]
      change N^3 ≤ (32*p^3)^2
      calc
        _ ≤ (8*p^2)^3 := Nat.pow_le_pow_left d _
        _ = 512*p^6 := by ring
        _ ≤ 1024*p^6 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
  · let A : Graph Bool := {s(false,true)}
    have hne : ∀ x y, s(x,y) ∈ A → x ≠ y := by
      intro x y
      cases x <;> cases y <;> simp [A]
    have hg : girthAbove A 3 := by
      apply girth_three hne
      · intro x y z a b c
        have ha := a.1
        have hb := b.1
        have hc := c.1
        cases x <;> cases y <;> cases z <;> contradiction
      · intro x y z w a b _ _
        have ha := a.1
        have hb := b.1
        cases x <;> cases y <;> cases z <;> simp_all
    refine ⟨Bool,inferInstance,inferInstance,by simpa using hN,A,hg,?_⟩
    exact (Nat.pow_le_pow_left (show N ≤ 7 by omega) _).trans (by simp [A])

theorem theorem_1_2 {n f : ℕ} (hn : 2 ≤ n) (hf : 0 < f) (hfn : f ≤ n) :
    ∃ B : Graph (Fin n), f*n^3 ≤ (3360*B.card)^2 ∧
      ∀ H : Graph (Fin n), Emulator B H unitW f 3 → f*n^3 ≤ (3360*H.card)^2 :=
  lower_three_of_supply supply_three hn hf hfn

end
end VFTEmulators

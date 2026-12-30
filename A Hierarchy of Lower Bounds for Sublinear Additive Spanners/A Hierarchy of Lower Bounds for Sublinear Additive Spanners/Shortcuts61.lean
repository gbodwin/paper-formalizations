import Periodic61
import Mathlib.Data.Fintype.BigOperators
set_option autoImplicit false
open Modular21
namespace Periodic61
variable {k l t z : ℕ} (F : Alphabet l) {u v : Vertex F k}
  {D : Finset (Vertex F k × Vertex F k)}

theorem endpoints (p : Query F k) (i : Fin k)
    {s : Query F k} (ht : t+k ≤ z) (hz : z ≤ k*l)
    (a : point F p t = point F s t) (b : point F p z = point F s z) :
    p.1 i=s.1 i ∧ p.2 i=s.2 i := by
  let m := ticks z i - ticks t i
  have g : 0 < m := Nat.sub_pos_of_lt (window ht i)
  have j : m ≤ l := by
    have h := mono hz i
    rw [total] at h
    unfold m
    omega
  have e : ticks z i=ticks t i + m := by unfold m;have := window ht i;omega
  have x : (p.1 i).val+ticks t i*(p.2 i).val.val ≡
      (s.1 i).val+ticks t i*(s.2 i).val.val [MOD F.modulus] :=
    congrArg (fun w : Vertex F k => (w.2 i).val) a
  have y : (p.1 i).val+ticks z i*(p.2 i).val.val ≡
      (s.1 i).val+ticks z i*(s.2 i).val.val [MOD F.modulus] :=
    congrArg (fun w : Vertex F k => (w.2 i).val) b
  rw [e,Nat.add_mul,Nat.add_mul,← Nat.add_assoc,← Nat.add_assoc] at y
  have r := Alphabet.noWrap (x.add_left_cancel y)
    (Nat.mul_pos g (F.positive _ (p.2 i).property))
    (Nat.mul_pos g (F.positive _ (s.2 i).property))
    ((Nat.mul_le_mul_right _ j).trans (F.bound _ (p.2 i).property))
    ((Nat.mul_le_mul_right _ j).trans (F.bound _ (s.2 i).property))
  have c := Nat.eq_of_mul_eq_mul_left g r
  rw [c] at x
  exact ⟨Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) x).eq_of_lt_of_lt
    (p.1 i).isLt (s.1 i).isLt),Subtype.ext (Fin.ext c)⟩

def Uses (q : Query F k) (e : Vertex F k × Vertex F k) :=
  e.1.1.val+k ≤ e.2.1.val ∧ e.1=point F q e.1.1 ∧ e.2=point F q e.2.1

theorem exclusive {p q : Query F k} {e : Vertex F k × Vertex F k}
    (a : Uses F p e) (b : Uses F q e) : p=q := by
  have f (i : Fin k) := endpoints F p i a.1 (show e.2.1.val ≤ k*l by omega)
    (a.2.1.symm.trans b.2.1) (a.2.2.symm.trans b.2.2)
  exact Prod.ext (funext fun i => (f i).1) (funext fun i => (f i).2)

theorem big {E : Vertex F k → Vertex F k → Prop}
    (g : ∀ x y, E x y → reach (edge F) x y)
    (p : Way E u v t) (h : u.1.val+t*(k-1)<v.1.val) :
    ∃ a b, E a b ∧ a.1.val+k ≤ b.1.val ∧ reach (edge F) u a ∧ reach (edge F) b v := by
  have all {x y : Vertex F k} {n : ℕ} (s : Way E x y n) : reach (edge F) x y := by
    induction s with
    | nil => exact ⟨_,.nil _⟩
    | arc e => exact g _ _ e
    | join _ _ ih jh =>
      obtain ⟨_,r⟩ := ih
      obtain ⟨_,z⟩ := jh
      exact ⟨_,.join r z⟩
  induction p with
  | nil => simp at h
  | arc e => exact ⟨_,_,e,by rw [one_mul] at h;omega,⟨_,.nil _⟩,⟨_,.nil _⟩⟩
  | @join x y z i j a b ih jh =>
    rw [Nat.add_mul] at h
    by_cases s : x.1.val+i*(k-1)<y.1.val
    · obtain ⟨f,c,e,t,w,_,r⟩ := ih s
      obtain ⟨_,l⟩ := all b
      exact ⟨f,c,e,t,w,_,.join r l⟩
    obtain ⟨f,c,e,t,⟨_,r⟩,w⟩ := jh (by omega)
    obtain ⟨_,l⟩ := all a
    exact ⟨f,c,e,t,⟨_,.join l r⟩,w⟩

/-- The graph has diameter exactly k*l whenever a query exists. -/
theorem diameter (q : Query F k) :
    (∀ (a b : Vertex F k) n, Way (edge F) a b n → n ≤ k*l) ∧
    ∃ a b : Vertex F k, Way (edge F) a b (k*l) ∧ ∀ n, Way (edge F) a b n → n=k*l := by
  constructor
  · intro a b n w
    have := (project F w).1
    omega
  refine ⟨_,_,route F q le_rfl,fun n w => ?_⟩
  simpa [point,eq_comm] using (project F w).1

open scoped Classical in
theorem lemma61 (hl : 2 ≤ l) (bound : z*(k-1)<k*l)
    (g : ∀ x y, (x,y) ∈ D → reach (edge F) x y)
    (small : ∀ x y, reach (edge F) x y → ∃ n ≤ z, Way (fun x y => (x,y) ∈ D) x y n) :
    (F.modulus*(Fintype.card (Label F)))^k ≤ D.card := by
  classical
  have select (q : Query F k) : ∃ e : ↥D, Uses F q e.val := by
    obtain ⟨m,h,w⟩ := small _ _ ⟨_,route F q (le_refl (k*l))⟩
    have s := (Nat.mul_le_mul_right (k-1) h).trans_lt bound
    obtain ⟨x,y,f,t,p,r⟩ := big F (E:=fun x y => (x,y) ∈ D) g w (by simpa [point] using s)
    obtain ⟨_,a⟩ := g _ _ f
    obtain ⟨_,b⟩ := p
    obtain ⟨_,c⟩ := r
    exact ⟨⟨(x,y),f⟩,t,unique F hl q ⟨_,b⟩ ⟨_,.join a c⟩,
      unique F hl q ⟨_,.join b a⟩ ⟨_,c⟩⟩
  choose e use using select
  have inj : Function.Injective e := by
    intro a b h
    have p := use a
    rw [h] at p
    exact exclusive F p (use b)
  have h := Fintype.card_le_of_injective e inj
  simpa only [Query,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,mul_pow] using h
end Periodic61

import WireLength
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Hierarchy.High Finset
variable {G : Graph (Expanded F J t V)} {W : Finset (Expanded F J t V)}
  {E : Local F J V}
  (sub : ∀ x y, G.adj x y → graph F J P t E x y)

include sub in
theorem many (h : Thick G W) {e : Bridge F J} {j : Fin (t-1)}
    (m : middle F J (V:=V) e j ∈ W) : t ≤ W.card := by
  have here : wire F J P t e (j.val+1) ∈ W := by
    simpa [wire,middle,show j.val+1<t by omega] using m
  have down (n : ℕ) (l : n ≤ j.val+1) : wire F J P t e (j.val+1-n) ∈ W := by
    induction n with
    | zero => exact here
    | succ n ih =>
      rw [show j.val+1-(n+1)=j.val+1-n-1 by omega]
      exact (spread F J P sub h (by omega) (by omega) (ih (by omega))).1
  have all (i : ℕ) (l : i+1<t) : wire F J P t e (i+1) ∈ W := by
    induction i with
    | zero => simpa using down j.val (by omega)
    | succ i ih => exact (spread F J P sub h (by omega) (by omega) (ih (by omega))).2
  let f : Fin t → ↥W := fun i => ⟨wire F J P t e i.val,by
    cases i with
    | mk i g =>
      cases i with
      | zero => simpa using down (j.val+1) le_rfl
      | succ i => exact all i g⟩
  have key (x : Fin t) (y : Fin t) (z : f x=f y) (p : 0 < y.val) : x=y := by
    have u : wire F J P t e x.val=middle F J e ⟨y.val-1,by omega⟩ := by
      rw [show wire F J P t e x.val=wire F J P t e y.val from congrArg Subtype.val z]
      simp [wire,middle,p.ne']
    exact Fin.ext ((pin F J P u).2.trans (Nat.sub_add_cancel p))
  have inj : Function.Injective f := by
    intro x y z
    by_cases a : 0 < y.val
    · exact key x y z a
    by_cases b : 0 < x.val
    · exact (key y x z.symm b).symm
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective f inj

def cell (i : Fin (2*l-1)) (x : Site F J) (a : V) : Expanded F J t V :=
  .inr (.inl (i,x,a))

include sub in
theorem inside (h : Thick G W) (m : W.card<t) (ht : 2≤t)
    {u v} (a : u ∈ W) (b : v ∈ W) (e : G.adj u v) :
    ∃ i x c d, u=cell F J i x c ∧ v=cell F J i x d ∧
      (E (i.val+1) x c d ∨ E (i.val+1) x d c) := by
  have bad (w : Bridge F J) (j : ℕ) (k : j<t)
      (s : wire F J P t w j ∈ W) (r : wire F J P t w (j+1) ∈ W) : False := by
    by_cases z : j=0
    · subst j
      have y : middle F J (V:=V) w ⟨0,by omega⟩ ∈ W := by simpa [wire,middle,show 1<t by omega] using r
      exact m.not_ge (many F J P sub h y)
    have y : middle F J (V:=V) w ⟨j-1,by omega⟩ ∈ W := by simpa [wire,middle,z,k] using s
    exact m.not_ge (many F J P sub h y)
  rcases sub _ _ e with q|q
  · cases q with
    | part z => exact False.elim (bad _ _ z a b)
    | @inner i x c d u v k =>
      exact ⟨⟨i-1,by omega⟩,x,c,d,by simp [cell,put,u,v],by simp [cell,put,u,v],
        Or.inl (by simpa [Nat.sub_add_cancel u] using k)⟩
  cases q with
  | part z => exact False.elim (bad _ _ z b a)
  | @inner i x c d u v k =>
    exact ⟨⟨i-1,by omega⟩,x,d,c,by simp [cell,put,u,v],by simp [cell,put,u,v],
      Or.inr (by simpa [Nat.sub_add_cancel u] using k)⟩
end Tower
end

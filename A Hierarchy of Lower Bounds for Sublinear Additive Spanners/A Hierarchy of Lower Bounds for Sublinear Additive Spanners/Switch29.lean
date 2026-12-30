import Drift29
import Contract61
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

namespace Drift
variable {s N m : ℕ}

abbrev Child := Bool × Label F
def ports : Unequal.Ports F F (Child F) where
  left := ⟨fun a => (false,a), fun _ _ w => (Prod.mk.inj w).2⟩
  right := ⟨fun a => (true,a), fun _ _ w => (Prod.mk.inj w).2⟩
  separate _ _ w := Bool.false_ne_true (Prod.mk.inj w).1

abbrev H (t : ℕ) := Unequal.edge F F (ports F) (pairEdge (fun _ => True)) t
abbrev input (t : ℕ) (x y : Fin F.modulus) : Expanded F F t (Child F) := .inl (false,(x,y))

theorem go (hl : 2≤l) (ht : 0<t) (x y : Fin F.modulus) (a : Label F) :
    Walk (H F t) (input F t x y) (put F F t 1 (plus F x a,y) (false,a)) t := by
  let e : Bridge F F := (⟨0,by omega⟩,(x,y),.inl a)
  have z := Cyl.readWalk (Unequal.travel F F (ports F) (pairEdge (fun _ => True)) e ht)
  simp [e,beginAt,endAt,put,input,show 1<2*l by omega] at z ⊢;exact z

theorem exchange (hl : 2≤l) (ht : 0<t) (x z y : Fin F.modulus) (a b : Label F)
    (g : x.val+a.val.val=z.val+b.val.val) :
    ∃ n, Walk (H F t) (input F t x y) (input F t z y) n := by
  have eq : plus F x a=plus F z b := Fin.ext (congrArg (· % F.modulus) g)
  have w := go F hl ht x y a
  rw [eq] at w
  let site' := (plus F z b,y)
  have inner (c : Label F) : H F t (put F F t 1 site' (false,c)) (put F F t 1 site' (true,a)) :=
    .inl (.inner (by decide) (by omega) (.inl ⟨rfl,rfl,trivial⟩))
  have path := Walk.join w (.step (inner a))
  have path' := Walk.join (go F hl ht z y b) (.step (inner b))
  exact ⟨_, .join path (path'.rev.mono (fun _ _ e => Or.symm e))⟩

theorem repeated (hl : 2≤l) (ht : 0<t) (y : Fin F.modulus) (a b : Label F)
    (g : b.val.val<a.val.val) (j : ℕ) (u : j*(a.val.val-b.val.val)<F.modulus) :
    ∃ n, Walk (H F t) (input F t ⟨0,by omega⟩ y)
      (input F t ⟨j*(a.val.val-b.val.val),u⟩ y) n := by
  induction j with
  | zero => simp only [Nat.zero_mul];exact ⟨_, .nil _⟩
  | succ j ih =>
    have v : j*(a.val.val-b.val.val)<F.modulus := by rw [Nat.succ_mul] at u;omega
    obtain ⟨_,p⟩ := ih v
    obtain ⟨_,q⟩ := exchange F hl ht ⟨_,v⟩ ⟨_,u⟩ y a b (by simp only [Nat.succ_mul];omega)
    exact ⟨_, .join p q⟩
end Drift
end Tower
end

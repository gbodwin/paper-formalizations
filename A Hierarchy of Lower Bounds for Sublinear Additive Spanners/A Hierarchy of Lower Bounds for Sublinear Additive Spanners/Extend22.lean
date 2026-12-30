import Scale22
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


namespace Jump
open Fintype
variable {m n a b : ℕ}
def boundUp (F : Alphabet 2) (n : ℕ) (h : F.modulus≤n) : Alphabet 2 :=
  ⟨n,F.letter,F.positive,fun i m => (F.bound i m).trans h,F.free⟩

theorem more (F : Alphabet 2) (h : F.modulus≤n) :
    card (Label F)≤card (Label (boundUp F n h)) :=
  card_le_of_injective
    (fun z : Label F => (⟨⟨z.val.val,by change z.val.val<n+1;have := z.val.isLt;omega⟩,z.property⟩ : Label (boundUp F n h)))
    (by intro i j e;exact Subtype.ext (Fin.ext (congrArg (fun z => z.val.val) e)))

theorem supply (hb : 4^(2*(2*a+6)+3)≤b) (hn : 2≤n) (g : n≤b^(2*a+6)) :
    ∃ F : Alphabet 2, F.modulus=n ∧ n ≤ card (Label F)*b^6 := by
  have t : 1<b := lt_of_lt_of_le (one_lt_pow₀ (by decide) (by omega)) hb
  by_cases r : n<b^3
  · let F : Alphabet 2 := ⟨n,fun x => x=1,by simp,by simpa using hn,
      by intro x h s u k v y m;exact (k y m).trans h.symm⟩
    have pos : Nonempty (Label F) := ⟨⟨⟨1,by change 1<n+1;omega⟩,rfl⟩⟩
    refine ⟨F,rfl,r.le.trans ((Nat.pow_le_pow_right (by omega : 0<b) (by decide : 3≤6)).trans ?_)⟩
    clear_value F
    apply Nat.le_mul_of_pos_left
    exact Fintype.card_pos_iff.mpr pos
  have p : ∃ j, n < b^(j+4) := ⟨2*a+6,g.trans_lt (pow_lt_pow_right₀ t (by omega))⟩
  let j := Nat.find p
  have z : j ≤ 2*a+6 := Nat.find_min' p (g.trans_lt (pow_lt_pow_right₀ t (by omega)))
  have lo : b^(j+3) ≤ n := by
    by_cases v : j=0
    · simpa [v] using le_of_not_gt r
    have w := Nat.find_min p (show j-1<j by omega)
    rwa [show j-1+4=j+3 by omega,not_lt] at w
  have u : (2+2)^(2*j+3)≤b := (Nat.pow_le_pow_right (by decide : 0<4) (by omega)).trans hb
  let F := Radix.dense (by decide : 2≤2) u
  refine ⟨boundUp F n lo,rfl,le_trans ?_ (Nat.mul_le_mul_right _ (more F lo))⟩
  unfold F;rw [Radix.count,← pow_add]
  exact (Nat.find_spec p).le.trans (Nat.pow_le_pow_right (by omega) (by change j+4≤j+6;omega))
end Jump

end Tower
end

import PackFactor
set_option autoImplicit false
namespace Bridge.Clean.Hop.Packing
open Dye Core
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {n p H k L B T h d M : Nat}

def Apart (a b : Palette P) := ∀ r, a r → b r → False

theorem pairNum {x y z t g i j : Nat} (l : g ≤ i)
    (a : j ≤ x+y) (b : j ≤ z+y) (c : j ≤ x+t) :
    (i+g)*j ≤ g*z+i*x + (g*t+i*y) := by
  obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le l
  subst i
  have h := Nat.mul_le_mul_left u a
  have e := Nat.mul_le_mul_left g b
  have f := Nat.mul_le_mul_left g c
  simp only [Nat.mul_add,Nat.add_mul] at *
  omega

theorem paired {F G : Palette P → Nat} (nd : ps.Nodup) (hd : 2*L ≤ d+1)
    (stop : ∀ a b, Apart a b → 1 ≤ F a + G b)
    (a b : Palette P) (ab : Apart a b)
    (empty : ∀ r ∈ ps, ¬a r ∧ ¬b r) :
    ((d+1)^ps.length)^L ≤ trial ps (d+1) F L a + trial ps (d+1) G L b := by
  induction ps generalizing a b with
  | nil =>
    have base : ∀ (C : Palette P → Nat) i z, trial [] (d+1) C i z=C z := by
      intro C i z
      induction i generalizing z with
      | zero => rfl
      | succ i ih =>
        rw [trial,sumD,ih]
        apply congrArg C; funext x; simp [enlarge]
    simpa only [base,List.length_nil,Nat.pow_zero,Nat.one_pow] using stop _ _ ab
  | cons r l ih =>
    obtain ⟨nr,n⟩ := List.nodup_cons.mp nd
    have h := empty r (by simp)
    have t : ∀ q ∈ l, ¬a q ∧ ¬b q := fun _ m => empty _ (by simp [m])
    rw [factor nr,factor nr,List.length_cons,Nat.pow_succ, Nat.mul_pow,Nat.mul_comm,
      ← tally d L]
    apply pairNum (few hd) (ih n _ _ ab t)
    · apply ih n
      · intro x p w; rcases p with p|p
        · exact ab x p w
        subst x; exact h.2 w
      intro x m; exact ⟨fun p => p.elim (t x m).1 (fun e => nr (e ▸ m)),(t x m).2⟩
    apply ih n
    · intro x p w; rcases w with w|w
      · exact ab x p w
      subst x; exact h.1 p
    intro x m; exact ⟨(t x m).1,fun p => p.elim (t x m).2 (fun e => nr (e ▸ m))⟩

end Bridge.Clean.Hop.Packing

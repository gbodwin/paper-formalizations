import TokenProof.Ports
open Finset SimpleGraph Amplification Amplification.Product
open scoped Classical
namespace TokenProof
noncomputable section
variable {a b h k u : ℕ}

lemma submul (hh : 0 < h) (a b : ℕ) : load h (a+b) ≤ load h a * load h b := by
  induction b with
  | zero => simp [load]
  | succ b ih =>
    rw [← Nat.add_assoc]; simp only [load, Nat.mul_add (load h a)]
    apply Nat.add_le_add ih
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hh,Nat.succ_mul]
    have up := (grow hh b).1
    rw [load] at up
    have le : load h b ≤ ((load h b+h-1)/h)*h := by nlinarith
    have t := Nat.mul_le_mul_left (load h a) le
    rw [← mul_assoc] at t
    omega

lemma pos (h k : ℕ) : 0 < load h k := by
  have := mono (h := h) (Nat.zero_le k)
  rwa [load] at this

lemma lower (hh : 0 < h) (hk : 0 < k) {m e : ℕ}
    (owned : m ≤ 4*(u*a)*b)
    (accounted : u^k*(load h k*a)*b ≤ load h (k+k-1)*(e*2)) :
    m*u^(k-1) ≤ 8*load h (k-1)*e := by
  apply Nat.le_of_mul_le_mul_left _ (pos h k)
  have ub : load h (k+k-1) ≤ load h k*load h (k-1) := by
    rw [show k+k-1 = k+(k-1) by omega]; exact submul hh _ _
  calc
    _ ≤ load h k*(4*(u*a)*b*u^(k-1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ owned)
    _ = 4*(u^k*(load h k*a)*b) := by rw [power hk]; ring
    _ ≤ 4*(load h (k+k-1)*(e*2)) := Nat.mul_le_mul_left _ accounted
    _ ≤ 4*((load h k*load h (k-1))*(e*2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ub)
    _ = _ := by ring

variable {V R : Type} {T : Finset V} [Fintype R] {f g : R → T}

omit [Fintype R] in
lemma ports_used (P : Plan f g a h k) (hk : 0 < k) (ha : 0 < a) :
    T.card^k ≤ (terminals (requests P hk)).card ∧
    (terminals (requests P hk)).card ≤ 2*T.card^k := by
  let A := (univ : Finset (Fin k → T)).image (first hk)
  let B := (univ : Finset (Fin k → T)).image (last hk)
  have ca : A.card = T.card^k := by
    unfold A
    rw [card_image_of_injective _ (show Function.Injective (first hk (T := T)) from ports_inj _)]
    simp
  have cb : B.card ≤ T.card^k := card_image_le.trans (by simp)
  constructor
  · rw [← ca]; apply card_le_card
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    let z : UnitToken T a h k := (v,⟨0,Nat.mul_pos (pos h k) ha⟩)
    exact Detail.terminal_iff.mpr (.inl ⟨demand P hk z,mem_image_of_mem _ (mem_univ _),rfl⟩)
  · apply le_trans _ ((card_union_le A B).trans (show A.card+B.card ≤ 2*T.card^k by omega))
    apply card_le_card
    intro x hx
    rcases Detail.terminal_iff.mp hx with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
    · obtain ⟨z,_,rfl⟩ := mem_image.mp hp
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · obtain ⟨z,_,rfl⟩ := mem_image.mp hp
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
end
end TokenProof

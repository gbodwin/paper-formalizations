import VFTEmulators.Parameters
namespace VFTEmulators
open scoped ENNReal

/-- The order and density content of Conjecture 5.1. Exact girth is encoded
by the shortest edge-deletion distance. The constant C may depend on k. -/
def GirthFamily (k C : ℕ) : Prop :=
  ∀ L : ℕ, ∃ V : Type, ∃ _ : Fintype V, ∃ _ : DecidableEq V,
    L ≤ Fintype.card V ∧ ∃ G : Graph V, girthAbove G (2*k) ∧
      (∃ x y, s(x,y) ∈ G ∧ dist (G.erase s(x,y)) unitW ∅ x y = ↑(2*k+1 : ℕ)) ∧
      Fintype.card V^(k+1) ≤ (C*G.card)^k

theorem lower_at_order {n f k C m : ℕ} (hk : 3 ≤ k)
    (hp : 0 < m) (hm : 2*m ≤ n) (sq : f ≤ m*m) (ms : m*m ≤ 4*f)
    {V : Type} [Fintype V] [DecidableEq V] {G : Graph V}
    (hv : Fintype.card V ≤ n/m) (hg : girthAbove G (2*k-1))
    (hc : (n/m)^(k+1) ≤ (C*G.card)^k) :
    ∃ B : Graph (Fin n), ∀ H : Graph (Fin n), Emulator B H unitW f (2*k-1) →
      n^(2*(k+1))*f^(k-1) ≤ (64*k*C*H.card)^(2*k) := by
  obtain ⟨_,hn'⟩ := scale_floor hp hm
  obtain ⟨i⟩ := copy_embedding hv
  refine ⟨pad i (blowup G m),?_⟩
  intro H h
  have r := theorem_1_3_reduction hg sq (padding i.injective (by omega) h)
  have sz := r.trans (Nat.mul_le_mul_left _ (restrict_card i.injective H))
  have q : n^2 ≤ 16*(n/m)^2*f := by
    calc
      _ ≤ (2*(n/m)*m)^2 := Nat.pow_le_pow_left hn' _
      _ = 4*(n/m)^2*(m*m) := by ring
      _ ≤ 4*(n/m)^2*(4*f) := Nat.mul_le_mul_left _ ms
      _ = _ := by ring
  calc
    _ = (n^2)^(k+1)*f^(k-1) := by rw [pow_mul]
    _ ≤ (16*(n/m)^2*f)^(k+1)*f^(k-1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left q _)
    _ = 16^(k+1)*((n/m)^(k+1))^2*f^(2*k) := by
      rw [mul_pow,mul_pow,← pow_mul, Nat.mul_comm 2 (k+1),pow_mul (n/m),mul_assoc,← pow_add]
      rw [show k+1+(k-1) = 2*k by omega]
    _ ≤ 16^(2*k)*((C*G.card)^k)^2*f^(2*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_left hc _))
    _ = (16*C*(G.card*f))^(2*k) := by
      rw [← pow_mul, Nat.mul_comm k 2, mul_pow,mul_pow,mul_pow]
      ring
    _ ≤ (16*C*(4*k*H.card))^(2*k) := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ sz) _
    _ = _ := by rw [show 16*C*(4*k*H.card) = 64*k*C*H.card by ring]


/-- A single infinite family supplies arbitrarily large orders for each f.
Each such order extends to a whole interval of padded orders. -/
theorem theorem_1_3_family {k C f : ℕ} (supply : GirthFamily k C)
    (hk : 3 ≤ k) (hf : 1 ≤ f) (L : ℕ) :
    ∃ n₀ : ℕ, L ≤ n₀ ∧ f ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → n ≤ 2*n₀ →
      ∃ B : Graph (Fin n), ∀ H : Graph (Fin n), Emulator B H unitW f (2*k-1) →
        n^(2*(k+1))*f^(k-1) ≤ (64*k*(4*C)*H.card)^(2*k) := by
  obtain ⟨m,hp,_,sq,ms⟩ := square_scale (show 6 ≤ f+6 by omega) hf (by omega)
  obtain ⟨V,iv,dv,large,G,hg,_,hc⟩ := supply (L+f+2)
  let N := Fintype.card V
  have hn : N ≤ N*m := Nat.le_mul_of_pos_right _ hp
  change L+f+2 ≤ N at large
  refine ⟨N*m,by omega,by omega,?_⟩
  intro n lo hi
  have hm : 2*m ≤ n := (Nat.mul_le_mul_right m (by omega : 2 ≤ N)).trans lo
  apply lower_at_order (G := G) hk hp hm sq ms ((Nat.le_div_iff_mul_le hp).mpr lo)
  · intro x y e
    obtain ⟨ne,h⟩ := hg x y e
    exact ⟨ne,lt_of_le_of_lt (by exact_mod_cast (Nat.sub_le (2*k) 1)) h⟩
  have le : n/m ≤ 2*N := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [mul_assoc]
    exact (Nat.div_mul_le_self n m).trans hi
  calc
    _ ≤ (2*N)^(k+1) := Nat.pow_le_pow_left le _
    _ = 2^(k+1)*N^(k+1) := mul_pow ..
    _ ≤ (2^2)^k*(C*G.card)^k :=
      Nat.mul_le_mul (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)) hc
    _ = _ := by rw [← mul_pow,← mul_assoc]; rfl

end VFTEmulators

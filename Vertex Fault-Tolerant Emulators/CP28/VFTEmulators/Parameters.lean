import VFTEmulators.Padding

namespace VFTEmulators
open Finset

/-- Explicit size-controlled girth premise, including the spacing of available orders. -/
def Supply (k C : ℕ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ V : Type, ∃ _ : Fintype V, ∃ _ : DecidableEq V,
    Fintype.card V ≤ N ∧ ∃ G : Graph V, girthAbove G (2*k-1) ∧ N^(k+1) ≤ (C*G.card)^k

theorem scale_floor {n m : ℕ} (hm : 0 < m) (hn : 2*m ≤ n) :
    2 ≤ n/m ∧ n ≤ 2*(n/m)*m := by
  have hc := (Nat.le_div_iff_mul_le hm).mpr hn
  have ht := Nat.lt_mul_div_succ n hm
  refine ⟨hc,ht.le.trans ?_⟩
  rw [mul_comm m]
  exact Nat.mul_le_mul_right _ (by omega)

theorem copy_embedding {V : Type} [Fintype V] {n m : ℕ} (hv : Fintype.card V ≤ n/m) :
    Nonempty (Copies V m ↪ Fin n) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Copies,Fintype.card_prod,Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ hv).trans (Nat.div_mul_le_self _ _)

theorem identity_emulator {V : Type*} (G : Graph V) (f : ℕ) :
    Emulator G G unitW f 3 := by
  apply of_edges (by decide)
  intro F _ x y hx hy e
  exact (edge _ hx hy e).trans ((edge _ hx hy e).trans
    (le_mul_of_one_le_left zero_le (by norm_num)))

theorem lower_three_of_supply {n f C : ℕ} (supply : Supply 2 C)
    (hn : 2 ≤ n) (hf : 0 < f) (hfn : f ≤ n) :
    ∃ B : Graph (Fin n), f*n^3 ≤ (105*C*B.card)^2 ∧
      ∀ H : Graph (Fin n), Emulator B H unitW f 3 → f*n^3 ≤ (105*C*H.card)^2 := by
  let m := max 1 (f/3)
  have hp : 0 < m := by unfold m; omega
  have hm : 2*m ≤ n := by unfold m; omega
  have hfm : f ≤ 5*m := by unfold m; omega
  obtain ⟨hnm,hn'⟩ := scale_floor hp hm
  obtain ⟨V,iv,dv,hv,G,hg,hc⟩ := supply (n/m) hnm
  obtain ⟨i⟩ := copy_embedding hv
  let B := pad i (blowup G m)
  have all : ∀ H : Graph (Fin n), Emulator B H unitW f 3 → f*n^3 ≤ (105*C*H.card)^2 := by
    intro H h
    have a := padding i.injective (by decide : 0 < 3) h
    have b : G.card*(m*m) ≤ 15*(restrictTo i H).card := by
      by_cases h3 : 3*m ≤ f
      · exact theorem_1_2_reduction hg a h3 hp
      · have eq : m = 1 := by unfold m at *; omega
        have z := blowup_lower hg a
        have s : min (m*m) (f/2+1) = m*m := by rw [eq]; omega
        rw [s] at z
        exact z.trans (by change _ * 3 ≤ _; omega)
    have sz := b.trans (Nat.mul_le_mul_left _ (restrict_card i.injective _))
    calc
      _ ≤ (5*m)*(2*(n/m)*m)^3 := Nat.mul_le_mul hfm (Nat.pow_le_pow_left hn' _)
      _ = 40*(n/m)^3*(m*m)^2 := by ring
      _ ≤ 49*(C*G.card)^2*(m*m)^2 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by decide) hc)
      _ = (7*C*(G.card*(m*m)))^2 := by ring
      _ ≤ (7*C*(15*H.card))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ sz) _
      _ = _ := by ring
  exact ⟨B,all B (identity_emulator B f),all⟩

theorem square_scale {f n : ℕ} (hn : 6 ≤ n) (hf : 1 ≤ f) (hf' : f ≤ n) :
    ∃ m : ℕ, 0 < m ∧ 2*m ≤ n ∧ f ≤ m*m ∧ m*m ≤ 4*f := by
  let m := scale 1 f false
  have a : f ≤ m*m := by simpa [power,pow_two,m] using (scale_exact 1 f false).1
  have hp : 0 < m := by
    by_contra! he
    rw [show m = 0 by omega] at a
    simp at a
    omega
  have b : (m-1)*(m-1) < f := by
    simpa [power,pow_two] using (scale_exact 1 f false).2 (m-1) (by change _ < m; omega)
  have c : m ≤ n/2 := by
    by_contra! h
    have h' := Nat.mul_le_mul (show n/2 ≤ m-1 by omega) (show n/2 ≤ m-1 by omega)
    have d := Nat.mul_le_mul_left (n/2) (show 3 ≤ n/2 by omega)
    omega
  refine ⟨m,hp,by omega,a,?_⟩
  by_cases hm : m = 1
  · rw [hm]; omega
  have d := Nat.mul_le_mul (show m ≤ 2*(m-1) by omega) (show m ≤ 2*(m-1) by omega)
  nlinarith only [d,b]

theorem theorem_1_3_of_supply {n f k C : ℕ} (supply : Supply k C) (hk : 3 ≤ k)
    (hn : 6 ≤ n) (hf : 1 ≤ f) (hfn : f ≤ n) :
    ∃ B : Graph (Fin n), ∀ H : Graph (Fin n), Emulator B H unitW f (2*k-1) →
      n^(2*(k+1))*f^(k-1) ≤ (64*k*C*H.card)^(2*k) := by
  obtain ⟨m,hp,hm,sq,ms⟩ := square_scale hn hf hfn
  obtain ⟨hnm,hn'⟩ := scale_floor hp hm
  obtain ⟨V,iv,dv,hv,G,hg,hc⟩ := supply (n/m) hnm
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

end VFTEmulators

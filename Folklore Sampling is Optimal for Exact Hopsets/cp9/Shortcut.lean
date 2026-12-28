import Lifted

namespace BH
open Sample

def Side (p : ℕ) := (10*p).sqrt.sqrt+1

theorem side_large (p : ℕ) : 10*p < (Side p*Side p)*(Side p*Side p) :=
  Nat.sqrt_lt.mp (Nat.lt_succ_sqrt (10*p).sqrt)

theorem side_small (p : ℕ) (hp : 1 ≤ p) : (Side p)^4 ≤ 160*p := by
  let a := (10*p).sqrt.sqrt
  have h₀ : 1 ≤ a := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  have h₁ : a*a ≤ (10*p).sqrt := Nat.sqrt_le _
  have h₂ : (a*a)*(a*a) ≤ 10*p := (Nat.mul_le_mul h₁ h₁).trans (Nat.sqrt_le _)
  have hh := Nat.pow_le_pow_left (show Side p ≤ 2*a by change a+1 ≤ _; omega) 4
  linarith only [hh,h₂]

def Resistance (n p : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (h : V → ℕ),
    Fintype.card V = n ∧ Layered E h ∧
    ∀ (H : Finset (V × V)) D, H.card ≤ p → Shortcut E H D → n ≤ 64*(Side p)^3*D

theorem trivial_resist (n p : ℕ) (hn : 2 ≤ n) (small : n ≤ 64*(Side p)^3) : Resistance n p := by
  let E := fun u v : Fin n => v.val = u.val + 1
  refine ⟨Fin n,inferInstance,E,Fin.val,Fintype.card_fin n,fun _ _ e => e,?_⟩
  intro H D _ sol
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have ne : u ≠ v := by simp [u,v]
  obtain ⟨m,hm,q⟩ := sol.2 u v ⟨1,.cons (v:=v) rfl (.nil _)⟩
  have same {x y} {F : Fin n → Fin n → Prop} (a : Directed F x y 0) : x = y := by cases a; rfl
  have hd : 1 ≤ D := by
    by_contra! h
    have : m = 0 := by omega
    subst m
    exact ne (same q)
  exact small.trans (Nat.le_mul_of_pos_right _ hd)

theorem shortcut_lower (n p : ℕ) (hn : 2 ≤ n) : Resistance n p := by
  let w := Side p
  let B := 16*w^3
  have hw : 0 < w := Nat.succ_pos _
  have hB : 0 < B := by unfold B; positivity
  by_cases hb : n ≤ 64*w^3
  · exact trivial_resist n p hn hb
  let k := (n/B).log2
  let L := 2^k
  have hq : 0 < n/B := Nat.div_pos (by unfold B; omega) hB
  have hl : L ≤ n/B := Nat.log2_self_le hq.ne'
  have hlp : 0 < L := Nat.two_pow_pos _
  have hhi : n < (L*2)*B := by
    apply (Nat.div_lt_iff_lt_mul hB).mp
    unfold L k
    rw [← pow_succ]
    exact Nat.lt_log2_self
  let N := (L+1)*(2*w*(4*w*w))
  have hsize : N ≤ n := by
    have hh := (Nat.le_div_iff_mul_le hB).mp hl
    unfold B at hh
    unfold N
    linarith only [hh,Nat.mul_le_mul_right (w^3) hlp]
  let V := (Fin (L+1) × Fin (2*w) × Fin (4*w*w)) ⊕ Fin (n-N)
  let h : V → ℕ := Sum.elim (fun v => v.1.val) (fun _ => 0)
  let r : V → ℕ := Sum.elim (fun v => v.2.1.val) (fun _ => 0)
  let y : V → ℤ := Sum.elim (fun v => (v.2.2.val:ℤ)) (fun _ => 0)
  have hh : ∀ v, h v ≤ 2^k := by
    rintro (⟨i,a,b⟩|_)
    · exact Nat.le_of_lt_succ i.isLt
    · exact Nat.zero_le _
  have full : ∀ i ≤ 2^k, ∀ x < 2*w, ∀ z : ℤ, 0 ≤ z → z < 4*(w:ℤ)*w →
      ∃ v, h v = i ∧ r v = x ∧ y v = z := by
    intro i hi x hx z hz hz'
    have hs : z.toNat < 4*w*w := by
      have : (z.toNat:ℤ) < 4*(w:ℤ)*w := by rw [Int.toNat_of_nonneg hz]; exact hz'
      exact_mod_cast this
    exact ⟨Sum.inl (⟨i,Nat.lt_succ_of_le hi⟩,⟨x,hx⟩,⟨z.toNat,hs⟩),rfl,rfl,Int.toNat_of_nonneg hz⟩
  have card : Fintype.card V = n := by
    simp only [V,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact Nat.add_sub_of_le hsize
  refine ⟨V,inferInstance,arc k w h r y,h,card,arc_layer _ _ _ _ _,?_⟩
  intro H D budget sol
  have gl := arc_lower k w h r y hh full D H sol
  have hsmall : H.card*10 ≤ (w*w)*(w*w) := by
    have := side_large p
    unfold w
    omega
  have hLD : L ≤ 2*D := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*w*w*(w*w) by positivity)
    change 2*w*w*(w*w)*L ≤ 2*w*w*(w*w)*D + H.card*(5*L) at gl
    linarith only [gl,Nat.mul_le_mul_right L hsmall,Nat.zero_le (H.card*L)]
  change n ≤ 64*w^3*D
  unfold B at hhi
  linarith only [hhi,Nat.mul_le_mul_right (w^3) hLD]
end BH
#print axioms BH.shortcut_lower

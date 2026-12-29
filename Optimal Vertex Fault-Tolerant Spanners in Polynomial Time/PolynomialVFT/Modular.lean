import PolynomialVFT.ShortIntervals

namespace PolynomialVFT.Range52
/-- Quotient, remainder, product, sum and final reduction, all on naturals. -/
def linear (q a x : ℕ) : ℕ × ℕ := ((x/q*a+x%q)%q,5)

noncomputable section
open Finset Separate
attribute [local instance] Classical.propDecidable
variable {q n D : ℕ} [NeZero q]

def shifts (a : ZMod q) (x : Fin n) := (x.val/q) • a + (x.val : ZMod q)

theorem realized_shift (a : ZMod q) (x : Fin n) :
    linear q a.val x.val = ((shifts a x).val,5) := by
  simp [linear,shifts,nsmul_eq_mul,ZMod.val_add,ZMod.val_mul,ZMod.val_natCast,
    Nat.mod_mul_mod,Nat.mod_add_mod]

theorem kernel_size (t : ℕ) :
    count (fun a : ZMod q => t • a = 0) = q.gcd t := by
  have hh := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod q) t
  rw [Nat.card_eq_fintype_card (α := ZMod q),ZMod.card] at hh
  let K := (nsmulAddMonoidHom t : ZMod q →+ ZMod q).ker
  have he : (fun a : ZMod q => t • a = 0) = (fun a => a ∈ K) := rfl
  rw [he,count_def,← Fintype.card_subtype]
  exact (Nat.card_eq_fintype_card (α := K)).symm.trans hh

theorem shifted (t : ℕ) (z : ZMod q) :
    count (fun a : ZMod q => t • a = z) ≤ q.gcd t := by
  by_cases he : ∃ b : ZMod q, t • b = z
  · obtain ⟨b,hb⟩ := he
    rw [← kernel_size,count_def,count_def]
    apply card_le_card_of_injOn (fun a => a-b)
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,by rw [smul_sub,hb,(mem_filter.mp ha).2,sub_self]⟩
    · exact fun _ _ _ _ hh => sub_left_inj.mp hh
  · push Not at he
    simp only [count,he,filter_false,card_empty,Nat.zero_le]

theorem ordered (x y : Fin n) (hxy : x ≠ y) (hle : y.val/q ≤ x.val/q)
    (hg : ∀ t, 0 < t → t*q < n → q.gcd t ≤ D) :
    count (fun a : ZMod q => shifts a x = shifts a y) ≤ D := by
  by_cases he : x.val/q = y.val/q
  · have hh (a : ZMod q) : shifts a x ≠ shifts a y := by
      intro h
      simp only [shifts,he] at h
      have hv := congrArg ZMod.val (add_left_cancel h)
      simp only [ZMod.val_natCast] at hv
      apply hxy
      apply Fin.ext
      rw [← Nat.div_add_mod x.val q,he,hv,Nat.div_add_mod]
    simp [count,hh]
  let t := x.val/q-y.val/q
  have ht : t*q < n := (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans_lt
    ((Nat.div_mul_le_self _ _).trans_lt x.isLt)
  apply le_trans _ ((shifted t ((y.val : ZMod q)-(x.val : ZMod q))).trans (hg _ (by unfold t;omega) ht))
  apply count_mono
  intro a ha
  have hv : x.val/q = t + y.val/q := (Nat.sub_add_cancel hle).symm
  rw [shifts,shifts,hv,add_smul] at ha
  rw [eq_sub_iff_add_eq]
  exact add_right_cancel (b := (y.val/q) • a) (by convert ha using 1 <;> abel)

/-- The exact obstruction for the two-digit residue construction. -/
theorem criterion (n D : ℕ) :
    (∀ x y : Fin n, x ≠ y → count (fun a : ZMod q => shifts a x = shifts a y) ≤ D) ↔
      ∀ t, 0 < t → t*q < n → q.gcd t ≤ D := by
  constructor
  · intro hh t ht hn
    have hp := NeZero.pos q
    have h := hh ⟨t*q,hn⟩ ⟨0,by omega⟩ (by
      intro he
      have hv : t*q = 0 := congrArg Fin.val he
      exact (Nat.mul_pos ht hp).ne' hv)
    simpa [shifts,Nat.mul_div_cancel _ hp,kernel_size,-nsmul_eq_mul] using h
  · intro hg x y he
    rcases le_total (y.val/q) (x.val/q) with hl|hl
    · exact ordered x y he hl hg
    · rw [count_congr (fun a => eq_comm)]
      exact ordered y x he.symm hl hg

theorem modular (hn : q < n) (hg : ∀ t, 0 < t → t*q < n → q.gcd t ≤ D) :
    Function.Injective (shifts (q := q) (n := n)) ∧
    (∀ x y : Fin n, x ≠ y → count (fun a : ZMod q => shifts a x = shifts a y) ≤ D) ∧
    (∀ a y : ZMod q, count (fun x : Fin n => shifts a x = y) ≤ (n-1)/q+1) ∧
    (∀ a : ZMod q, ∀ x : Fin n, linear q a.val x.val = ((shifts a x).val,5)) := by
  refine ⟨?_,(criterion n D).mpr hg,?_,realized_shift⟩
  · intro a b he
    simpa [shifts,Nat.div_self (NeZero.pos q)] using congrFun he ⟨q,hn⟩
  · intro a y
    rw [count_def,← Fintype.card_fin ((n-1)/q+1),← card_univ]
    apply card_le_card_of_injOn (fun x : Fin n => (⟨x.val/q,
      Nat.lt_succ_of_le (Nat.div_le_div_right (by have := x.isLt;omega))⟩ : Fin ((n-1)/q+1)))
    · exact fun _ _ => mem_univ _
    intro x hx z hz he
    have hh : x.val/q = z.val/q := congrArg Fin.val he
    have ht := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
    simp only [shifts,hh] at ht
    have hv := congrArg ZMod.val (add_left_cancel ht)
    simp only [ZMod.val_natCast] at hv
    apply Fin.ext
    rw [← Nat.div_add_mod x.val q,hh,hv,Nat.div_add_mod]

theorem short (hn : q < n) (hu : n ≤ 3*q) (hq : 1 < q) :
    ∀ x y : Fin n, x ≠ y → count (fun a : ZMod q => shifts a x = shifts a y) ≤ Nat.clog q n := by
  apply (criterion _ _).mpr
  intro t ht h
  have hl : t < 3 := Nat.lt_of_mul_lt_mul_right (h.trans_le hu)
  have hd : 1 < Nat.clog q n := (Nat.lt_clog_iff_pow_lt hq).mpr (by simpa using hn)
  exact (Nat.gcd_le_right q ht).trans (by omega)

theorem six :
    Nat.clog 6 19 = 2 ∧
    count (fun a : ZMod 6 => shifts a (⟨18,by decide⟩ : Fin 19) =
      shifts a (⟨0,by decide⟩ : Fin 19)) = 3 := by
  refine ⟨by decide,?_⟩
  change count (fun a : ZMod 6 => (3:ℕ) • a + (↑(18:ℕ) : ZMod 6) =
    (0:ℕ) • a + ↑(0:ℕ)) = 3
  rw [count_congr (Q := fun a : ZMod 6 => (3:ℕ) • a = 0) (fun a => by
    rw [show (↑(18:ℕ) : ZMod 6) = 0 by decide];simp),kernel_size]
  decide
end
end PolynomialVFT.Range52

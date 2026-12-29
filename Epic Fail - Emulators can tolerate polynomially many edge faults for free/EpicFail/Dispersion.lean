import EpicFail.Meet
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
namespace EpicFail.Three

/-- Cauchy–Schwarz for a finite family, with diagonal included. -/
theorem collision {A X : Type*} [DecidableEq X] [Fintype X] (S : Finset A)
    (P : A → Finset X) :
    (∑ e ∈ S, (P e).card)^2 ≤ Fintype.card X *
      ∑ e ∈ S, ∑ g ∈ S, (P e ∩ P g).card := by
  let I := fun e x => if x ∈ P e then (1 : ℕ) else 0
  have sumI (e : A) : ∑ x, I e x = (P e).card := by
    simp [I]
  have sumII (e g : A) : ∑ x, I e x * I g x = (P e ∩ P g).card := by
    have eq : ∀ x, I e x * I g x = if x ∈ P e ∩ P g then 1 else 0 := by
      intro x; simp [I]; split_ifs <;> simp_all
    simp_rw [eq]
    simp only [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
    (fun _ => (1 : ℕ)) (fun x => ∑ e ∈ S, I e x)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at h
  rw [Finset.sum_comm] at h
  simp_rw [sumI] at h
  refine h.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => sumII e g

variable {V : Type*} [DecidableEq V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {m : ℕ}

omit [DecidableEq V] in
theorem endpoints (e : Sym2 V) : ∃ p : V × V, s(p.1,p.2) = e := by
  induction e using Sym2.inductionOn with
  | _ u v => exact ⟨(u,v),rfl⟩

def ends (e : Sym2 V) : V × V := (endpoints e).choose

omit [DecidableEq V] in
theorem spec (e : Sym2 V) : s((ends e).1,(ends e).2) = e := (endpoints e).choose_spec

variable [Fintype V]

open Classical in
def paths (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) (e : Sym2 V) :=
  (Finset.univ : Finset (V × V)).filter
    fun p => ThreePath H r B p.1 p.2 (ends e).1 (ends e).2

@[simp] theorem mem_paths {e : Sym2 V} {p : V × V} : p ∈ paths H r B e ↔
    ThreePath H r B p.1 p.2 (ends e).1 (ends e).2 := by simp [paths]

theorem overlap (h : Clean H r B m) {e g : Sym2 V} (hr : r g < r e) :
    (paths H r B e ∩ paths H r B g).card ≤
      if g ∈ row B e then (m+1)^2 else 0 := by
  let P := paths H r B
  by_cases hn : (P e ∩ P g).Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hp
    have h' : r s((ends g).1,(ends g).2) < r s((ends e).1,(ends e).2) := by
      rw [spec,spec]; exact hr
    obtain ⟨n1,n2,_,_,hrw⟩ := meet h (mem_paths.mp ha) (mem_paths.mp hb) h'
    rw [spec,spec] at hrw
    rw [ite_eq_left hrw]
    have sub : P e ∩ P g ⊆
        common H (ends e).1 (ends g).1 ×ˢ common H (ends e).2 (ends g).2 := by
      intro q hq
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hq
      have p1 := mem_paths.mp h1
      have p2 := mem_paths.mp h2
      exact Finset.mem_product.mpr ⟨mem_common.mpr ⟨p1.fst,p2.fst⟩,mem_common.mpr ⟨p1.snd,p2.snd⟩⟩
    refine (Finset.card_le_card sub).trans ?_
    rw [Finset.card_product,sq]
    exact Nat.mul_le_mul (common_bound h n1) (common_bound h n2)
  · rw [show paths H r B e ∩ paths H r B g = ∅ from Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

def total (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) :=
  ∑ e ∈ H, (paths H r B e).card

/-- Lemma 4.5 and the collision estimate of Lemma 4.7 for the selected paths. -/
theorem dispersion (h : Clean H r B m) :
    (total H r B)^2 ≤ (Fintype.card V)^2 *
      (total H r B + H.card * m * (m+1)^2 + H.card * m * (m+1)^2) := by
  let P := paths H r B
  let U := fun e g => if g ∈ row B e then (m+1)^2 else 0
  have ub : ∑ e ∈ H, ∑ g ∈ H, U e g ≤ H.card * m * (m+1)^2 := by
    rw [mul_assoc]
    refine (H.sum_le_card_nsmul (fun e => ∑ g ∈ H, U e g) (m * (m+1)^2) ?_).trans
      (by simp [smul_eq_mul])
    intro e he
    unfold U
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_card
      (show H.filter (fun g => g ∈ row B e) ⊆ row B e from
        fun _ hg => (Finset.mem_filter.mp hg).2)).trans (h.sparse _ he))
  have hc := collision H P
  rw [Fintype.card_prod, ← sq] at hc
  refine hc.trans (Nat.mul_le_mul_left _ ?_)
  calc
    _ ≤ ∑ e ∈ H, ∑ g ∈ H, ((if g = e then (P e).card else 0) + U e g + U g e) := by
      refine Finset.sum_le_sum fun e he => Finset.sum_le_sum fun g hg => ?_
      rcases lt_trichotomy (r g) (r e) with hl|eq|hl
      · exact (overlap h hl).trans (by unfold U; omega)
      · obtain rfl := h.inj hg he eq
        simp; omega
      · rw [Finset.inter_comm]
        exact (overlap h hl).trans (by unfold U; omega)
    _ ≤ _ := by
      simp_rw [Finset.sum_add_distrib]
      refine Nat.add_le_add (Nat.add_le_add ?_ ub) ?_
      · apply Finset.sum_le_sum
        intro e he
        simp [he,P]
      · rw [Finset.sum_comm]; exact ub

end EpicFail.Three

import Hierarchy.Reserve
set_option autoImplicit false
namespace Hierarchy.High
open scoped Classical
open Fintype Finset Upper
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {γ t : ℕ}

abbrev Paint (V : Type) (γ : ℕ) := V → Fin (γ+1)
def paint (p : Row V γ) (c : Paint V γ) (x : V) :=
  if h : ∃ i, p i = x then h.choose else c x

omit [Fintype V] in
theorem painted {p : Row V γ} (hp : Function.Injective p) (c : Paint V γ) (i : Fin (γ+1)) :
    paint p c (p i) = i := by
  have h : ∃ j, p j = p i := ⟨_,rfl⟩
  rw [paint,dite_eq_left h]
  exact hp h.choose_spec

theorem choose_color (A : Finset (Row V γ)) (good : ∀ p ∈ A, Good G p) :
    ∃ (c : Paint V γ) (B : Finset (Row V γ)), B ⊆ A ∧ A.card ≤ B.card*(γ+1)^(γ+1) ∧
      ∀ p ∈ B, ∀ i, c (p i) = i := by
  let B (c : Paint V γ) := A.filter fun p => ∀ i, c (p i) = i
  let target := Σ c : Paint V γ, B c × (Fin (γ+1) → Fin (γ+1))
  let code : A × Paint V γ → target := fun ⟨p,c⟩ =>
    ⟨paint p.val c,⟨p.val,mem_filter.mpr ⟨p.property,painted (good _ p.property).1 c⟩⟩,c ∘ p.val⟩
  have inj : Function.Injective code := by
    rintro ⟨⟨p,hp⟩,c⟩ ⟨⟨q,hq⟩,d⟩ e
    have ep : p = q := congrArg (fun r : target => r.2.1.val) e
    subst q
    have ec : paint p c = paint p d := congrArg Sigma.fst e
    have ei : c ∘ p = d ∘ p := congrArg (fun r : target => r.2.2) e
    have eq : c = d := by
      funext x
      by_cases h : ∃ i, p i = x
      · obtain ⟨i,rfl⟩ := h;exact congrFun ei i
      simpa [paint,h] using congrFun ec x
    subst d;rfl
  have cp := Fintype.card_le_of_injective code inj
  simp only [target,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_fun] at cp
  have ok : ∃ c, A.card ≤ (B c).card*(γ+1)^(γ+1) := by
    by_contra! h
    have lt := sum_lt_sum_of_nonempty (univ_nonempty (α := Paint V γ)) (fun i _ => h i)
    exact cp.not_gt (by simpa [Paint,mul_comm] using lt)
  obtain ⟨c,hc⟩ := ok
  exact ⟨c,B c,filter_subset _ _,hc,fun _ m => (mem_filter.mp m).2⟩

theorem colored (h : Girth G γ) (hg : 0 < γ) (hn : 0 < Fintype.card V)
    (deg : ∀ x, 4*t+2*γ+1 ≤ (nbr G univ x).card) :
    ∃ (c : Paint V γ) (B : Finset (Row V γ)), t^(γ+1) ≤ B.card*(γ+1)^(γ+1) ∧
      (B.image lastV).card ≤ t ∧ Set.InjOn (firstEdge (V := V) (γ := γ)) ↑B ∧
      ∀ p ∈ B, Good G p ∧ ∀ i, c (p i) = i := by
  obtain ⟨A,la,_,ca,ia,ga⟩ := reserve h hg hn deg t le_rfl
  obtain ⟨c,B,sub,b,g⟩ := choose_color A ga
  rw [pow_succ']
  exact ⟨c,B,la.trans b,(card_le_card (image_mono _ sub)).trans ca,
    fun _ a _ z => ia (sub a) (sub z),fun p m => ⟨ga p (sub m),g p m⟩⟩
end
end Hierarchy.High

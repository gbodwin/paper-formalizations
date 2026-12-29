import Directed.StepIntegral
noncomputable section
namespace Directed.Fair
open Finset
theorem cells (S : Finset ℝ) (a b : ℝ) (hab : a ≤ b)
    (hs : ∀ x ∈ S, a ≤ x ∧ x ≤ b)
    (haq : RatVal a) (hbq : RatVal b) (hsq : ∀ x ∈ S, RatVal x) :
    ∃ (T : Finset ℝ) (μ : ℝ → ℝ), (∀ t ∈ T, a ≤ t ∧ t < b ∧ 0 < μ t) ∧
      ∑ t ∈ T, μ t = b-a ∧ (∀ x ∈ S, ∑ t ∈ T, (if t < x then μ t else 0) = x-a) ∧
      T.card ≤ S.card+1 ∧ (∀ t ∈ T, RatVal (μ t)) ∧
      ∀ f g : ℝ → ℝ, (∀ t u, a ≤ t → t < u → u < b →
        (∀ x ∈ S, x ≤ t ∨ u < x) → f t = g u) → Integral g a b (∑ t ∈ T, μ t*f t) := by
  induction S using induction_on_min generalizing a with
  | empty =>
    rcases hab.eq_or_lt with rfl | h
    · exact ⟨∅,fun _ => 0,by simp [Integral.empty]⟩
    · refine ⟨{a},fun _ => b-a,by simp [h,sub_pos.mpr h],by simp,by simp,by simp,
        fun _ _ => hbq.sub haq,?_⟩
      intro f g e
      rw [sum_singleton]
      exact Integral.flat _ hab (fun t ht ht' => (e a t le_rfl ht ht' (by simp)).symm)
  | insert x S hx ih =>
    obtain ⟨ha,hb⟩ := hs x (mem_insert_self _ _)
    have hs' := fun y hy => hs y (mem_insert_of_mem hy)
    have xq := hsq x (mem_insert_self ..)
    have xc : (insert x S).card = S.card+1 :=
      card_insert_of_notMem (fun he => (hx x he).false)
    obtain ⟨T,μ,ht,hm,hp,hc,hq,hg⟩ := ih x hb (fun y hy => ⟨(hx y hy).le,(hs' y hy).2⟩)
      xq (fun y hy => hsq _ (mem_insert_of_mem hy))
    have sub (f g : ℝ → ℝ) (e : ∀ t u, a ≤ t → t < u → u < b →
        (∀ y ∈ insert x S, y ≤ t ∨ u < y) → f t = g u) :
        Integral g x b (∑ t ∈ T, μ t*f t) := by
      apply hg
      intro t u h1 h2 h3 h4
      apply e t u (ha.trans h1) h2 h3
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact Or.inl h1
      · exact h4 _ hy
    have hl : ∀ y ∈ insert x S, ∑ t ∈ T, (if t < y then μ t else 0) = y-x := by
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · rw [sub_self]
        exact sum_eq_zero fun t ht' => ite_eq_right (not_lt.mpr (ht t ht').1)
      · exact hp y h
    rcases ha.eq_or_lt with rfl | h
    · exact ⟨T,μ,ht,hm,hl,by omega,hq,sub⟩
    let ν t := if t = a then x-a else μ t
    have hn : a ∉ T := fun he => h.not_ge (ht _ he).1
    have he : ∀ t ∈ T, ν t = μ t := by
      intro t ht'
      exact ite_eq_right (show t ≠ a from fun e => hn (e ▸ ht'))
    refine ⟨insert a T,ν,?_,?_,?_,by rw [card_insert_of_notMem hn]; omega,?_,?_⟩
    · intro t ht'
      rcases mem_insert.mp ht' with rfl | e
      · exact ⟨le_rfl,h.trans_le hb,by simp [ν,sub_pos.mpr h]⟩
      · rw [he t e]
        exact ⟨ha.trans (ht t e).1,(ht t e).2⟩
    · rw [sum_insert hn,sum_congr rfl he,hm]
      simp [ν]
    · intro y hy
      have hy' : a < y := h.trans_le (by
        rcases mem_insert.mp hy with rfl | e
        · exact le_rfl
        · exact (hx _ e).le)
      have eq : ∑ t ∈ T, (if t < y then ν t else 0) = y-x :=
        (sum_congr rfl (fun t ht' => by rw [he _ ht'])).trans (hl y hy)
      rw [sum_insert hn,eq,ite_eq_left hy']
      simp [ν]

    · intro t ht'
      rcases mem_insert.mp ht' with rfl | ht'
      · simpa [ν] using xq.sub haq
      rw [he _ ht']
      exact hq t ht'
    · intro f g e
      have hl' : Integral g a x ((x-a)*f a) := by
        apply Integral.flat _ ha
        intro u hu hu'
        symm
        apply e a u le_rfl hu (hu'.trans_le hb)
        intro y hy
        apply Or.inr
        rcases mem_insert.mp hy with rfl | hy
        · exact hu'
        · exact hu'.trans (hx y hy)
      rw [sum_insert hn,sum_congr (s₁:=T) (s₂:=T) rfl
        (show ∀ t ∈ T, ν t * f t = μ t * f t from fun t h' => by rw [he t h'])]
      have v : ν a = x-a := ite_eq_left rfl
      rw [v]
      exact Integral.glue hl' (sub f g e)
end Directed.Fair

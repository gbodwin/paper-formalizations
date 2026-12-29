import Directed.Renew
namespace Directed.Witness
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A finite distribution representing a continuous level draw exactly on
the finitely many relevant half-open intervals. -/
private theorem partition (S : Finset K) (a b : K) (hab : a ≤ b)
    (hs : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    ∃ (T : Finset K) (μ : K → K), (∀ t ∈ T, a ≤ t ∧ t < b ∧ 0 < μ t) ∧
      ∑ t ∈ T, μ t = b-a ∧ ∀ x ∈ S, ∑ t ∈ T, (if t < x then μ t else 0) = x-a := by
  induction S using induction_on_min generalizing a with
  | empty =>
    rcases hab.eq_or_lt with rfl | h
    · exact ⟨∅,fun _ => 0,by simp⟩
    · exact ⟨{a},fun _ => b-a,by simp [h,sub_pos.mpr h]⟩
  | insert x S hx ih =>
    obtain ⟨ha,hb⟩ := hs x (mem_insert_self _ _)
    have hs' := fun y hy => hs y (mem_insert_of_mem hy)
    obtain ⟨T,μ,ht,hm,hp⟩ := ih x hb (fun y hy => ⟨(hx y hy).le,(hs' y hy).2⟩)
    have hl : ∀ y ∈ insert x S, ∑ t ∈ T, (if t < y then μ t else 0) = y-x := by
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · rw [sub_self]
        exact sum_eq_zero fun t ht' => ite_eq_right (not_lt.mpr (ht t ht').1)
      · exact hp y h
    rcases ha.eq_or_lt with rfl | h
    · exact ⟨T,μ,ht,hm,hl⟩
    let ν t := if t = a then x-a else μ t
    have hn : a ∉ T := fun he => h.not_ge (ht _ he).1
    have he : ∀ t ∈ T, ν t = μ t := by
      intro t ht'
      exact ite_eq_right (show t ≠ a from fun e => hn (e ▸ ht'))
    refine ⟨insert a T,ν,?_,?_,?_⟩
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

theorem sample (S : Finset K) (hs : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1) :
    ∃ (T : Finset K) (μ : K → K), (∀ t ∈ T, 0 ≤ t ∧ t < 1 ∧ 0 < μ t) ∧
      ∑ t ∈ T, μ t = 1 ∧ ∀ x ∈ S, ∀ y ∈ S,
      ∑ t ∈ T, (if x ≤ t ∧ t < y then μ t else 0) = max 0 (y-x) := by
  obtain ⟨T,μ,ht,hm,hp⟩ := partition S 0 1 zero_le_one hs
  refine ⟨T,μ,ht,by simpa using hm,?_⟩
  intro x hx y hy
  rcases le_total x y with he | he
  · rw [max_eq_right (sub_nonneg.mpr he)]
    have eq := congrArg₂ (· - ·) (hp y hy) (hp x hx)
    rw [← sum_sub_distrib,sub_zero,sub_zero] at eq
    refine (sum_congr rfl ?_).trans eq
    intro t _
    split_ifs <;> simp
    all_goals grind
  · rw [max_eq_left (sub_nonpos.mpr he)]
    exact sum_eq_zero fun _ _ => ite_eq_right fun h => (h.2.trans_le he).not_ge h.1
end Directed.Witness

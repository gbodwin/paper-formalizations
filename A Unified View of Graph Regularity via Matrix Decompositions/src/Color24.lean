import Source23
noncomputable section
open scoped Classical
open Finset
namespace Wrap
variable {I : Type} {k : ℕ}

def Cross (S T : Finset I) :=
  (∃ i ∈ S, i ∈ T) ∧ ¬ S ⊆ T ∧ ¬ T ⊆ S

theorem reverse_cross {S T : Finset I} (h : Cross S T) : Cross T S := by
  obtain ⟨⟨i,hi,hj⟩,a,b⟩ := h
  exact ⟨⟨i,hj,hi⟩,b,a⟩

def adj (F : Finset (Finset I)) (S : Finset I) := F.filter (Cross S)
def edges (F : Finset (Finset I)) := ∑ S ∈ F, (adj F S).card
def Proper (F : Finset (Finset I)) (c : Finset I → Fin k) :=
  ∀ S ∈ F, ∀ T ∈ F, Cross S T → c S ≠ c T

theorem mono_edges {F G : Finset (Finset I)} (h : F ⊆ G) : edges F ≤ edges G := by
  unfold edges
  calc
    _ ≤ ∑ S ∈ F, (adj G S).card := sum_le_sum fun S _ =>
      card_le_card (filter_subset_filter _ h)
    _ ≤ _ := sum_le_sum_of_subset h

theorem colorable (F : Finset (Finset I)) (hk : 0 < k)
    (he : edges F < k*(k+1)) : ∃ c : Finset I → Fin k, Proper F c := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h|h
    · exact ⟨fun _ => ⟨0,hk⟩,by simp [Proper,h]⟩
    have low : ∃ S ∈ F, (adj F S).card < k := by
      by_contra! hs
      obtain ⟨S,hS⟩ := h
      have sub : adj F S ⊂ F := by
        refine ⟨filter_subset _ _,fun hh => ?_⟩
        exact (mem_filter.mp (hh hS)).2.2.1 Subset.rfl
      have hh : k+1 ≤ F.card := (hs S hS).trans_lt (card_lt_card sub)
      have hh' := sum_le_sum (s := F) (f := fun _ => k) (g := fun T => (adj F T).card) hs
      rw [sum_const,smul_eq_mul,Nat.mul_comm] at hh'
      exact he.not_ge ((Nat.mul_le_mul_left k hh).trans hh')
    obtain ⟨S,hS,hl⟩ := low
    obtain ⟨c,hc⟩ := ih _ (erase_ssubset hS)
      ((mono_edges (erase_subset _ _)).trans_lt he)
    have free : ∃ j : Fin k, j ∉ (adj F S).image c := by
      by_contra! hn
      have sub : univ ⊆ (adj F S).image c := fun j _ => hn j
      have hh := (card_le_card sub).trans card_image_le
      rw [card_univ,Fintype.card_fin] at hh
      exact hl.not_ge hh
    obtain ⟨j,hj⟩ := free
    refine ⟨fun T => if T=S then j else c T,?_⟩
    intro P hP Q hQ hPQ
    by_cases ep : P=S
    · subst P
      have hn : Q ≠ S := fun e => hPQ.2.1 e.ge
      simp only [ite_true,hn,ite_false]
      exact fun eq => hj (mem_image.mpr ⟨Q,mem_filter.mpr ⟨hQ,hPQ⟩,eq.symm⟩)
    by_cases eq : Q=S
    · subst Q
      simp only [ite_true,ep,ite_false]
      exact fun e => hj (mem_image.mpr ⟨P,mem_filter.mpr ⟨hP,reverse_cross hPQ⟩,e⟩)
    simp only [ep,eq,ite_false]
    exact hc P (mem_erase.mpr ⟨ep,hP⟩) Q (mem_erase.mpr ⟨eq,hQ⟩) hPQ

theorem color_laminar {F : Finset (Finset I)} {c : Finset I → Fin k} (h : Proper F c)
    (j : Fin k) : Laminar (F.filter (fun S => c S = j)) := by
  intro S hs T ht i hi hi'
  obtain ⟨hS,h1⟩ := mem_filter.mp hs
  obtain ⟨hT,h2⟩ := mem_filter.mp ht
  by_contra! hn
  exact h S hS T hT ⟨⟨i,hi,hi'⟩,hn⟩ (h1.trans h2.symm)

variable [Fintype I]
theorem color_size {F : Finset (Finset I)} {c : Finset I → Fin k} (h : Proper F c)
    (hn : ∀ S ∈ F, 0 < S.card) : F.card ≤ 2*k*Fintype.card I := by
  have one (j : Fin k) : (F.filter (fun S => c S = j)).card ≤ 2*Fintype.card I := by
    let G := F.filter (fun S => c S = j)
    let H := G.filter (fun S => 1 < S.card)
    let T := univ.image (fun i : I => ({i} : Finset I))
    have hl : Laminar H := fun S hs P hp =>
      color_laminar h j S (mem_filter.mp hs).1 P (mem_filter.mp hp).1
    have hh : H.card ≤ Fintype.card I := by
      rw [← card_univ]
      exact Laminar.count univ _ hl fun S hs => ⟨(mem_filter.mp hs).2,subset_univ _⟩
    have ht : T.card ≤ Fintype.card I := card_image_le
    have sub : G ⊆ H ∪ T := by
      intro S hs
      by_cases e : 1 < S.card
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hs,e⟩))
      have := hn S (mem_filter.mp hs).1
      obtain ⟨i,hS⟩ := card_eq_one.mp (show S.card = 1 by omega)
      exact mem_union.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,hS.symm⟩))
    have := (card_le_card sub).trans (card_union_le H T)
    change G.card ≤ _
    omega
  have hh := sum_le_sum (s := univ) (fun j _ => one j)
  simp_rw [card_filter] at hh
  rw [sum_comm] at hh
  simpa [mul_assoc,mul_left_comm,mul_comm] using hh
end Wrap

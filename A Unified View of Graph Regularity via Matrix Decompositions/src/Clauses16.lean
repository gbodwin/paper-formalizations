import GraphRegularity.Clique
open Finset
namespace GraphRegularity.ClauseReduction
open Clique

abbrev Occ (m : ℕ) := Fin m × Fin 3
abbrev Formula (m n : ℕ) := Occ m → Fin n × Bool
variable {m n : ℕ} (F : Formula m n)

def Sat : Prop := ∃ a : Fin n → Bool, ∀ j : Fin m, ∃ r : Fin 3, a (F (j,r)).1 = (F (j,r)).2

def compatible (p q : Occ m) := decide (p.1 ≠ q.1 ∧
    ((F p).1 = (F q).1 → (F p).2 = (F q).2))

theorem symm (p q : Occ m) : compatible F p q = compatible F q p := by
  simp only [compatible,decide_eq_decide]
  constructor <;> intro h <;> exact ⟨Ne.symm h.1,fun e => (h.2 e.symm).symm⟩

theorem sat_to_set (h : Sat F) : ∃ S, complete (compatible F) S ∧ S.card = m := by
  obtain ⟨a,ha⟩ := h
  choose r hr using ha
  let f := fun j : Fin m => (j,r j)
  have hin : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  refine ⟨univ.image f,?_,by rw [card_image_of_injective _ hin,card_univ,Fintype.card_fin]⟩
  intro p hp q hq hne
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  obtain ⟨k,_,rfl⟩ := mem_image.mp hq
  apply decide_eq_true
  refine ⟨fun hj => hne (congrArg f hj),fun e => ?_⟩
  exact (hr j).symm.trans ((congrArg a e).trans (hr k))

def decode (S : Finset (Occ m)) (i : Fin n) : Bool :=
  decide (∃ p ∈ S, (F p).1 = i ∧ (F p).2 = true)

theorem set_to_sat (S : Finset (Occ m)) (hs : complete (compatible F) S) (hc : m ≤ S.card) :
    ∀ j : Fin m, ∃ r : Fin 3, decode F S (F (j,r)).1 = (F (j,r)).2 := by
  have inj : Set.InjOn Prod.fst (S : Set (Occ m)) := by
    intro p hp q hq he
    by_contra h
    exact (of_decide_eq_true (hs p hp q hq h)).1 he
  have all : S.image Prod.fst = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simpa [card_image_of_injOn inj] using hc
  intro j
  obtain ⟨⟨k,r⟩,hp,hk⟩ := mem_image.mp (show j ∈ S.image Prod.fst by rw [all]; simp)
  change k = j at hk
  subst k
  refine ⟨r,Bool.eq_iff_iff.mpr ?_⟩
  rw [decode,decide_eq_true_eq]
  refine ⟨?_,fun e => ⟨(j,r),hp,rfl,e⟩⟩
  rintro ⟨p,hp',e,he⟩
  by_cases h : p = (j,r)
  · exact h ▸ he
  exact ((of_decide_eq_true (hs p hp' _ hp h)).2 e).symm.trans he

-- Explicit signed integer matrix, independent of any truth assignment.
def P (m : ℕ) : ℕ := (m*3)^2 + 1
def D (m : ℕ) : ℕ := 4 * P m ^ 2
def data (p : Occ m × Occ m) : ℤ :=
  if p.1 = p.2 then D m else if compatible F p.1 p.2 then 1 else -(P m : ℤ)

theorem data_eq (p : Occ m × Occ m) : (data F p : ℝ) = hard (compatible F) p := by
  by_cases he : p.1 = p.2
  · simp [data,he,hard,off,boost,cost,penalty,D,P,Occ,Fintype.card_prod]
  simp [data,he,hard,off,penalty,P,Occ,Fintype.card_prod]

theorem data_bound (p : Occ m × Occ m) : |data F p| ≤ (D m : ℤ) := by
  have hp : (1:ℤ) ≤ P m := by unfold P; omega
  have hd : (P m : ℤ) ≤ D m := by unfold D; push_cast; nlinarith
  rw [abs_le]
  unfold data
  split_ifs <;> omega

end GraphRegularity.ClauseReduction

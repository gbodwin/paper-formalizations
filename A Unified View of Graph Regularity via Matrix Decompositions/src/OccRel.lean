import OccIndex
namespace GraphRegularity.Occ
open GraphRegularity.Uniform
variable {V : Type} {P R : State V}
def Same (P R : State V) := ∀ i j, P.f i = P.f j ↔ R.f i = R.f j

theorem rename (hp : Function.Surjective P.f) (hr : Function.Surjective R.f)
    (h : Same P R) : ∃ u : P.J ≃ R.J, ∀ i, u (P.f i) = R.f i := by
  let v := fun a => R.f (Function.surjInv hp a)
  have eq (i : V) : v (P.f i) = R.f i := (h _ _).mp (Function.surjInv_eq hp _)
  have inj : Function.Injective v := by
    intro a b he
    have t := (h _ _).mpr he
    rwa [Function.surjInv_eq hp a,Function.surjInv_eq hp b] at t
  have sur : Function.Surjective v := by
    intro b
    obtain ⟨i,rfl⟩ := hr b
    exact ⟨P.f i,eq i⟩
  exact ⟨Equiv.ofBijective v ⟨inj,sur⟩,eq⟩

variable [Fintype V] (G : Graph V) (α : ℝ) (Q : Mat V → Cut V)

theorem err_eq (h : Same P R) : err G α P = err G α R := by
  classical
  have cellEq (p : V × V) : cell P.f (block P.f p) = cell R.f (block R.f p) := by
    apply Finset.ext
    intro b
    unfold cell
    rw [Finset.mem_filter,Finset.mem_filter]
    simp only [block,Prod.mk.injEq,h _ _]
  funext p
  simp only [err,Pi.sub_apply,coarse,full,averaged,density,weight,cellEq]


theorem ask_eq (h : Same P R) (u : P.J ≃ R.J) (hu : ∀ i, u (P.f i) = R.f i)
    (b : P.J × P.J) : ask G α Q P b = ask G α Q R ((Equiv.prodCongr u u) b) := by
  unfold ask findAll
  rw [err_eq G α h]
  apply congrArg Q
  funext p
  have e : block R.f p = (Equiv.prodCongr u u) (block P.f p) := by
    simp [block,hu]
  unfold localMat
  rw [e]
  split <;> split <;> first | rfl | exact False.elim (‹_ → False› ((Equiv.prodCongr u u).injective (by assumption))) | exact False.elim (‹_ → False› (congrArg (Equiv.prodCongr u u) (by assumption)))

theorem amount_eq (h : Same P R) (u : P.J ≃ R.J) (hu : ∀ i, u (P.f i) = R.f i) :
    amount G α Q P = amount G α Q R := by
  unfold amount tests
  apply Fintype.sum_equiv (Equiv.prodCongr u u)
  intro b
  unfold cells
  rw [← locality,← locality,ask_eq G α Q h u hu,err_eq G α h]
  have hl : localMat (err G α R) P.f b =
      localMat (err G α R) R.f (Equiv.prodCongr u u b) := by
    funext p
    have e : block R.f p = (Equiv.prodCongr u u) (block P.f p) := by simp [block,hu]
    unfold localMat
    rw [e]
    split <;> split <;> first | rfl | exact False.elim (‹_ → False› ((Equiv.prodCongr u u).injective (by assumption))) | exact False.elim (‹_ → False› (congrArg (Equiv.prodCongr u u) (by assumption)))
  rw [hl]

theorem single_eq (h : Same P R) : singleAmount G α Q P = singleAmount G α Q R := by
  unfold singleAmount singleAsk
  rw [err_eq G α h]

variable [Nonempty V]
theorem grow_eq (h : Same P R) : Same (Uniform.grow G α Q P) (Uniform.grow G α Q R) := by
  intro i j
  change Set.rangeFactorization (singleTag G α Q P) i = Set.rangeFactorization _ j ↔
    Set.rangeFactorization (singleTag G α Q R) i = Set.rangeFactorization _ j
  rw [Subtype.ext_iff,Subtype.ext_iff]
  change singleTag G α Q P i = singleTag G α Q P j ↔ singleTag G α Q R i = singleTag G α Q R j
  simp only [singleTag,Prod.mk.injEq,h i j,singleAsk,err_eq G α h]

theorem advance_eq (h : Same P R) (u : P.J ≃ R.J) (hu : ∀ i, u (P.f i) = R.f i) :
    Same (advance G α Q P) (advance G α Q R) := by
  intro i j
  change Set.rangeFactorization (tag G α Q P) i = Set.rangeFactorization _ j ↔
    Set.rangeFactorization (tag G α Q R) i = Set.rangeFactorization _ j
  rw [Subtype.ext_iff,Subtype.ext_iff]
  change tag G α Q P i = tag G α Q P j ↔ tag G α Q R i = tag G α Q R j
  simp only [tag,Prod.mk.injEq,h i j,funext_iff]
  apply and_congr_right
  intro _
  constructor
  · intro ht b
    obtain ⟨a,rfl⟩ := (Equiv.prodCongr u u).surjective b
    rw [← ask_eq G α Q h u hu]; exact ht a
  · intro ht b
    rw [ask_eq G α Q h u hu]; exact ht _
end GraphRegularity.Occ

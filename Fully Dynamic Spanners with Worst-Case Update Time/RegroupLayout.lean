import RegroupChain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace DynamicSpanners.Regroup
open Finset
variable {V : Type*} [LinearOrder V]

def filled (f : ℕ → V) (m : ℕ) := (range m).image f
def blockAt (K : ℕ) (f : ℕ → V) (m j : ℕ) :=
  ((range m).filter fun i => i/K = j).image f

def Exact (f : ℕ → V) (X : Finset V) :=
  (∀ i < X.card, f i ∈ X) ∧ (∀ v ∈ X, ∃ i < X.card, f i = v) ∧
    (∀ i < X.card, ∀ j < X.card, f i = f j → i = j)

theorem bounded {K : ℕ} (pos : 0 < K) (f : ℕ → V) (m j : ℕ) :
    (blockAt K f m j).card ≤ K := by
  have sub : (range m).filter (fun i => i/K=j) ⊆ (range K).image (fun x => x+j*K) := by
    intro i h
    have e := (mem_filter.mp h).2
    refine mem_image.mpr ⟨i%K,mem_range.mpr (Nat.mod_lt _ pos),?_⟩
    rw [←e,Nat.mul_comm]
    exact Nat.mod_add_div ..
  exact card_image_le.trans ((card_le_card sub).trans (card_image_le.trans (card_range _).le))

theorem push {f : ℕ → V} {X : Finset V} {x : V} (ok : Exact f X) (fresh : x ∉ X) :
    Exact (Function.update f X.card x) (insert x X) := by
  unfold Exact
  rw [card_insert_of_notMem fresh]
  have old (i : ℕ) (a : i < X.card) : Function.update f X.card x i = f i :=
    Function.update_of_ne a.ne ..
  refine ⟨?_,?_,?_⟩
  · intro i h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|z
    · simp
    · rw [old i z]; exact mem_insert_of_mem (ok.1 i z)
  · intro v h
    rcases mem_insert.mp h with rfl|m
    · exact ⟨X.card,by omega,by simp⟩
    · obtain ⟨i,a,e⟩ := ok.2.1 v m
      exact ⟨i,by omega,(old i a).trans e⟩
  · intro i a j b e
    by_cases h : i = X.card
    · subst i
      by_contra n
      have l : j < X.card := by omega
      rw [Function.update_self,old j l] at e
      exact fresh (e.symm ▸ ok.1 j l)
    by_cases l : j = X.card
    · subst j
      have z : i < X.card := by omega
      rw [Function.update_self,old i z] at e
      exact False.elim (fresh (e ▸ ok.1 i z))
    have hi : i < X.card := by omega
    have hj : j < X.card := by omega
    rw [old i hi,old j hj] at e
    exact ok.2.2 i hi j hj e

def pull (f : ℕ → V) (i m : ℕ) := Function.update f i (f (m-1))

theorem pop {f : ℕ → V} {X : Finset V} {i : ℕ} (ok : Exact f X) (lt : i < X.card) :
    Exact (pull f i X.card) (X.erase (f i)) := by
  unfold Exact
  rw [card_erase_of_mem (ok.1 i lt)]
  let atPos := fun j : ℕ => if j=i then X.card-1 else j
  have eq (j : ℕ) : pull f i X.card j = f (atPos j) := by
    by_cases h : j=i <;> simp [pull,atPos,h]
  have small (j : ℕ) (h : j < X.card-1) : atPos j < X.card ∧ atPos j ≠ i := by
    unfold atPos; split <;> omega
  refine ⟨?_,?_,?_⟩
  · intro j a
    rw [eq]
    exact mem_erase.mpr ⟨fun h => (small j a).2 (ok.2.2 _ (small j a).1 i lt h),
      ok.1 _ (small j a).1⟩
  · intro v h
    obtain ⟨ne,m⟩ := mem_erase.mp h
    obtain ⟨j,hj,e⟩ := ok.2.1 _ m
    have n : j ≠ i := fun h => ne (e.symm.trans (congrArg f h))
    by_cases z : j = X.card-1
    · exact ⟨i,by omega,by rw [eq]; simpa [atPos,←z] using e⟩
    exact ⟨j,by omega,by rw [eq]; simpa [atPos,n] using e⟩
  · intro j a k b h
    rw [eq,eq] at h
    have g := ok.2.2 _ (small j a).1 _ (small k b).1 h
    unfold atPos at g; split at g <;> split at g <;> omega

variable [Fintype V]
def pieces (K : ℕ) (G : Graph V) (f : V → ℕ → V) (u : V) : Book V :=
  let m := (nbr G u).card
  (range (m/K+1)).image fun j => (u,blockAt K (f u) m j)

def layout (K : ℕ) (G : Graph V) (f : V → ℕ → V) := univ.biUnion (pieces K G f)

theorem sum_deg (G : Graph V) : ∑ u, (nbr G u).card ≤ 2*G.card := by
  let k := fun u => addr u (nbr G u)
  have dis : (↑(univ : Finset V) : Set V).PairwiseDisjoint k := by
    intro u _ v _ n
    apply disjoint_left.mpr
    intro x a b
    obtain ⟨_,_,e⟩ := mem_image.mp a
    obtain ⟨_,_,g⟩ := mem_image.mp b
    exact n (Prod.mk.inj (e.trans g.symm)).1
  have eq (u : V) : (k u).card = (nbr G u).card :=
    card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  have sub : univ.biUnion k ⊆ G ∪ G.image Prod.swap := by
    intro x h
    obtain ⟨u,_,m⟩ := mem_biUnion.mp h
    obtain ⟨v,r,rfl⟩ := mem_image.mp m
    rcases mem_nbr.mp r with a|a
    · exact mem_union_left _ a
    · exact mem_union_right _ (mem_image.mpr ⟨_,a,rfl⟩)
  simp_rw [←eq]
  rw [← card_biUnion dis,Nat.two_mul]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le))

theorem fits_layout (K : ℕ) (G : Graph V) (f : V → ℕ → V)
    (ok : ∀ u, Exact (f u) (nbr G u)) : Fits K G (layout K G f) := by
  constructor
  · intro u v
    constructor
    · intro e
      obtain ⟨i,h,rfl⟩ := (ok u).2.1 v (mem_nbr.mpr e)
      refine ⟨blockAt K (f u) (nbr G u).card (i/K),mem_biUnion.mpr ⟨u,mem_univ _,?_⟩,
        mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr h,rfl⟩,rfl⟩⟩
      exact mem_image.mpr ⟨i/K,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.le)),rfl⟩
    · rintro ⟨X,a,b⟩
      obtain ⟨w,_,m⟩ := mem_biUnion.mp a
      obtain ⟨j,_,e⟩ := mem_image.mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨i,g,rfl⟩ := mem_image.mp b
      exact mem_nbr.mp ((ok _).1 _ (mem_range.mp (mem_filter.mp g).1))
  · apply (Nat.mul_le_mul_right K (card_biUnion_le ..)).trans
    rw [Finset.sum_mul]
    apply le_trans (b := ∑ u, (K+(nbr G u).card))
    · apply sum_le_sum
      intro u _
      have h : (pieces K G f u).card ≤ (nbr G u).card/K+1 :=
        card_image_le.trans (card_range _).le
      apply (Nat.mul_le_mul_right _ h).trans
      rw [Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add_left (Nat.div_mul_le_self ..) _
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
    exact Nat.add_le_add_left (sum_deg _) _

end DynamicSpanners.Regroup

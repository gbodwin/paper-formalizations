import FixedStretch.Panels
namespace FixedStretch.Transfer
open Finset
variable {X : Type} [DecidableEq X]
attribute [local instance] Classical.propDecidable

def rows (S : Finset (Panel X)) (B : ℕ) (x z : Point X) :=
  x = z ∨ B ≤ (two S roles 3 0 x z).card ∨ B ≤ (two S roles 2 1 x z).card

def cols (S : Finset (Panel X)) (B : ℕ) (x z : Point X) :=
  x = z ∨ B ≤ (two S roles 3 2 x z).card ∨ B ≤ (two S roles 0 1 x z).card

noncomputable def cool (P : Finset (Point X)) (S : Finset (Panel X)) (D : ℕ) :=
  P.filter fun x => ∀ i, (one S roles i x).card < D

theorem extend_bound {Y : Type} [DecidableEq Y] (S : Finset Y) (y : Y)
    (p : Y → Prop) [DecidablePred p] (D : ℕ)
    (h : (S.filter p).card ≤ D) (he : p y → (S.filter p).card < D) :
    ((insert y S).filter p).card ≤ D := by
  rw [filter_insert]
  split
  · exact (card_insert_le _ _).trans (he (by assumption))
  exact h

theorem maximal (P : Finset (Point X)) (D B : ℕ) :
    ∃ S ⊆ full P, bounds S D B ∧
      ∀ T ⊆ cool P S D, boxes T (rows S B) (cols S B) ⊆ S := by
  let L := (full P).powerset.filter fun S => bounds S D B
  have hem : ∅ ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by
    simp [bounds,one,two]⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image L card ⟨∅,hem⟩
  obtain ⟨hs,hb⟩ := mem_filter.mp hS
  refine ⟨S,mem_powerset.mp hs,hb,?_⟩
  intro T hT y hy
  obtain ⟨⟨ha,hb',hc,hd⟩,shape,h₁,h₂,h₃,h₄⟩ := unpack hy
  have inside : y ∈ full P := by
    simp only [full,boxes,pairs,mem_filter,mem_product,Prod.mk.injEq]
    obtain ⟨u,v,w,z⟩ := shape
    have sub := hT.trans (filter_subset _ _)
    exact ⟨⟨⟨⟨sub ha,sub hb'⟩,u.symm,fun h => h₁ (.inl h)⟩,
      ⟨⟨sub hc,sub hd⟩,w.symm,fun h => h₂ (.inl h)⟩⟩,
      ⟨z.symm,v⟩,fun h => h.elim (fun e => h₃ (.inl e)) (fun e => h₄ (.inl e))⟩
  have hh (i) : roles i y ∈ cool P S D := by
    fin_cases i
    · exact hT hb'
    · exact hT hd
    · exact hT hc
    · exact hT ha
  have pair (i j : Fin 4) (e : i.val+1 = j.val ∨ i=0 ∧ j=3) :
      (two S roles i j (roles i y) (roles j y)).card < B := by
    have rev (i j : Fin 4) : two S roles i j (roles i y) (roles j y) =
        two S roles j i (roles j y) (roles i y) := by ext; simp [two,and_comm]
    rcases (show i=0 ∧ j=1 ∨ i=1 ∧ j=2 ∨ i=2 ∧ j=3 ∨ i=0 ∧ j=3 by omega)
      with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact lt_of_not_ge fun h => h₄ (.inr (.inr h))
    · rw [rev]; exact lt_of_not_ge fun h => h₂ (.inr (.inr h))
    · rw [rev]; exact lt_of_not_ge fun h => h₃ (.inr (.inl h))
    · rw [rev]; exact lt_of_not_ge fun h => h₁ (.inr (.inl h))
  have step : bounds (insert y S) D B := by
    constructor
    · intro i x
      apply extend_bound _ _ (fun z => roles i z = x) _ (hb.1 _ _)
      rintro rfl
      exact (mem_filter.mp (hh i)).2 i
    intro i j e x z
    apply extend_bound _ _ (fun w => roles i w = x ∧ roles j w = z) _ (hb.2 i j e _ _)
    rintro ⟨rfl,rfl⟩
    exact pair _ _ e
  by_contra hn
  have he := hmax (insert y S) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset inside (mem_powerset.mp hs)),step⟩)
  rw [card_insert_of_notMem hn] at he
  omega

theorem scale_count {Y E : Type} [DecidableEq E] (S : Finset Y) (p : Y → E)
    (P : Finset E) (D : ℕ) :
    (P.filter fun e => D ≤ (S.filter fun y => p y = e).card).card * D ≤ S.card := by
  let T := P.filter fun e => D ≤ (S.filter fun y => p y = e).card
  have := sum_le_sum (s := T) (fun e he => (mem_filter.mp he).2)
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at this
  exact this.trans (card_filter_le _ _)

theorem cold_bound (P : Finset (Point X)) (S : Finset (Panel X)) (D : ℕ) :
    P.card*D ≤ (cool P S D).card*D + 4*S.card := by
  let Z (i : Fin 4) := P.filter fun x => D ≤ (one S roles i x).card
  have sub : P ⊆ cool P S D ∪ univ.biUnion Z := by
    intro x hx
    by_cases h : ∀ i, (one S roles i x).card < D
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩)
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  apply (Nat.mul_le_mul_right D h).trans
  rw [add_mul,sum_mul]
  exact Nat.add_le_add_left ((sum_le_sum (fun i _ => scale_count S (roles i) P D)).trans_eq
    (by simp)) _

theorem conflict_degree {S : Finset (Panel X)} {D B g : ℕ} (h : bounds S D B)
    (hb : 0 < B) (hg : D ≤ g*B) (P : Finset (Point X)) (x : Point X)
    (i j u v : Fin 4) :
    (P.filter fun z => x=z ∨ B ≤ (two S roles i j x z).card ∨
      B ≤ (two S roles u v x z).card).card ≤ 1+2*g := by
  let Z (a b : Fin 4) := P.filter fun z => B ≤ (two S roles a b x z).card
  have cap (a b : Fin 4) : (Z a b).card ≤ g := by
    apply Nat.le_of_mul_le_mul_right _ hb
    have ht := (scale_count (one S roles a x) (roles b) P B).trans ((h.1 a x).trans hg)
    simp only [one,filter_filter] at ht
    exact ht
  have hc := card_insert_le x (Z i j ∪ Z u v)
  have hu := (card_union_le _ _).trans (Nat.add_le_add (cap i j) (cap u v))
  apply le_trans (card_le_card (t := insert x (Z i j ∪ Z u v)) ?_) (by omega)
  intro z hz
  obtain ⟨hp,he|he|he⟩ := mem_filter.mp hz
  · exact mem_insert.mpr (.inl he.symm)
  · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hp,he⟩))
  exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hp,he⟩))
end FixedStretch.Transfer

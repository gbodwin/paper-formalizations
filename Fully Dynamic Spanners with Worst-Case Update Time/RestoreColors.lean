import RestoreWitness
namespace DynamicSpanners.Restore
open Regroup Regroup.Link Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def pane (K : ℕ) (w : Bank V) (u : V) (j : ℕ) := win ((w.view K).cells u) j

theorem hits_slot (K : ℕ) (w : Bank V) (u v : V) (j : ℕ) :
    v ∈ pane K w u j ↔ ∃ i < (nbr w.graph u).card,
      w.pos u i = v ∧ (i/K=j ∨ i/K=j+1) := by
  constructor
  · intro h
    rcases mem_union.mp h with a|a <;>
      obtain ⟨i,m,b⟩ := mem_image.mp a <;>
      refine ⟨i,mem_range.mp (mem_filter.mp m).1,b,?_⟩
    · exact .inl (mem_filter.mp m).2
    · exact .inr (mem_filter.mp m).2
  · rintro ⟨i,b,h,z|z⟩
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr b,z⟩,h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr b,z⟩,h⟩)

theorem named (K : ℕ) (w : Bank V) (u v : V) (S : Finset V) (c : V) :
    label (panels K w) S u v c ↔ ∃ j : ℕ, v ∈ pane K w u j ∧ c ∈ lamp S (pane K w u j) := by
  constructor
  · rintro ⟨X,g,h,r⟩
    obtain ⟨a,_,p⟩ := mem_biUnion.mp g
    obtain ⟨j,_,e⟩ := mem_image.mp p
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨j,h,r⟩
  · rintro ⟨j,a,b⟩
    obtain ⟨i,h,_,e⟩ := (hits_slot ..).mp a
    have l : i/K ≤ (nbr w.graph u).card/K := Nat.div_le_div_right h.le
    exact ⟨_,mem_biUnion.mpr ⟨u,mem_univ _,mem_image.mpr
      ⟨j,mem_range.mpr (by omega),rfl⟩⟩,a,b⟩

/-- Locate one incidence by inverse slot and inspect its two possible windows. -/
def lamps (K : ℕ) (w : Bank V) (S : Finset V) (u v : V) :=
  if v ∈ nbr w.graph u then
    let j := locate (w.pos u) (nbr w.graph u).card v / K
    lamp S (pane K w u j) ∪ lamp S (pane K w u (j-1))
  else ∅

theorem lamps_eq (K : ℕ) {w : Bank V} (ok : w.ok) (S : Finset V) (u v c : V) :
    c ∈ lamps K w S u v ↔ label (panels K w) S u v c := by
  rw [named,lamps]
  split
  next m =>
    let i := locate (w.pos u) (nbr w.graph u).card v
    obtain ⟨a,b⟩ := found (ok u) m
    change i < _ at a
    change w.pos u i = v at b
    constructor
    · intro t
      rcases mem_union.mp t with q|q
      · exact ⟨i/K,(hits_slot ..).mpr ⟨i,a,b,.inl rfl⟩,q⟩
      · exact ⟨i/K-1,(hits_slot ..).mpr ⟨i,a,b,by cases i/K <;> simp⟩,q⟩
    · rintro ⟨j,m',h⟩
      obtain ⟨k,l,p,t⟩ := (hits_slot ..).mp m'
      have eq := (ok u).2.2 _ a _ l (b.trans p.symm)
      subst k
      have z : j=i/K ∨ j=i/K-1 := by omega
      rcases z with rfl|rfl
      · exact mem_union_left _ h
      · exact mem_union_right _ h
  next no =>
    simp only [notMem_empty,false_iff]
    rintro ⟨j,m,_⟩
    obtain ⟨i,h,rfl,_⟩ := (hits_slot ..).mp m
    exact no ((ok u).1 _ h)

def records (K : ℕ) (w : Bank V) (S : Finset V) (e : V × V) :=
  if e ∈ w.graph then (lamps K w S e.1 e.2) ×ˢ (lamps K w S e.2 e.1) else ∅

theorem records_ok (K : ℕ) {w : Bank V} (ok : w.ok) (S : Finset V) (e : V × V) :
    (records K w S e).card ≤ 4 ∧ ∀ p, p ∈ records K w S e ↔ e ∈ bucket w.graph (panels K w) S p := by
  have b (a v : V) : (lamps K w S a v).card ≤ 2 := by
    unfold lamps
    split
    · apply (card_union_le ..).trans
      simp only [lamp,first_size];omega
    · simp
  unfold records
  split
  next h =>
    refine ⟨?_,fun p => ?_⟩
    · rw [card_product];exact Nat.mul_le_mul (b ..) (b ..)
    · simp only [mem_product,lamps_eq K ok,bucket,mem_filter,h,true_and]
  next h => simp [bucket,h]
end DynamicSpanners.Restore

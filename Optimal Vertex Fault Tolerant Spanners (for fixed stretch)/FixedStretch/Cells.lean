import FixedStretch.Round
namespace FixedStretch.Transfer
open Finset
attribute [local instance] Classical.propDecidable
variable {Y E : Type} [DecidableEq Y] [Fintype E] [DecidableEq E]


abbrev Index (E : Type) := Option (((Fin 4) × (Fin 4)) × E × E)

def one (S : Finset Y) (p : (Fin 4) → Y → E) (i : (Fin 4)) (x : E) :=
  S.filter fun y => p i y = x

def two (S : Finset Y) (p : (Fin 4) → Y → E) (i j : (Fin 4)) (x z : E) :=
  S.filter fun y => p i y = x ∧ p j y = z

def Reg (S : Finset Y) (p : (Fin 4) → Y → E) (k d b l : ℕ) : Prop :=
  (∀ (i : (Fin 4)), k ≤ i.val → ∀ x, (one S p i x).card ≤ d) ∧
  ∀ (i j : (Fin 4)), i < j → k ≤ j.val → ∀ x z,
    (two S p i j x z).card ≤ if i.val < k then l else b

def Three (S : Finset Y) (p : (Fin 4) → Y → E) : Prop :=
  ∀ (k i j : (Fin 4)), k ≠ i → k ≠ j → i < j → ∀ w x z,
    (one S p k w ∩ two S p i j x z).card ≤ 4

def next (S : Finset Y) (p : (Fin 4) → Y → E) (k : (Fin 4)) (m d b l : ℕ) :
    Stage Y E (Index E) where
  pool := S
  role := p k
  cell
    | none => S
    | some ((i,j),x,z) => if i ≤ j ∧ k < j then two S p i j x z else ∅
  cap
    | none => m*d
    | some ((i,j),_,_) => if i = j then d else if i ≤ k then l else b

theorem eleven (S : Finset Y) (p : Fin 4 → Y → E) (k : Fin 4) (m d b l : ℕ)
    (y : Y) :
    (univ.filter fun a => y ∈ (next S p k m d b l).cell a).card ≤ 11 := by
  let J := (univ : Finset ((Fin 4) × (Fin 4))).filter fun a => a.1 ≤ a.2
  let v := fun a : (Fin 4) × (Fin 4) => some (a,p a.1 y,p a.2 y)
  have sub : (univ.filter fun a => y ∈ (next S p k m d b l).cell a) ⊆
      insert none (J.image v) := by
    intro a ha
    cases a with
    | none => simp
    | some a =>
      obtain ⟨⟨i,j⟩,x,z⟩ := a
      have hy := (mem_filter.mp ha).2
      simp only [next] at hy
      split at hy
      · rename_i h
        obtain ⟨_,rfl,rfl⟩ := mem_filter.mp hy
        exact mem_insert_of_mem (mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h.1⟩,rfl⟩)
      simp at hy
  have hj : J.card = 10 := by unfold J; decide
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans hj.le) _))

omit [Fintype E] in
theorem regular {S U : Finset Y} {p : (Fin 4) → Y → E} {k : (Fin 4)} {m d b l : ℕ}
    (hs : U ⊆ S) (ho : ok (next S p k m d b l) U) :
    Reg U p (k.val+1) d b l := by
  have eq (i j : (Fin 4)) (x z : E) :
      U ∩ two S p i j x z = two U p i j x z := by
    ext y
    simp only [two,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs h.1,h.2⟩⟩
  constructor
  · intro i hi x
    have h := ho (some ((i,i),x,x))
    simp only [next,ite_eq_left (show i ≤ i ∧ k < i by omega),ite_true,eq] at h
    simpa [one,two] using h
  intro i j hij hj x z
  have h := ho (some ((i,j),x,z))
  simpa only [next,ite_eq_left (show i ≤ j ∧ k < j by omega),ite_eq_right hij.ne,
    eq,show (i ≤ k) = (i.val < k.val + 1) by apply propext; omega] using h

omit [DecidableEq Y] [Fintype E] in
theorem two_one (S : Finset Y) (p : (Fin 4) → Y → E) (i j : (Fin 4)) (x z : E) :
    two S p i j x z ⊆ one S p i x := by
  intro y hy
  obtain ⟨hs,hx,_⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hs,hx⟩

omit [Fintype E] in
theorem incoming {S : Finset Y} {p : (Fin 4) → Y → E} {k : (Fin 4)} {m d r b b' : ℕ}
    (hg : Reg S p k.val (r*d) b (r*(2*b))) (hsize : S.card ≤ m*(r*d))
    (hb : b ≤ r*b') (hr : 1 ≤ r) :
    ∀ i, (S ∩ (next S p k m d b' (2*b)).cell i).card ≤
      r*(next S p k m d b' (2*b)).cap i := by
  intro a
  apply (card_le_card inter_subset_right).trans
  rcases a with _|⟨⟨i,j⟩,x,z⟩
  · exact hsize.trans_eq (by simp [next];ring)
  simp only [next]
  split
  · rename_i hij
    split
    · rename_i h
      subst i
      exact (card_le_card (two_one _ _ _ _ _ _)).trans (hg.1 j (by omega) x)
    · rename_i h
      have e := hg.2 i j (by omega) (by omega) x z
      have := Nat.le_mul_of_pos_left (2*b) hr
      split <;> split at e <;> omega
  simp

omit [Fintype E] in
theorem admission {S : Finset Y} {p : (Fin 4) → Y → E} {k : (Fin 4)} {m d r b b' : ℕ}
    (hg : Reg S p k.val (r*d) b (r*(2*b))) (ht : Three S p)
    (hm : 2*r ≤ m) (hd : 2*b ≤ d) (hl : 8 ≤ b) (hl' : 8 ≤ b') :
    ∀ x i, 2*((one S p k x) ∩ (next S p k m d b' (2*b)).cell i).card ≤
      (next S p k m d b' (2*b)).cap i := by
  intro w a
  rcases a with _|⟨⟨i,j⟩,x,z⟩
  · apply (Nat.mul_le_mul_left _ ((card_le_card inter_subset_left).trans
      (hg.1 k le_rfl w))).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hm
  simp only [next]
  split
  · rename_i h
    have hc : 2*(one S p k w ∩ two S p i j x z).card ≤ 2*b := by
      by_cases hi : i = k ∨ i = j
      · have he := hg.2 k j h.2 h.2.le w z
        rw [ite_eq_right (lt_irrefl _)] at he
        apply Nat.mul_le_mul_left
        apply le_trans _ he
        apply card_le_card
        intro y hy
        obtain ⟨hy',hy''⟩ := mem_inter.mp hy
        exact mem_filter.mpr ⟨(mem_filter.mp hy').1,(mem_filter.mp hy').2,
          (mem_filter.mp hy'').2.2⟩
      have he := ht k i j (by omega) h.2.ne (by omega) w x z
      omega
    split
    · exact hc.trans hd
    split
    · exact hc
    have he := ht k i j (by omega) h.2.ne (by omega) w x z
    omega
  simp
end FixedStretch.Transfer

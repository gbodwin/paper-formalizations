import FixedStretch.ThreeRounds
namespace FixedStretch.Transfer
open Finset SimpleGraph Grouping
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 2048
variable {X : Type} [DecidableEq X] [Fintype X] {A W : Finset X} {f q : ℕ}

def Good (H : SimpleGraph X) (f : ℕ) (c : A → Option (Fin q)) :=
  (∀ i j b, c i = some b → c j = some b → Near H f i.val j.val) ∧
  ∀ S : Finset A, (∀ i ∈ S, c i = none) → (∀ i ∈ S, ∀ j ∈ S, Near H f i.val j.val) →
    S.card ≤ q

noncomputable def rareList (H : SimpleGraph X) (f : ℕ) (x z : X) :=
  if Near H f x z then ∅ else joint H x z

omit [DecidableEq X] in
theorem rareLimit (H : SimpleGraph X) (f : ℕ) (x z : X) :
    (rareList H f x z).card ≤ 2*f := by
  unfold rareList
  split
  · simp
  exact le_of_not_gt (by assumption)

noncomputable def individual (H : SimpleGraph X) (f : ℕ) (c : A → Option (Fin q)) (y : X) :=
  univ.filter fun i : A => c i = none ∧ H.Adj i.val y ∧
    ∀ j : A, H.Adj j.val y → Near H f i.val j.val

omit [DecidableEq X] in
theorem individualLimit {H : SimpleGraph X} {c : A → Option (Fin q)} (h : Good H f c)
    (y : X) : (individual H f c y).card ≤ q :=
  h.2 _ (fun _ hi => (mem_filter.mp hi).2.1)
    (fun _ hi _ hj => (mem_filter.mp hi).2.2.2 _ (mem_filter.mp hj).2.2.1)

noncomputable def members (H : SimpleGraph X) (c : A → Option (Fin q)) (y : X) (b : Fin q) :=
  univ.filter fun i : A => c i = some b ∧ H.Adj i.val y

abbrev Fields (A W : Finset X) (q f : ℕ) :=
  (A → Option (Fin q)) × (A → A → Fin (2*f) → Option X) ×
    (W → (Fin q → Option A) × (Fin q → Fin (A.card+1)))

noncomputable def fields (W : Finset X) (H : SimpleGraph X) (f : ℕ)
    (c : A → Option (Fin q)) : Fields A W q f :=
  (c,fun i j => pack (2*f) (rareList H f i.val j.val),
    fun y => (pack q (individual H f c y.val),fun b =>
      ⟨(members H c y.val b).card,Nat.lt_succ_of_le (by simpa using
        (members H c y.val b).card_le_univ)⟩))

theorem covers {H K : SimpleGraph X} {c c' : A → Option (Fin q)}
    (hg : Good H f c) (hk : Good K f c')
    (he : fields W H f c = fields W K f c') (i : A) (y : W) :
    Settled f H K (i.val,y.val) := by
  have h := congrArg Prod.fst he
  change c = c' at h
  subst c'
  have eq := congrArg (fun z : Fields A W q f => z.2.2 y) he
  intro D hd e
  obtain ⟨ha,hs⟩ := deleteEdges_adj.mp e
  cases hi : c i with
  | some b =>
    have hc : (members H c y b).card = (members K c y b).card :=
      congrArg Fin.val (congrFun (congrArg Prod.snd eq) b)
    have alive : ∃ j ∈ members K c y b, s(j.val,y.val) ∉ D.links := by
      by_contra! hh
      have sub : members K c y b ⊆ members H c y b := by
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.1,hd.2.2 _ (hh j hj)⟩
      have hmem : i ∈ members H c y b := mem_filter.mpr ⟨mem_univ _,hi,ha⟩
      rw [← eq_of_subset_of_card_le sub hc.le] at hmem
      exact hs (hh i hmem)
    obtain ⟨j,hj,hgood⟩ := alive
    obtain ⟨_,hj',hadj⟩ := mem_filter.mp hj
    obtain ⟨path,l⟩ := near_walk (hk.1 i j b hi hj') D.links hd.2.1
    have edge : (K.deleteEdges D.links).Adj j.val y.val := deleteEdges_adj.mpr ⟨hadj,hgood⟩
    exact ⟨path.append edge.toWalk,by simp [l,Adj.toWalk]⟩
  | none =>
    suffices hb : K.Adj i.val y.val from ⟨.cons (deleteEdges_adj.mpr ⟨hb,hs⟩) .nil,by simp⟩
    by_cases hnear : ∀ j : A, H.Adj j.val y.val → Near H f i.val j.val
    · have hlist := pack_inj (individualLimit hg y.val) (individualLimit hk y.val)
        (congrArg Prod.fst eq)
      have hx : i ∈ individual H f c y.val := mem_filter.mpr ⟨mem_univ _,hi,ha,hnear⟩
      rw [hlist] at hx
      exact (mem_filter.mp hx).2.2.1
    push Not at hnear
    obtain ⟨j,hj,hj'⟩ := hnear
    have hlist := pack_inj (rareLimit H f i.val j.val) (rareLimit K f i.val j.val)
      (congrArg (fun z : Fields A W q f => z.2.1 i j) he)
    have hx : y.val ∈ rareList H f i.val j.val := by
      unfold rareList
      rw [ite_eq_right hj']
      exact mem_filter.mpr ⟨mem_univ _,ha,hj⟩
    rw [hlist] at hx
    unfold rareList at hx
    split at hx
    · contradiction
    exact (mem_filter.mp hx).2.1

def patchCost (n a t q f : ℕ) :=
  width a*a + (width n*(2*f)*a*a + (width a*q+width a*q)*t)

theorem patch (A W : Finset X) (q f : ℕ) (ht : A.card ≤ q*q) (hq : q ≤ A.card) :
    ∃ c : SimpleGraph X → Fin (2^patchCost (Fintype.card X) A.card W.card q f),
      ∀ H K, c H = c K → ∀ x ∈ A, ∀ y ∈ W, Settled f H K (x,y) := by
  have hh (H : SimpleGraph X) : ∃ c : A → Option (Fin q), Good H f c := by
    obtain ⟨c,h₁,h₂⟩ := partition (fun i j : A => Near H f i.val j.val) q q univ
      (by simpa using ht)
    exact ⟨c,fun i j => h₁ i (mem_univ _) j (mem_univ _),fun S => h₂ S (subset_univ _)⟩
  choose c hc using hh
  obtain ⟨e,he⟩ := Rectangle.shrink (fun H => fields W H f (c H))
    (b := patchCost (Fintype.card X) A.card W.card q f) (by
      simp only [Fields,Fintype.card_fun,Fintype.card_prod,Fintype.card_option,
        Fintype.card_coe,Fintype.card_fin]
      unfold patchCost
      rw [pow_add,pow_add _ (_*A.card),pow_mul _ (_*q+_*q),pow_add]
      simp only [pow_mul]
      have hu := width_spec A.card
      have hv := width_spec (Fintype.card X)
      have hz := (Nat.succ_le_succ hq).trans hu
      gcongr)
  exact ⟨e,fun H K eq x hx y hy => covers (hc H) (hc K) (he H K eq) ⟨x,hx⟩ ⟨y,hy⟩⟩

omit [DecidableEq X] [Fintype X] in
theorem flip {H K : SimpleGraph X} {x y : X} (h : Settled f H K (x,y)) :
    Settled f H K (y,x) := by
  intro D hd e
  obtain ⟨w,hw⟩ := h D hd e.symm
  exact ⟨w.reverse,by simpa using hw⟩
end FixedStretch.Transfer

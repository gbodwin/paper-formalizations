import Oracle.General
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
open SimpleGraph Classical Finset
noncomputable section
namespace Oracle
variable {V : Type} {G : SimpleGraph V} {X : Finset V} {r s u v : V} {D : ℕ}

theorem claim17 (S : Star G r X) (hs : s ∈ X) : Star G s (desc G r X s) where
  root := mem_desc.mpr ⟨hs,Bet.last (S.reach hs)⟩
  reach h := (mem_desc.mp h).2.2.1
  closed h b := by
    obtain ⟨hv,a⟩ := mem_desc.mp h
    exact mem_desc.mpr ⟨S.closed hv (a.insert b).1,(a.insert b).2⟩

theorem avoid (hv : v ∈ X \ desc G r X s) (b : Bet G r u v) (S : Star G r X) :
    u ∈ X \ desc G r X s := by
  obtain ⟨h,n⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨S.closed h b,fun e =>
    n (mem_desc.mpr ⟨h,((mem_desc.mp e).2.join b).1⟩)⟩

/-- Claim 18 needs s ≠ r since the center must be in the set. -/
theorem claim18 (S : Star G r X) (n : s ≠ r) : Star G r (X \ desc G r X s) where
  root := mem_sdiff.mpr ⟨S.root,fun e => by
    have := (mem_desc.mp e).2.strict n
    simp at this⟩
  reach h := S.reach (mem_sdiff.mp h).1
  closed h b := avoid h b S

def rest (G : SimpleGraph V) (r : V) (X : Finset V) (s : V) :=
  insert s (X \ desc G r X s)

theorem claim19 (S : Star G r X) (hs : s ∈ X) : Star G r (rest G r X s) where
  root := by
    by_cases n : s = r
    · simp [rest,n]
    · exact mem_insert_of_mem (claim18 S n).root
  reach h := by
    rcases mem_insert.mp h with e | e
    · exact S.reach (e ▸ hs)
    · exact S.reach (mem_sdiff.mp e).1
  closed := by
    intro a b hb h
    rcases mem_insert.mp hb with e | e
    · subst b
      by_cases n : a = s
      · exact mem_insert.mpr (.inl n)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨S.closed hs h,fun e =>
        (h.strict n).not_ge ((mem_desc.mp e).2.strict (Ne.symm n)).le⟩)
    · exact mem_insert_of_mem (avoid e h S)

/-- Definition 3 as the directed parent relation. All arcs drop one level
when followed backwards and each nonroot has exactly one predecessor. -/
structure Spanning (G : SimpleGraph V) (r : V) (X : Finset V) (T : V → V → Prop) : Prop where
  root : r ∈ X
  arc : ∀ {a b}, T a b → a ∈ X ∧ b ∈ X ∧ Parent G r a b
  total : ∀ {b}, b ∈ X → b ≠ r → ∃! a, T a b

theorem claim20 {T U : V → V → Prop} (S : Star G r X) (hs : s ∈ X)
    (t : Spanning G r (rest G r X s) T) (u : Spanning G s (desc G r X s) U) :
    Spanning G r X (fun a b => T a b ∨ U a b) := by
  have sub : rest G r X s ⊆ X := insert_subset hs sdiff_subset
  have only {a b} (p : U a b) : b ∉ rest G r X s := by
    obtain ⟨_,hb,_,e⟩ := u.arc p
    intro q
    rcases mem_insert.mp q with eq | h
    · simp [eq] at e
    · exact (mem_sdiff.mp h).2 hb
  refine ⟨S.root,?_,?_⟩
  · intro a b h
    rcases h with h | h
    · obtain ⟨ha,hb,e⟩ := t.arc h
      exact ⟨sub ha,sub hb,e⟩
    · obtain ⟨ha,hb,p,d⟩ := u.arc h
      obtain ⟨ha,ea⟩ := mem_desc.mp ha
      obtain ⟨hb,eb⟩ := mem_desc.mp hb
      exact ⟨ha,hb,p,by rw [← ea.2.2,← eb.2.2,Nat.add_assoc,d]⟩
  · intro b hb n
    by_cases h : b ∈ rest G r X s
    · obtain ⟨a,p,uniq⟩ := t.total h n
      exact ⟨a,.inl p,fun z e => e.elim (uniq z) (fun q => (only q h).elim)⟩
    · have bD : b ∈ desc G r X s :=
        by_contra fun q => h (mem_insert_of_mem (mem_sdiff.mpr ⟨hb,q⟩))
      obtain ⟨a,p,uniq⟩ := u.total bD (fun e => h (mem_insert.mpr (.inl e)))
      exact ⟨a,.inr p,fun z e => e.elim (fun q => (h (t.arc q).2.1).elim) (uniq z)⟩

/-- A maximum degree bound, stated without a global enumeration. -/
def Bound (G : SimpleGraph V) (D : ℕ) :=
  ∀ v (Y : Finset V), (∀ y ∈ Y, G.Adj v y) → Y.card ≤ D

theorem unionBound {I : Type} (A : Finset I) (F : I → Finset V) {k : ℕ}
    (h : ∀ i ∈ A, (F i).card ≤ k) : (A.biUnion F).card ≤ A.card * k := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi, Nat.add_mul, one_mul]
    have := h i (by simp)
    have := ih (fun a ha => h a (mem_insert_of_mem ha))
    exact (card_union_le _ _).trans (by omega)

theorem cover (S : Star G r X) (s : V) :
    (desc G r X s).erase s ⊆
      (X.filter (Parent G r s)).biUnion (desc G r X) := by
  intro v hv
  obtain ⟨n,h⟩ := mem_erase.mp hv
  obtain ⟨hv,b⟩ := mem_desc.mp h
  obtain ⟨a,e,k⟩ := first b.2.1 (Ne.symm n)
  obtain ⟨ra,rs⟩ := b.insert k
  exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨S.closed hv ra,e,by
    rw [← dist_eq_one_iff_adj.mpr e,rs.2.2]⟩, mem_desc.mpr ⟨hv,ra⟩⟩

/-- Lemma 13, clearing the lower ceiling and encoding the upper as 3d ≤ n+2. -/
theorem lemma13 (S : Star G r X) (bd : Bound G D) (pos : 0 < D) :
    ∃ s ∈ X, X.card ≤ 3*D*(desc G r X s).card ∧ 3*(desc G r X s).card ≤ X.card+2 := by
  let F := desc G r X
  let A := X.filter fun v => X.card ≤ 3*D*(F v).card
  have e : F r = X := by ext v; simp [F]; exact fun h => S.reach h
  have hr : r ∈ A := mem_filter.mpr ⟨S.root,by rw [e]; nlinarith⟩
  obtain ⟨s,hs,mx⟩ := exists_max_image A (G.dist r) ⟨_,hr⟩
  obtain ⟨h,lo⟩ := mem_filter.mp hs
  refine ⟨s,h,lo,?_⟩
  let C := X.filter (Parent G r s)
  have small (a) (ha : a ∈ C) : 3*D*(F a).card < X.card := by
    obtain ⟨hx,_,d⟩ := mem_filter.mp ha
    exact lt_of_not_ge fun l => by
      have := mx a (mem_filter.mpr ⟨hx,l⟩)
      omega
  have sm : 3*(F s).card ≤ X.card+2 := by
    by_cases ne : C.Nonempty
    · obtain ⟨c,hc,big⟩ := exists_max_image C (fun a => (F a).card) ne
      have l := (card_le_card (cover S s)).trans (unionBound C F big)
      rw [card_erase_of_mem (claim17 S h).root] at l
      have upper := l.trans (Nat.mul_le_mul_right _ (bd s C (fun _ m => (mem_filter.mp m).2.1)))
      have a := small c hc
      rw [Nat.mul_assoc] at a
      change (F s).card - 1 ≤ _ at upper
      omega
    · have l := card_le_card (cover S s)
      rw [card_erase_of_mem (claim17 S h).root] at l
      change (F s).card - 1 ≤ (C.biUnion F).card at l
      simp [not_nonempty_iff_eq_empty.mp ne] at l
      have := card_pos.mpr (show X.Nonempty from ⟨r,S.root⟩)
      omega
  exact sm

def Split (G : SimpleGraph V) (D : ℕ) (r : V) (X : Finset V) (s : V) :=
  s ∈ X ∧ X.card ≤ 4*D*(desc G r X s).card ∧ 2*(desc G r X s).card ≤ X.card+1

end Oracle

import VFTEmulators.Buckets
namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section

variable {V I : Type*} [DecidableEq V] [DecidableEq I] {k : ℕ}

theorem plateau (U : Finset V) (size : U.card ≤ k) (A : ℕ → Finset V)
    (sub : ∀ j, A j ⊆ U) (mono : ∀ j, A j ⊆ A (j+1)) (base : (A 0).Nonempty) :
    ∃ i < k, A (i+1) ⊆ A i := by
  by_contra! no
  have grow : ∀ j ≤ k, j < (A j).card := by
    intro j hj
    induction j with
    | zero => exact card_pos.mpr base
    | succ j ih =>
      have strict := card_lt_card (show A j ⊂ A (j+1) from ⟨mono j,no j hj⟩)
      exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hj)) strict
  exact (not_lt_of_ge ((card_le_card (sub k)).trans size)) (grow k le_rfl)

variable {L R : I → V} {D : Finset I} {rank : I → ℕ}

/-- Every edge has a potential separating its endpoints by more than k steps.
Each earlier edge changes the potential by at most one step in either direction. -/
def Separated (D : Finset I) (L R : I → V) (rank : I → ℕ) (k : ℕ) : Prop :=
  ∀ e ∈ D, ∃ (φ : V → ℝ≥0∞) (c : ℝ≥0∞),
    φ (L e) = 0 ∧ (k : ℝ≥0∞)*c < φ (R e) ∧
    ∀ a ∈ D, rank a < rank e →
      φ (L a) ≤ φ (R a)+c ∧ φ (R a) ≤ φ (L a)+c

omit [DecidableEq I] [DecidableEq V] in
theorem Separated.subset {E : Finset I} (h : Separated D L R rank k) (sub : E ⊆ D) :
    Separated E L R rank k := by
  intro e he
  obtain ⟨φ,c,a,b,z⟩ := h e (sub he)
  exact ⟨φ,c,a,b,fun x hx => z x (sub hx)⟩

theorem separated_cut (U : Finset V) (size : U.card ≤ k)
    (inside : ∀ e ∈ D, L e ∈ U ∧ R e ∈ U)
    (h : Separated D L R rank k) (hw : Set.InjOn rank ↑D)
    {e : I} (he : e ∈ D) (big : ∀ a ∈ D, rank a ≤ rank e) :
    ∃ A ⊆ U, L e ∈ A ∧ R e ∉ A ∧ ∀ a ∈ D.erase e, (L a ∈ A ↔ R a ∈ A) := by
  obtain ⟨φ,c,zero,far,step⟩ := h e he
  let A := fun i : ℕ => U.filter fun v => φ v ≤ i*c
  have mono : ∀ j, A j ⊆ A (j+1) := by
    intro j x hx
    obtain ⟨m,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m,b.trans (mul_le_mul' (by exact_mod_cast Nat.le_succ j) le_rfl)⟩
  have left : ∀ i, L e ∈ A i :=
    fun i => mem_filter.mpr ⟨(inside e he).1,zero.le.trans zero_le⟩
  obtain ⟨i,hi,eq⟩ := plateau U size A (fun _ => filter_subset ..) mono ⟨_,left 0⟩
  refine ⟨A i,filter_subset ..,left i,?_,?_⟩
  · intro mem
    exact (not_le_of_gt far) (((mem_filter.mp mem).2).trans
      (mul_le_mul' (by exact_mod_cast hi.le) le_rfl))
  intro a ha
  obtain ⟨ne,mem⟩ := mem_erase.mp ha
  have lt := lt_of_le_of_ne (big a mem) (fun same => ne (hw mem he same))
  obtain ⟨p,q⟩ := step a mem lt
  have move : ∀ x y, y ∈ U → φ y ≤ φ x+c → x ∈ A i → y ∈ A i := by
    intro x y my le mx
    apply eq
    apply mem_filter.mpr
    refine ⟨my,le.trans ((add_le_add ((mem_filter.mp mx).2) (le_refl c)).trans_eq ?_)⟩
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact ⟨move _ _ (inside a mem).2 q,move _ _ (inside a mem).1 p⟩

theorem separated_forest (U : Finset V) (nonempty : U.Nonempty)
    (inside : ∀ e ∈ D, L e ∈ U ∧ R e ∈ U)
    (h : Separated D L R rank k) (hw : Set.InjOn rank ↑D) (len : D.card ≤ k) :
    D.card < U.card := by
  induction U using Finset.strongInductionOn generalizing D with
  | _ U ih =>
    by_contra! large
    obtain ⟨e,he,top⟩ := D.exists_max_image rank
      (card_pos.mp ((card_pos.mpr nonempty).trans_le large))
    obtain ⟨A,sub,l,r,cut⟩ := separated_cut U (large.trans len) inside h hw he top
    have ne : A.Nonempty := ⟨_,l⟩
    have recurse : ∀ T, T ⊂ U → T.Nonempty → ∀ E ⊆ D,
        (∀ a ∈ E, L a ∈ T ∧ R a ∈ T) → E.card < T.card := by
      intro T small someT E es inc
      exact ih T small someT inc (h.subset es) (fun _ a _ b => hw (es a) (es b))
        ((card_le_card es).trans len)
    let test := fun a => L a ∈ A
    have left := recurse A ((ssubset_iff_of_subset sub).mpr ⟨_,(inside e he).2,r⟩) ne
      ((D.erase e).filter test) ((filter_subset ..).trans (erase_subset ..)) (by
        intro a ha
        obtain ⟨m,b⟩ := mem_filter.mp ha
        exact ⟨b,(cut a m).mp b⟩)
    have right := recurse (U \ A) (sdiff_ssubset sub ne) ⟨_,mem_sdiff.mpr ⟨(inside e he).2,r⟩⟩
      ((D.erase e).filter fun a => ¬test a) ((filter_subset ..).trans (erase_subset ..)) (by
        intro a ha
        obtain ⟨m,b⟩ := mem_filter.mp ha
        obtain ⟨x,y⟩ := inside a (mem_erase.mp m).2
        exact ⟨mem_sdiff.mpr ⟨x,b⟩,mem_sdiff.mpr ⟨y,fun z => b ((cut a m).mpr z)⟩⟩)
    have size := card_filter_add_card_filter_not (s := D.erase e) test
    have eq := card_erase_add_one he
    have count := card_sdiff_add_card_eq_card sub
    omega

end
end VFTEmulators

import OnlineReachabilityPreservers.PeelExtension

/-! A common core for an arbitrary finite collection of restrictions.
At every point of the core, only a small fraction of all trials can
include the point but fail to support a star there inside the core. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Buttress
open Finset Peel
open scoped Classical
variable {α Ω : Type*} [DecidableEq α] [Fintype Ω]
  {E : Ω → Finset (Finset α)} {r : ℕ}

noncomputable def misses (E : Ω → Finset (Finset α)) (r : ℕ)
    (T : Ω → Finset α) (S : Finset α) (x : α) :=
  univ.filter fun i => x ∈ T i ∧ ¬ Star (E i) (S ∩ T i) x r

def Stable (E : Ω → Finset (Finset α)) (r t : ℕ) (T : Ω → Finset α) (S : Finset α) :=
  ∀ x ∈ S, t * (misses E r T S x).card < Fintype.card Ω

/-- The sets of points restored differ by trial. Each point removed
in the recursion can be put back in every trial in which it misses. -/
theorem recover (T : Ω → Finset α) (empty : ∀ i, ∅ ∉ E i) (pos : 0 < r) (t : ℕ) (S : Finset α) :
    ∃ C ⊆ S, Stable E r t T C ∧ ∃ A : Ω → Finset α,
      (∀ i, A i ⊆ S ∩ T i) ∧ (∀ i, ∃ f : α → Fin r, Valid (E i) (A i) ∅ f) ∧
      (S.card - C.card) * Fintype.card Ω ≤ t * ∑ i, (A i).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ready : Stable E r t T S
    · exact ⟨S,Subset.rfl,ready,fun _ => ∅,fun _ => empty_subset _,
        fun i => ⟨fun _ => ⟨0,pos⟩,fun e he sub => (empty i (subset_empty.mp sub ▸ he)).elim⟩,by simp⟩
    unfold Stable at ready
    push Not at ready
    obtain ⟨x,m,large⟩ := ready
    obtain ⟨C,sub,ok,A,inside,paint,pay⟩ := ih _ (erase_ssubset m)
    let F := misses E r T S x
    let B (i : Ω) := if i ∈ F then insert x (A i) else A i
    have part (i) : A i ⊆ S ∩ T i :=
      (inside i).trans (inter_subset_inter (erase_subset ..) Subset.rfl)
    have off (i) : x ∉ A i := fun on => (mem_erase.mp (mem_inter.mp (inside i on)).1).1 rfl
    refine ⟨C,sub.trans (erase_subset ..),ok,B,?_,?_,?_⟩
    · intro i
      unfold B
      split
      next on => exact insert_subset (mem_inter.mpr ⟨m,(mem_filter.mp on).2.1⟩) (part i)
      exact part i
    · intro i
      unfold B
      split
      next on =>
        obtain ⟨f,good⟩ := paint i
        have prev : (insert x (A i)).erase x = A i := erase_insert (off i)
        refine Peel.restore (f := f) (prev.symm ▸ good) ?_
        rintro ⟨e,h,sep⟩
        have lower : insert x (A i) ⊆ S ∩ T i :=
          insert_subset (mem_inter.mpr ⟨m,(mem_filter.mp on).2.1⟩) (part i)
        exact (mem_filter.mp on).2.2 ⟨e,fun c =>
          ⟨(h c).1,(h c).2.1.trans lower,(h c).2.2⟩,sep⟩
      exact paint i
    have sum : ∑ i, (B i).card = (∑ i, (A i).card) + F.card := by
      have each (i) : (B i).card = (A i).card + if i ∈ F then 1 else 0 := by
        by_cases on : i ∈ F <;> simp [B,on,off]
      simp_rw [each]
      rw [sum_add_distrib,← sum_filter]
      simp
    have count : S.card - C.card = (S.erase x).card - C.card + 1 := by
      have := card_erase_add_one m
      have := card_le_card sub
      omega
    rw [count,add_mul,one_mul,sum,mul_add]
    exact Nat.add_le_add pay large

end OnlineReachabilityPreservers.Buttress

import Unlayered.InCopyWalk
import Unlayered.Ledger
namespace Unlayered.Product.Config
open SimpleGraph Grid Finset
open scoped Classical
noncomputable section
variable (C : Config) {a b : C.Demand} {u v : C.Node} {i : ℕ} {A B : C.Record}

theorem mark_inside {o : C.O} {s : C.I} (h : C.Mark (C.inside o s)) : Start C.ri s := by
  obtain ⟨_,_,he,h'⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
  exact h'

theorem inCopy_covered (h : C.InCopyWalk u v A) : C.Covered a A := by
  obtain ⟨o,s,t,p,_,_,rfl⟩ := h
  intro e he
  left
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
  induction f using Sym2.ind with
  | _ s t =>
    intro w hw
    rcases Sym2.mem_iff.mp hw with rfl|rfl <;> exact ⟨o,_,rfl⟩

namespace MoveCosts
variable {C} {gap : ℕ} (M : C.MoveCosts a gap)

theorem stationary (h : C.InCopyWalk u v A) (hv : C.Mark v) : M.Good u v A 0 := by
  have hc := C.inCopy_covered (a := a) h
  obtain ⟨o,s,t,p,rfl,rfl,rfl⟩ := h
  constructor
  · simp [D,inside]
  · rw [List.length_map,Walk.length_edges,Nat.cast_zero,zero_mul,zero_add]
    exact M.still s t (C.mark_inside hv) p
  · intro _ j hj
    exact ⟨⟨hj.1,by rw [Nat.add_zero,C.copy_unique hj.2 (C.in_copy o s)];exact C.in_copy ..⟩,hc⟩

theorem forward (hs : C.Same a b) (hi : i < len C.ho b)
    (h : C.InCopyWalk u (C.stop b i) A) (hb : B.toFinset = C.chain b i)
    (hl : B.length = C.m+1) : M.Good u (C.port b (i+1)) (A++B) 1 := by
  have hc := C.inCopy_covered (a := a) h
  obtain ⟨o,s,t,p,rfl,he,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj he.symm)
  have hg : M.D (C.port b (i+1)) - M.D (C.inside (C.loc b i) s) =
      C.fee a * M.sep.outer.score b.2.val := M.sep.delta b i hi
  have hf : 0 < C.fee a := by unfold fee; positivity
  obtain ⟨_,hu,he'⟩ := M.sep.outer.strict b.2.property
  constructor
  · rw [hg,Nat.cast_one,one_mul]
    exact mul_le_of_le_one_right hf.le hu
  · rw [List.length_append,List.length_map,Walk.length_edges,hl,Nat.cast_add,
      Nat.cast_add,Nat.cast_one,one_mul,fee]
    change _ + (M.φ (C.input b)-M.φ s) ≤ _
    linarith only [M.same b hs s p]
  · intro heq j hj
    rw [hg,Nat.cast_one,one_mul] at heq
    have hdir := he' (mul_left_cancel₀ hf.ne' (heq.trans (mul_one _).symm))
    obtain ⟨rfl,rfl⟩ := C.vertex_unique hj.1 hi.le
      (C.copy_unique hj.2 (C.in_copy _ _)) (Subtype.ext hdir.symm)
    refine ⟨⟨hi,C.in_copy ..⟩,?_⟩
    intro e hem
    rcases List.mem_append.mp hem with he|he
    · exact hc e he
    · right
      exact mem_biUnion.mpr ⟨_,mem_range.mpr hi,mem_union_right _ (hb ▸ List.mem_toFinset.mpr he)⟩

end MoveCosts
end
end Unlayered.Product.Config

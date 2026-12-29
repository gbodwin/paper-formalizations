import VeryFaulty
set_option synthInstance.maxSize 4096

namespace VeryFaulty.Unit.Appendix
open Finset Sum

/-- One finite graph with two disjoint, equally sized terminal sets. -/
structure Core where
  V : Type
  [fv : Fintype V]
  [de : DecidableEq V]
  I : Type
  [fi : Fintype I]
  X : I → V
  Y : I → V
  xi : Function.Injective X
  yi : Function.Injective Y
  apart : ∀ i j, X i ≠ Y j
  E : Edges V
  L : ℕ
attribute [instance] Core.fv Core.de Core.fi

namespace Core
variable (A : Core)
abbrev n := Fintype.card A.V
abbrev d := Fintype.card A.I
def S := univ.image A.X
def T := univ.image A.Y

theorem terminals : A.S.card = A.d ∧ A.T.card = A.d ∧ Disjoint A.S A.T := by
  refine ⟨(card_image_of_injective _ A.xi).trans card_univ,
    (card_image_of_injective _ A.yi).trans card_univ,disjoint_left.mpr ?_⟩
  intro v hv ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  obtain ⟨j,_,e⟩ := mem_image.mp ht
  exact A.apart i j e.symm

def Bip : Prop := ∃ f : A.V → Bool, ∀ ⦃x y⦄, (x,y) ∈ A.E → f x ≠ f y
def Hard (g k : ℕ) := Inner A.E A.X A.Y A.L g k
def Exact := A.Bip ∧ Forced A.E A.X A.Y A.L

abbrev Extra (m w : ℕ) := (Fin m ⊕ Fin m) ⊕ Fin w

def pad (m w : ℕ) : Core where
  V := A.V ⊕ Extra m w
  I := A.I ⊕ Fin m
  X := Sum.elim (fun i => inl (A.X i)) (fun j => inr (inl (inl j)))
  Y := Sum.elim (fun i => inl (A.Y i)) (fun j => inr (inl (inr j)))
  xi := by
    rintro (i|i) (j|j) h <;> simp at h ⊢
    exact A.xi h
    exact h
  yi := by
    rintro (i|i) (j|j) h <;> simp at h ⊢
    exact A.yi h
    exact h
  apart := by rintro (i|i) (j|j) <;> simp [A.apart]
  E := join A.E ∅ ∅
  L := A.L

theorem bip_pad {m w : ℕ} (b : A.Bip) : (A.pad m w).Bip := by
  obtain ⟨f,h⟩ := b
  refine ⟨Sum.elim f (fun _ => false),?_⟩
  rintro (i|i) (j|j) e
  · exact h (jl.mp e)
  · exact (notMem_empty _ (jc.mp e)).elim
  · exact (jn e).elim
  · exact (notMem_empty _ (jr.mp e)).elim

theorem hard_pad {m w g k : ℕ} (h : A.Hard g k) (i₀ : A.I) :
    (A.pad m w).Hard g k := by
  obtain ⟨p,hp,x,y⟩ := Bundle.lower A.E A.X A.Y h.2.1 i₀
  let z : A.V ⊕ Extra m w → ℕ :=
    Sum.elim p (Sum.elim (Sum.elim (fun _ => 0) (fun _ => A.L)) (fun _ => 0))
  let E : Edges (A.V ⊕ Extra m w) := join A.E ∅ ∅
  have f : Feasible E one z := by
    rintro (a|a) (b|b) e
    · exact hp (jl.mp e)
    · exact (notMem_empty _ (jc.mp e)).elim
    · exact (jn e).elim
    · exact (notMem_empty _ (jr.mp e)).elim
  refine ⟨clean_join h.1 (fun _ _ e => (notMem_empty _ e).elim),?_,?_⟩
  · rintro (i|i) (j|j) a walk <;>
      simpa [pad,z,x,y] using potential f walk
  intro H sub small
  change Edges (A.V ⊕ Extra m w) at H
  let D := restrict (left (Extra m w)) H A.E
  have sm : D.card < k := (restrict_card inl_injective).trans_lt small
  obtain ⟨i,j,path,far⟩ := h.2.2 D (filter_subset _ _) sm
  refine ⟨inl i,inl j,?_,?_⟩
  · exact walk_map path (left (Extra m w)) (fun _ _ e => jl.mpr e)
  intro a walk
  apply far a
  apply walk_map walk (Sum.elim id (fun _ => A.X i₀))
  rintro (u|u) (v|v) e <;> have he := sub e
  · exact mem_filter.mpr ⟨jl.mp he,e⟩
  · exact (notMem_empty _ (jc.mp he)).elim
  · exact (jn he).elim
  · exact (notMem_empty _ (jr.mp he)).elim

theorem resize {g k N D : ℕ} (h : A.Hard g k) (i₀ : A.I)
    (hd : A.d ≤ D) (hn : A.n + 2*D ≤ N) :
    ∃ B : Core, B.n = N ∧ B.d = D ∧ B.Hard g k ∧ (A.Bip → B.Bip) := by
  let m := D-A.d
  let w := N-(A.n+2*m)
  refine ⟨A.pad m w,?_,?_,A.hard_pad h i₀,A.bip_pad⟩
  · change Fintype.card (A.V ⊕ Extra m w) = N
    simp only [Extra,Fintype.card_sum,Fintype.card_fin]
    unfold w m; unfold n at *; omega
  · change Fintype.card (A.I ⊕ Fin m) = D
    rw [Fintype.card_sum,Fintype.card_fin]; unfold m; unfold d at *; omega
end Core

theorem root (N a : ℕ) (ha : 0 < a) :
    ∃ m : ℕ, m^a ≤ N ∧ N < (m+1)^a := by
  let P (u : ℕ) := u^a ≤ N
  have hz : P 0 := by simp [P,Nat.zero_pow ha]
  let m := Nat.findGreatest P N
  refine ⟨m,Nat.findGreatest_spec (P := P) (Nat.zero_le N) hz,?_⟩
  by_contra! no
  have hm : m+1 ≤ N := (Nat.le_pow ha).trans no
  exact (Nat.not_succ_le_self m) (Nat.le_findGreatest (P := P) hm no)

theorem room {D N : ℕ} (h : D^2 ≤ N) (hn : 16 ≤ N) : 4*D ≤ N := by
  by_cases big : 4 ≤ D
  · exact le_trans (by rw [sq]; exact Nat.mul_le_mul_right _ big) h
  omega

end VeryFaulty.Unit.Appendix

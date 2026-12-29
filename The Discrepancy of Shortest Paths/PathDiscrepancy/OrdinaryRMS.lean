import PathDiscrepancy.LeafRate
import PathDiscrepancy.LeafScores

namespace PathDiscrepancy.Leaves
open Finset Ordered Shortcuts Grid
variable {V R : Type*} [DecidableEq V] [Fintype V]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a : V → V → Prop} {w : V → V → R} {T : V → V → List V}
variable {k : ℕ}

theorem counts (Y : Finset V) :
    Function.Injective (port Y) ∧ Fintype.card V ≤ Fintype.card (keep Y) ∧
    Fintype.card (keep Y) ≤ 2 * Fintype.card V := by
  have inj : Function.Injective (port Y) := fun _ _ e =>
    congrArg (fun z : keep Y => z.val.1) e
  refine ⟨inj,Fintype.card_le_of_injective _ inj,?_⟩
  rw [Fintype.card_coe]
  simpa [Fintype.card_prod,mul_comm] using card_le_univ (keep Y)

def AllSigns (R V : Type*) [Field R] [LinearOrder R] [DecidableEq V] [Fintype V] (B : ℕ) :=
  ∃ (a : V → V → Prop) (w : V → V → R) (T : V → V → List V),
    System a w T ∧ (∀ x, ¬a x x) ∧
    ∀ c : V → Bool, Fintype.card V * (univ : Finset (V × V)).card^2 ≤
      B * (RMS.squares (univ : Finset (V × V)) (fun e => (T e.1 e.2).toFinset) univ c)^2

theorem transfer (sys : System a w T) (big : 512 ≤ k) (exp : 2^k ≤ Fintype.card V)
    (hard : RMS.Lower (univ : Finset (V × V)) univ
      (fun e => (T e.1 e.2).toFinset) (Fintype.card V) (rmsLoss k)) :
    ∃ Y : Finset V, AllSigns R (keep Y) (512*rmsLoss k) := by
  obtain ⟨_,Y,_,low⟩ := hard
  obtain ⟨b,d,Q,g,simple,bound⟩ := recover sys Y
  refine ⟨Y,b,d,Q,g,simple,fun c => ?_⟩
  obtain ⟨z,e⟩ := bound c
  obtain ⟨inj,_,cnt⟩ := counts Y
  obtain ⟨pos,small⟩ := room big
  have lb := low z
  rw [card_univ,Fintype.card_prod,← pow_two] at lb ⊢
  exact amortize pos (small.trans exp) cnt lb (energy inj Y c z e)

open PathDiscrepancy.Grid.Dyadic
universe u
theorem package {L X : Type u} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    [DecidableEq X] [Fintype X] {b : X → X → Prop} {d : X → X → L} {Q : X → X → List X}
    {m j : ℕ} (le : m ≤ j) (big : 512 ≤ j) (size : 2^j ≤ Fintype.card X)
    (sys : System b d Q) (hard : RMS.Lower (univ : Finset (X × X)) univ
      (fun e => (Q e.1 e.2).toFinset) (Fintype.card X) (rmsLoss j)) :
    ∃ (Z : Type u) (f : Fintype Z) (i : DecidableEq Z) (r : ℕ),
      letI := f
      letI := i
      m ≤ Fintype.card Z ∧ 512 ≤ r ∧ 2^r ≤ Fintype.card Z ∧ AllSigns L Z (512*rmsLoss r) := by
  obtain ⟨Y,good⟩ := transfer sys big size hard
  have count := size.trans (counts Y).2.1
  exact ⟨keep Y,inferInstance,inferInstance,j,le.trans
    ((Nat.lt_two_pow_self).le.trans count),big,count,good⟩

theorem all_pairs_ordinary {L : Type u} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (ext : RMS.LarsenSpectral.{0,0,_} L) (sam : Sampling L) (m : ℕ) :
    ∃ (V : Type u) (f : Fintype V) (d : DecidableEq V) (k : ℕ),
      letI := f
      letI := d
      m ≤ Fintype.card V ∧ 512 ≤ k ∧ 2^k ≤ Fintype.card V ∧ AllSigns L V (512*rmsLoss k) := by
  obtain ⟨k,hk,⟨s⟩⟩ := sam (max m 512)
  have big : 32 ≤ k := by omega
  obtain ⟨h,l,_,capEq,_,_,exp,factor,_⟩ := sample_data big s (le_refl (total k))
  have eq : h.L = 4*2^(k-2) := by
    rw [l,Grid.Dyadic.layers,show 4 = 2^2 by decide,← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ k)]
  have unit : 1 ≤ h.D := by rw [capEq]; have := (live big).2.1; omega
  obtain ⟨C,K,a,w,T,card,sys,hard⟩ := h.full_rms ext eq unit exp factor (by omega)
  have le : 2^k ≤ K.card := by rw [card]; exact (logs big).1.trans h.big
  rw [← Fintype.card_coe] at le hard
  have kbig : 512 ≤ k := by omega
  exact package (show m ≤ k by omega) kbig le sys hard

end PathDiscrepancy.Leaves

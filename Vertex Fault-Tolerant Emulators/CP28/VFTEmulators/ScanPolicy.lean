import VFTEmulators.ScanInduction
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

variable (b : ℕ) (c : PathCoins (N m p) d)
theorem allReady (big : 3*m+6 < b) (e : Sym2 (N m p)) :
    agree (pastState J b c e).2 (H J (picked J c) e) := by
  by_cases g : e ∈ input J p
  · exact ready J b c g big (history J b c big e)
  have z : block J e = 0 := Nat.eq_zero_of_not_pos fun l => g (mem_filter.mpr ⟨mem_univ _,l⟩)
  have a : front J p e = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro f h
    obtain ⟨v1,lt⟩ := (earlierMem J).mp h
    exact (mem_filter.mp v1).2.not_ge ((monotone J lt.le).trans_eq z)
  have y := history J b c big e
  rw [pastState,a] at y ⊢
  unfold H;rw [← y]
  change agree ∅ (mix (picked J c) ∅)
  have none (q : Coin (N m p)) : ¬ legs q ⊆ ∅ :=
    fun h => notMem_empty _ (h (legMax (rank J) q).choose_spec.1)
  intro i j _
  simp [mix,none]
def actualPredicate (e : Sym2 (N m p)) :=
  forces (input J p) (pastState J b c e).2 (undirected (W J)) 3 (2*3-1)
    (orientation e).1 (orientation e).2
def policy (e : Sym2 (N m p)) := chooseFaults (actualPredicate J b c e) (pref (block J e))
theorem faultEq (big : 3*m+6 < b) :
    policy J b c = chosen J (picked J c) := by
  funext e
  have eq : actualPredicate J b c e = predicate J (picked J c) e :=
    funext fun F => propext (sameTest J (allReady J b c big e) e F)
  rw [policy,eq];rfl
theorem actualSound (big : 3*m+6 < b) (e : Sym2 (N m p))
    (h : e ∈ (run J b c (queue J p)).1.toFinset) :
    actualPredicate J b c e (policy J b c e) := by
  rw [faultEq J b c big]
  rw [finalSpan J b c big] at h
  exact (sameTest J (allReady J b c big e) e _).mpr (sound J _ e h)

theorem sequenceEq (big : 3*m+6 < b) :
    (pastState J b c (last m p)).1 = hist J (picked J c) := by
  have sub := track J b c (front J p (last m p))
  have h1 := (firstPart J (last m p)).1.sublist sub
  have n1 := (show (pastState J b c (last m p)).1.Nodup from
    h1.imp fun l1 eq => l1.ne (congrArg _ eq))
  have n2 : (hist J (picked J c)).Nodup :=
    (List.mergeSort_perm ..).nodup_iff.mpr (nodup_toList _)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ g h => unique J (le_antisymm g h))
    (h1.imp fun l1 => l1.le) (ordered J _)
  apply (List.perm_ext_iff_of_nodup n1 n2).mpr
  intro i
  rw [← List.mem_toFinset,← List.mem_toFinset,history J b c big,before]

end
end VFTEmulators.Gadget

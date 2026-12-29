import VFTEmulators.ScanTransport
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def staticStep (l : List (Sym2 (N m p))) (e : Sym2 (N m p)) :=
  if decision J R e l.toFinset then l ++ [e] else l
def replay (l : List (Sym2 (N m p))) := l.foldl (staticStep J R) []
variable (b : ℕ) (c : PathCoins (N m p) d)
theorem replayEq (big : 3*m+6 < b) (r : Sym2 (N m p) → ℕ) (l : List (Sym2 (N m p)))
    (ord : l.Pairwise fun e g => r e < r g) (valid : l.toFinset ⊆ input J p) :
    (run J b c l).1 = replay J (draws r c) l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    have ord1 := (List.pairwise_append.mp ord).1
    have sub : l.toFinset ⊆ input J p := fun _ g =>
      valid (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp g)))
    have a := reconstruct J b c big r l ord1 sub
    have test : Gate J (run J b c l).2 e ↔ decision J (draws r c) e (run J b c l).1.toFinset :=
      exists_congr (sameTest J a e)
    rw [evolve,replay,List.foldl_append,List.foldl_cons,List.foldl_nil,staticStep]
    unfold replay at ih
    rw [← ih ord1 sub,test]
    split <;> rfl
theorem literal (big : 3*m+6 < b) :
    let l := schedule (input J p) (W J)
    let A := draws (fun e => l.idxOf e) c
    (∀ q : List (Sym2 (N m p)), List.IsPrefix q l →
      (run J b c q).1 = replay J A q ∧
      agree (run J b c q).2 (mix A (replay J A q).toFinset)) ∧
    agree (algorithm2 (input J p) (W J) 3 3 b d c) (mix A (replay J A l).toFinset) := by
  intro l A
  obtain ⟨_,nd,valid⟩ := VFTEmulators.ordered (input J p) (W J)
  have full (q : List (Sym2 (N m p))) (pr : List.IsPrefix q l) :
      (run J b c q).1 = replay J A q ∧
      agree (run J b c q).2 (mix A (replay J A q).toFinset) := by
    have sub : q.toFinset ⊆ input J p := fun i h =>
      (valid i).mp (pr.subset (List.mem_toFinset.mp h))
    have ord := (idxIncreasing nd).sublist pr.sublist
    have eq := replayEq J b c big _ q ord sub
    exact ⟨eq,by rw [← show (run J b c q).1 = replay J A q from eq]
                 exact reconstruct J b c big _ q ord sub⟩
  exact ⟨full,(full l (List.prefix_refl _)).2⟩
theorem fixedQueue (big : 3*m+6 < b) :
    (replay J (draws (rank J) c) (queue J p)).toFinset = span J (picked J c) := by
  rw [← replayEq J b c big _ _ (seqOrder J) (queueInitial J).2.1,finalSpan J b c big]

end
end VFTEmulators.Gadget

import VFTEmulators.ScanLinks
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

variable (b : ℕ) (c : PathCoins (N m p) d)
def update := VFTEmulators.step (input J p) (undirected (W J)) 3 (2*3-1) (paths b 3 d c)
def run (l : List (Sym2 (N m p))) := l.foldl (update J b c) ([],∅)
def Gate (h : Graph (N m p)) (e : Sym2 (N m p)) :=
  ∃ F, forces (input J p) h (undirected (W J)) 3 (2*3-1) (orientation e).1 (orientation e).2 F
theorem evolve (l : List (Sym2 (N m p))) (e : Sym2 (N m p)) :
    run J b c (l ++ [e]) =
      if Gate J (run J b c l).2 e then
        ((run J b c l).1 ++ [e],insert e (run J b c l).2 ∪ bonus c b ((run J b c l).1 ++ [e]) e)
      else run J b c l := by
  rw [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
  unfold run update VFTEmulators.step Gate paths bonus
  simp only [orient_eq]
  split <;> simp_all

theorem track (l : List (Sym2 (N m p))) : (run J b c l).1.Sublist l := by
  induction l using List.reverseRecOn with
  | nil => exact .refl _
  | append_singleton l e ih =>
    rw [evolve]
    split
    · exact ih.append_right _
    exact ih.trans (List.sublist_append_left ..)

theorem reconstruct (big : 3*m+6 < b) (r : Sym2 (N m p) → ℕ) (l : List (Sym2 (N m p)))
    (ordered : l.Pairwise fun e g => r e < r g) (valid : l.toFinset ⊆ input J p) :
    agree (run J b c l).2 (mix (draws r c) (run J b c l).1.toFinset) := by
  induction l using List.reverseRecOn with
  | nil =>
    intro i j _
    change s(i,j) ∈ (∅ : Graph _) ↔ s(i,j) ∈ mix _ ∅
    have z (q : Coin (N m p)) : ¬ legs q ⊆ ∅ := fun h =>
      notMem_empty _ (h (legMax r q).choose_spec.1)
    simp [mix,z]
  | append_singleton l e ih =>
    have nd : (l ++ [e]).Nodup := ordered.imp fun g eq => g.ne (congrArg r eq)
    obtain ⟨ord,_,lt⟩ := List.pairwise_append.mp ordered
    have tr := (track J b c l).append_right [e]
    have ok : ((run J b c l).1 ++ [e]).toFinset ⊆ input J p :=
      fun _ g => valid (List.mem_toFinset.mpr (tr.subset (List.mem_toFinset.mp g)))
    have old := ih ord (fun _ g => valid (List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_toFinset.mp g))))
    rw [evolve]
    split
    · exact increment c r _ e _ _ (fun i j g => simple J i j (ok g)) (by simp)
        (fun _ g => lt _ ((track J b c l).subset (List.mem_toFinset.mp g)) _ (by simp))
        (oneBucket J big _ (nd.sublist tr) ok) old
    exact old

end
end VFTEmulators.Gadget

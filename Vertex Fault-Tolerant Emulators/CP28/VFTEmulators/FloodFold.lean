import VFTEmulators.FloodBlocks
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin mix draws agree bonus legs)
theorem degree (o : Room c) (h : List (Sym2 (Node c))) (nd : h.Nodup)
    (sub : h.toFinset ⊆ input c) (b : Node c) : (incidentList h b).length ≤ 2*c.d := by
  rw [← List.toFinset_card_of_nodup (show (incidentList h b).Nodup from nd.filter _)]
  refine le_trans (b := ((near b).image (fun a1 => s(b,a1))).card) (card_le_card ?_)
    (card_image_le.trans (degrees o b))
  intro e
  induction e using Sym2.ind with
  | _ i j =>
    intro hg
    obtain ⟨g,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hg)
    have pos := (mem i j).mp (sub (List.mem_toFinset.mpr g))
    rcases Sym2.mem_iff.mp (of_decide_eq_true hb) with rfl|rfl
    · exact mem_image.mpr ⟨j,nearMem pos,rfl⟩
    exact mem_image.mpr ⟨i,nearMem (by rw [flip];exact pos),Sym2.eq_swap⟩
theorem oneBucket (o : Room c) (h : List (Sym2 (Node c))) (nd : h.Nodup)
    (sub : h.toFinset ⊆ input c) (l : List (Node c)) : localAt (96*c.d) h l := by
  have big : 2*c.d < 96*c.d := by have := posD o;omega
  have all (i : Node c) (e : Sym2 (Node c)) : bucket (96*c.d) h i e = 0 :=
    Nat.div_eq_of_lt (lt_of_le_of_lt (List.idxOf_le_length.trans (degree o h nd sub i)) big)
  intro l r i j k _
  rw [all,all]
variable (tape : PathCoins (Node c) c.d)
def update := VFTEmulators.step (input c) (undirected W) ff (2*3-1) (paths (96*c.d) 3 c.d tape)
def run (l : List (Sym2 (Node c))) := l.foldl (update tape) ([],∅)
def Gate (h : Graph (Node c)) (e : Sym2 (Node c)) :=
  ∃ F, forces (input c) h (undirected W) ff (2*3-1) (orientation e).1 (orientation e).2 F
theorem evolve (l : List (Sym2 (Node c))) (e : Sym2 (Node c)) :
    run tape (l ++ [e]) =
      if Gate (run tape l).2 e then
        ((run tape l).1 ++ [e],insert e (run tape l).2 ∪ bonus tape (96*c.d) ((run tape l).1 ++ [e]) e)
      else run tape l := by
  rw [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
  unfold run update VFTEmulators.step Gate paths bonus
  simp only [orient_eq]
  split <;> simp_all

theorem track (l : List (Sym2 (Node c))) : (run tape l).1.Sublist l := by
  induction l using List.reverseRecOn with
  | nil => exact .refl _
  | append_singleton l e ih =>
    rw [evolve]
    split
    · exact ih.append_right _
    exact ih.trans (List.sublist_append_left ..)

theorem reconstruct (big : Room c) (r : Sym2 (Node c) → ℕ) (l : List (Sym2 (Node c)))
    (ordered : l.Pairwise fun e g => r e < r g) (valid : l.toFinset ⊆ input c) :
    agree (run tape l).2 (mix (draws r tape) (run tape l).1.toFinset) := by
  induction l using List.reverseRecOn with
  | nil =>
    intro i j _
    change s(i,j) ∈ (∅ : Graph _) ↔ s(i,j) ∈ mix _ ∅
    have z (q : Coin (Node c)) : ¬ legs q ⊆ ∅ := fun h =>
      notMem_empty _ (h (Gadget.legMax r q).choose_spec.1)
    simp [mix,z]
  | append_singleton l e ih =>
    have nd : (l ++ [e]).Nodup := ordered.imp fun g eq => g.ne (congrArg r eq)
    obtain ⟨ord,_,lt⟩ := List.pairwise_append.mp ordered
    have tr := (track tape l).append_right [e]
    have ok : ((run tape l).1 ++ [e]).toFinset ⊆ input c :=
      fun _ g => valid (List.mem_toFinset.mpr (tr.subset (List.mem_toFinset.mp g)))
    have old := ih ord (fun _ g => valid (List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_toFinset.mp g))))
    rw [evolve]
    split
    · exact Gadget.increment (b := 96*c.d) tape r _ e _ _ (fun i j g => simple i j (ok g)) (by simp)
        (fun _ g => lt _ ((track tape l).subset (List.mem_toFinset.mp g)) _ (by simp))
        (oneBucket big _ (nd.sublist tr) ok) old
    exact old

end
end VFTEmulators.Overflow

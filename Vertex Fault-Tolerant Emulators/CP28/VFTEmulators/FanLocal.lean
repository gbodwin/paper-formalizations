import VFTEmulators.FanCharge
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

def live (m p : ℕ) : Finset (N m p) :=
  univ.image x ∪ univ.image a ∪ univ.image y ∪ {u,v,w,z,r,t}
theorem liveSize : (live m p).card ≤ 3*m+6 := by
  have g : ({u,v,w,z,r,t} : Finset (N m p)).card = 6 := by simp
  unfold live
  apply (card_union_le ..).trans
  rw [g]
  apply Nat.add_le_add_right
  apply (card_union_le ..).trans
  apply le_trans (Nat.add_le_add (card_union_le ..) card_image_le)
  apply le_trans (Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) le_rfl)
  simp;omega
theorem degree (h : List (Sym2 (N m p))) (nd : h.Nodup) (sub : h.toFinset ⊆ input J p)
    (b : N m p) : (incidentList h b).length ≤ 3*m+6 := by
  rw [← List.toFinset_card_of_nodup (show (incidentList h b).Nodup from nd.filter _)]
  refine le_trans (b := ((live m p).image (fun c => s(b,c))).card) (card_le_card ?_)
    (card_image_le.trans liveSize)
  intro e
  induction e using Sym2.ind with
  | _ i j =>
    intro hg
    obtain ⟨g,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hg)
    have pos := (mem J i j).mp (sub (List.mem_toFinset.mpr g))
    rcases Sym2.mem_iff.mp (of_decide_eq_true hb) with rfl|rfl
    · refine mem_image.mpr ⟨j,?_,rfl⟩
      cases j <;> simp [live] ; cases b <;> exact lt_irrefl 0 pos
    refine mem_image.mpr ⟨i,?_,Sym2.eq_swap⟩
    cases i <;> simp [live] ; cases b <;> exact lt_irrefl 0 pos

def hist := (prior J R (last m p)).toList.mergeSort fun a b => decide (rank J a ≤ rank J b)
theorem before : (hist J R).toFinset = prior J R (last m p) := by
  ext e;rw [List.mem_toFinset,hist,(List.mergeSort_perm ..).mem_iff,mem_toList]
theorem ordered : (hist J R).Pairwise (fun a b => rank J a ≤ rank J b) := by
  simpa only [decide_eq_true_eq,hist] using List.pairwise_mergeSort
    (le := fun a b : Sym2 (N m p) => decide (rank J a ≤ rank J b))
    (by simp;exact fun _ _ _ => le_trans) (by simp;exact fun _ _ => le_total ..)
    (prior J R (last m p)).toList
theorem oneBucket {b : ℕ} (big : 3*m+6 < b) (h : List (Sym2 (N m p))) (nd : h.Nodup)
    (sub : h.toFinset ⊆ input J p) (l : List (N m p)) : localAt b h l := by
  have all (i : N m p) (e : Sym2 (N m p)) : bucket b h i e = 0 :=
    Nat.div_eq_of_lt (lt_of_le_of_lt (List.idxOf_le_length.trans (degree J h nd sub i)) big)
  intro l r i j k _
  rw [all,all]
theorem localHist {b : ℕ} (big : 3*m+6 < b) (l : List (N m p)) : localAt b (hist J R) l := by
  refine oneBucket J big _ ((List.mergeSort_perm ..).nodup_iff.mpr (nodup_toList _)) ?_ l
  change (hist J R).toFinset ⊆ _
  rw [before]
  exact fun e g => ((rule J R e).mp ((prior_mem J R).mp g).1).1

end
end VFTEmulators.Gadget

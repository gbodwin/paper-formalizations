import Spanning.Perms

namespace Spanning.Scan
open Color Multi Finset
variable {n j l : ℕ} {G : Graph (Vertex n)} {o : Rows n} {w : Vertex n → ℕ}

def Shuffled (G : Graph (Vertex n)) (o : Rows n) :=
  ∀ v, (o v).Perm (nb G v).toList

theorem shuffled {b : ℕ} {ordersAt : Axis G b → Rows n} (h : ordersAt ∈ orders G b)
    (i : Axis G b) (low : ¬volume G ≤ n*(ellAt G b i)^2) : Shuffled G (ordersAt i) := by
  intro v
  have a := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp h i) v
  rw [sequenceAt,ite_eq_right low] at a
  exact List.perm_of_mem_permutations (List.mem_toFinset.mp a)

def noPrefix (o : Rows n) (l j : ℕ) (v : Vertex n) :=
  omitAll (range l) (excluded l j) ((o v).take l).toFinset

def late (o : Rows n) (l j : ℕ) :=
  (univ.filter (fun v => l ≤ (o v).length)).biUnion (noPrefix o l j)

theorem no_prefix_tail (perm : Shuffled G o) (lp : 0 < l) (jp : 0 < j)
    (v : Vertex n) (len : l ≤ (o v).length) :
    2^j * (noPrefix o l j v).card ≤ (colors n l).card := by
  have nd : ((o v).take l).Nodup := ((perm v).nodup_iff.mpr (nodup_toList _)).take
  have a : ((o v).take l).toFinset.card = l := by
    rw [List.toFinset_card_of_nodup nd,List.length_take,min_eq_left len]
  have b := card_le_univ ((o v).take l).toFinset
  rw [a] at b
  have u := power_bound lp jp (Nat.mul_le_mul_left l (by omega : j ≤ 2*j))
  rw [noPrefix,count,a,excluded,card_range,card_range,← Nat.mul_assoc]
  apply (Nat.mul_le_mul_right _ u).trans
  rw [← pow_add,Nat.add_sub_of_le b]
  simp [colors,words,Vertex]

theorem late_tail (perm : Shuffled G o) (lp : 0 < l) (jp : 0 < j) :
    2^j*(late o l j).card ≤ n*(colors n l).card := by
  unfold late
  apply (finite_union _ _ (fun i hi => no_prefix_tail perm lp jp i (mem_filter.mp hi).2)).trans
  apply Nat.mul_le_mul_right
  simpa [Vertex] using card_le_univ (univ.filter (fun v => l ≤ (o v).length))

theorem has_center (hw : w ∈ colors n l) (ok : w ∉ late o l j)
    {v : Vertex n} (len : l ≤ (o v).length) :
    ∃ u ∈ (o v).take l, w u ∉ excluded l j := by
  by_contra! bad
  apply ok
  refine mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,len⟩,Fintype.mem_piFinset.mpr ?_⟩
  intro u
  split
  · exact bad u (List.mem_toFinset.mp (by assumption))
  · exact Fintype.mem_piFinset.mp hw u

end Spanning.Scan

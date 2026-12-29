import ReachabilityPreservers.LayerMatrix
namespace ReachabilityPreservers.Network.Layer
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ}

def cols (n g q d : ℕ) := q*(d*n^2)+q+g
def tags (n a q d : ℕ) := 1+q+q*a+q*((d+1)*n)+q*((d+1)*n)
def sizeBound (n g q d : ℕ) :=
  cols n g q d + tags n g q d + (2*q+2*(n+1)+(d+1)+g+1)

def ceiling (G Q : Graph V) (d : ℕ) :=
  sizeBound (Fintype.card V) G.card Q.card d

theorem sizes (G Q : Graph V) (d : ℕ) :
    Fintype.card (Column G Q d) ≤ cols (Fintype.card V) G.card Q.card d ∧
    (labels G Q d).length = tags (Fintype.card V) (arcs G).card Q.card d := by
  have e (R : Graph V) := (MDGC.Sep.listing R).2.2
  constructor
  · rw [Fintype.card_coe,← keyset]
    apply (List.toFinset_card_le _).trans
    simp [keys,MDGC.prod_size,e,cols,sq,add_assoc]
  simp [labels,MDGC.prod_size,e,layers,tags,add_assoc,add_comm,add_left_comm]

theorem depth_bound (n : ℕ) : Density.depth n ≤ n+1 := by
  have e : Search.tuning n ∈ (range (n+1)).filter (fun i => n^4 ≤ i^7) := min'_mem _ _
  have h := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp e).1)
  apply Nat.succ_le_succ
  by_cases p : n=0
  · simp [p]
  have b := Nat.div_le_div_right (c := n) (Nat.pow_le_pow_left h 2)
  simpa only [sq,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero p)] using b

omit [LinearOrder V] [Fintype V] in
theorem bounded_sum {ι : Type*} (s : Finset ι) (a : ι → ℤ) (k : ∀ i, (a i).natAbs ≤ 1) :
    (∑ i ∈ s, a i).natAbs ≤ s.card := by
  apply (Int.natAbs_sum_le _ _).trans
  simpa using (sum_le_sum (s := s) (fun i _ => k i))

variable (j : Column G Q d)

theorem atom_bound (i : Var V) : (unit i j).natAbs ≤ 1 := by
  unfold unit;split <;> simp

theorem arc_bound (p : Edge V) (i) (e) : (useArc p i e j).natAbs ≤ 1 := by
  unfold useArc;split
  · exact atom_bound j _
  simp

theorem move_bound (k : Node V) : (conservation k j).natAbs ≤ 2*(Fintype.card V+1) := by
  have a : (arrive k.1 k.2.1 k.2.2 j).natAbs ≤ Fintype.card V+1 := by
    unfold arrive;split
    · split
      · exact (atom_bound j _).trans (by omega)
      simp
    exact (bounded_sum _ _ (fun _ => arc_bound j _ _ _)).trans (by simp)
  have b : (depart k.1 k.2.1 k.2.2 j).natAbs ≤ Fintype.card V+1 := by
    unfold depart;split
    · split
      · exact (atom_bound j _).trans (by omega)
      simp
    exact (bounded_sum _ _ (fun _ => arc_bound j _ _ _)).trans (by simp)
  rw [conservation,sub_eq_add_neg]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_neg];omega

theorem tag_bound (t : Tag V) : (linear t j).natAbs ≤ ceiling G Q d := by
  unfold ceiling sizeBound
  cases t with
  | half =>
    simp only [linear,Int.natAbs_mul]
    exact (Nat.mul_le_mul_left 2 (bounded_sum _ _ (fun _ => atom_bound j _))).trans (by omega)
  | unit p => rw [linear,Int.natAbs_neg]; exact (atom_bound j _).trans (by omega)
  | cost k =>
    simp only [linear,sub_eq_add_neg]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_neg]
    apply (Nat.add_le_add (atom_bound j _) (bounded_sum _ _ fun _ => arc_bound j _ _ _)).trans
    rw [card_range];omega
  | supply k => exact (move_bound j k).trans (by omega)
  | demand k => rw [linear,Int.natAbs_neg]; exact (move_bound j k).trans (by omega)

theorem dimensions (G Q : Graph V) (d : ℕ) :
    Fintype.card (Column G Q d) ≤ ceiling G Q d ∧
    Fintype.card (Index G Q d) ≤ ceiling G Q d ∧
    (matrix G Q d).fits (ceiling G Q d) := by
  obtain ⟨a,b⟩ := sizes G Q d
  refine ⟨a.trans (by unfold ceiling sizeBound;omega),?_,by unfold ceiling sizeBound;omega,?_,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin,b]
    have := Nat.mul_le_mul_left Q.card (card_le_card (filter_subset (fun e => e.1 ≠ e.2) G))
    unfold ceiling sizeBound tags arcs
    omega
  · rintro (i|k) y
    · exact (atom_bound y i.val).trans (by unfold ceiling sizeBound;omega)
    exact tag_bound y _
  · rintro (i|k)
    · change (0:ℤ).natAbs ≤ _
      simp
    change (shift Q ((labels G Q d).get k)).natAbs ≤ _
    unfold ceiling sizeBound
    cases (labels G Q d).get k <;> simp [shift] <;> omega
  intro y
  exact (bounded_sum G _ (fun e => atom_bound y (.cap e))).trans (by unfold ceiling sizeBound;omega)
end ReachabilityPreservers.Network.Layer

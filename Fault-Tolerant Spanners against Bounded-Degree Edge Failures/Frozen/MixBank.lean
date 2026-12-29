prelude
import DenseLaw
namespace LocalGraph
open JointCover Fabric Grid
variable {n b k D : Nat} {f : State n}

def pivot (h : Rich f b k) (x y : V n) (i : Fin k) :=
  (common f x y)[i.val]'(Nat.lt_of_lt_of_le i.isLt (h.mix x y))

theorem neighbor (h : Rich f b k) (x y : V n) (i : Fin k) :
    pivot h x y i ∈ adj f x ∧ pivot h x y i ∈ adj f y :=
  (shared f x y _).mp (List.getElem_mem _)

theorem distinct (h : Rich f b k) (x y : V n) :
    ((vs k).map (pivot h x y)).Nodup := by
  apply uniqMap (nd k)
  intro i j he
  have hu : (common f x y).Nodup := (rest_nd x y).filter _
  have hi := Pad.index hu (Nat.lt_of_lt_of_le i.isLt (h.mix x y))
  have hj := Pad.index hu (Nat.lt_of_lt_of_le j.isLt (h.mix x y))
  exact Fin.ext (hi.symm.trans ((congrArg (common f x y).idxOf he).trans hj))

theorem receipts (h : Rich f b k) (z : V n) :
    mass (vs n) (fun y => mass (adj f y) (hit z)) ≤ 16*b*k+k := by
  have bound : mass (vs n) (fun y => mass (adj f y) (hit z)) ≤
      Sample.count (vs n) (fun y => y ∈ adj f z) := by
    apply mono
    intro y _
    by_cases hz : z ∈ adj f y
    · rw [Sample.yes (sym hz)]
      exact oneHit ((row_nd y).filter _) z
    · rw [Host.no_hit hz]; exact Nat.zero_le _
  apply Nat.le_trans bound
  have aux : Sample.count (vs n) (fun y => y ∈ adj f z) = (adj f z).length := by
    let sub := (vs n).filter fun y => decide (y ∈ adj f z)
    have hi : sub.length ≤ (adj f z).length :=
      List.Nodup.length_le_of_subset (show sub.Nodup from (nd n).filter _) fun _ he =>
        of_decide_eq_true (List.mem_filter.mp he).2
    have hl := Sample.occurrences (xs := adj f z) ((row_nd z).filter _) (ys := vs n) (fun _ _ => mem _)
    apply Nat.le_antisymm _ hl
    apply Nat.le_trans _ hi
    unfold sub
    rw [← Nat.mul_one (List.filter _ _).length,← mconst,Moving.portion]
    apply Nat.le_of_eq
    apply Host.list_congr
    intro y _
    by_cases hy : y ∈ adj f z <;> simp [hy]
  rw [aux]; exact h.few z

theorem count_key (z : V n) (e : E n) :
    mass (vs n) (fun x => hit e (key x z)) ≤ hit e.1 z + hit e.2 z := by
  obtain ⟨a,c⟩ := e
  have h0 : mass (vs n) (fun x => hit (a,c) (key x z)) ≤
      mass (vs n) (fun x => hit c x * hit a z + hit a x * hit c z) := by
    apply mono
    intro x _
    rcases orient x z with h|h <;> simp only [h,hit,Prod.mk.injEq] <;>
      split <;> simp_all
  apply Nat.le_trans h0
  rw [mplus,mscale,mscale]
  exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right _ (oneHit (nd _) c)) (by simp))
    (Nat.le_trans (Nat.mul_le_mul_right _ (oneHit (nd _) a)) (by simp))

theorem arm {P : V n → V n → Fin k → V n} (h : Rich f b k)
    (hu : ∀ x y, ((vs k).map (P x y)).Nodup)
    (hv : ∀ x y i, P x y i ∈ adj f y) (e : E n) :
    mass (vs n) (fun x => mass (vs n) (fun y =>
      mass (vs k) (fun i => hit e (key x (P x y i))))) ≤ (16*b*k+k)+(16*b*k+k) := by
  apply Nat.le_trans (m := mass (vs n) (fun x =>
    mass (vs n) (fun y => mass (adj f y) (fun z => hit e (key x z)))))
  · apply mono
    intro x _
    apply mono
    intro y _
    have hs : ∀ z ∈ (vs k).map (P x y), z ∈ adj f y := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      exact hv x y i
    simpa only [mapMass,Nat.mul_one] using
      charge hs (oneHit (hu x y)) (fun z => hit e (key x z))
  rw [swapMass (vs n) (vs n) (fun x y => mass (adj f y) (fun z => hit e (key x z)))]
  have h' (y : V n) : mass (vs n) (fun x => mass (adj f y) (fun z => hit e (key x z))) ≤
      mass (adj f y) (hit e.1) + mass (adj f y) (hit e.2) := by
    rw [swapMass (vs n) (adj f y) (fun x z => hit e (key x z)),← mplus]
    exact mono fun z _ => count_key z e
  apply Nat.le_trans (mono fun y _ => h' y)
  rw [mplus]; exact Nat.add_le_add (receipts h _) (receipts h _)

abbrev Ticket (n k : Nat) := V n × Fin k
def tickets (n k : Nat) := (vs n).flatMap fun y => (vs k).map (Prod.mk y)

theorem ticket_count (n k : Nat) : (tickets n k).length = n*k := by
  rw [tickets,List.length_flatMap]
  simpa [mass] using mconst (vs n) k

def half (h : Rich f b k) (x : V n) (i : Ticket n k) :=
  let z := pivot h x i.1 i.2
  [key x z,key i.1 z]

theorem link (x z : V n) : Trail id x z [key x z] := by
  rcases orient x z with e|e
  · rw [e]; exact Trail.step (ends := id) (x,z)
  · rw [e]; exact .flip (Trail.step (ends := id) (z,x))

theorem reach (h : Rich f b k) (x : V n) (i : Ticket n k) :
    Connects id (graph f) 2 (x,i.1) (half h x i) := by
  let z := pivot h x i.1 i.2
  obtain ⟨a,b⟩ := neighbor h x i.1 i.2
  refine ⟨.join (link x z) (.flip (link i.1 z)),Nat.le_refl _,?_⟩
  intro e he
  simp only [half,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  · exact exists_edge a
  · exact exists_edge b

theorem bank (h : Rich f b k) (e : E n) :
    mass (vs n) (fun x => mass (tickets n k) (fun i => mass (half h x i) (hit e))) ≤
      4*(16*b*k+k) := by
  have h₁ := arm h (distinct h) (fun x y i => (neighbor h x y i).2) e
  have h₂ := arm (P := fun x y i => pivot h y x i) h (fun x y => distinct h y x)
    (fun x y i => (neighbor h y x i).1) e
  rw [swapMass (vs n) (vs n) (fun x y =>
    mass (vs k) (fun i => hit e (key x (pivot h y x i))))] at h₂
  simp only [tickets,mjoin,mapMass,half,mcons,mnil,Nat.add_zero,mplus]
  exact Nat.le_trans (Nat.add_le_add h₁ h₂) (by omega)
end LocalGraph

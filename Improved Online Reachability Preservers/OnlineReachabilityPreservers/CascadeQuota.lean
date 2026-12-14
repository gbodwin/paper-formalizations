import OnlineReachabilityPreservers.SharedBinsOverlap
import OnlineReachabilityPreservers.FrozenOverlongPartitions

/-! A length-only test for full exclusion. Choose one common partition
of the vertices before splitting high degrees. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cascade
open Finset SharedBins
variable {n p M q k : ℕ}

def Result (n p k M : ℕ) : Prop :=
  ∃ v ≤ n, ∃ t ≤ p, ∃ out : Fin t → List (Fin v),
    (∀ i, (out i).Nodup) ∧ BridgeFree (SourceAudit.BeforeIn out) k ∧
    M ≤ 104*mass out ∧ mass out ≤ M ∧ frozenListCaps n p M out

def capped {I : Type*} (rows : I → List (Fin n)) (S : Finset I) (D : ℕ) :=
  ∑ i ∈ S, min D (rows i).length

theorem quota {I : Type*} [LinearOrder I] [Fintype I] (rows : I → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (SourceAudit.BeforeIn rows) k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : 8*p < M)
    (pos : 0 < q) (room : 2*(Fintype.card I*q) ≤ p)
    (share : 4*M ≤ 9*capped rows univ (q*(4*M/p)))
    (upper : (∑ i, (rows i).length) ≤ M) : Result n p k M := by
  let L := 4*M/p
  have width : 30 ≤ L := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  let X (i : I) := (rows i).toFinset
  obtain ⟨f,Y,sub,_,cap,pay⟩ := SharedBins.quota X univ pos width
  let cut i := (rows i).filter fun v => decide (v ∈ Y i)
  have part (i) : (cut i).Sublist (rows i) := List.filter_sublist
  have nd (i) : (cut i).Nodup := (part i).nodup (ss i)
  have valid : localOrderAdmissible false k cut :=
    free.split_list_vertices_any id (fun {i _ _} s => listBefore_of_sublist (ss i) (part i) s)
  have eq (i) : (cut i).toFinset = Y i := by
    ext x
    simp only [cut,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨List.mem_toFinset.mp (sub i m),m⟩⟩
  let pieces := partitionListPaths cut f
  have simple (j) : (pieces j).Nodup := List.filter_sublist.nodup (nd (ofLex j).1)
  have lengths (j) : (pieces j).length ≤ L := by
    let i := (ofLex j).1
    let b := (ofLex j).2
    have same : (pieces j).toFinset = (Y i).filter fun v => f v = b := by
      rw [← eq]
      ext v
      simp [pieces,partitionListPaths,i,b]
    rw [← List.toFinset_card_of_nodup (simple j),same]
    exact cap i b
  have total : (∑ j, (pieces j).length) = ∑ i, (Y i).card := by
    rw [partitionListPaths_mass cut f nd]
    exact sum_congr rfl fun i _ => by rw [← eq,List.toFinset_card_of_nodup (nd i)]
  have fit : 2*Fintype.card (I ×ₗ Fin q) ≤ p := by
    simpa only [Fintype.card_lex,Fintype.card_prod,Fintype.card_fin] using room
  have paid : 2*M ≤ 5*(∑ j, (pieces j).length) := by
    have h : score X univ (q*L) = capped rows univ (q*L) := by
      unfold score capped X
      exact sum_congr rfl fun i _ => by rw [List.toFinset_card_of_nodup (ss i)]
    rw [h] at pay
    rw [total]
    unfold L at pay
    omega
  have le : (∑ j, (pieces j).length) ≤ M := by
    rw [partitionListPaths_mass cut f nd]
    exact (sum_le_sum fun i _ => (part i).length_le).trans upper
  obtain ⟨v,hv,t,ht,out,h1,h2,h3,h4,h5⟩ :=
    regularization_list_frozen_of_length_capped_half_path_budget pieces simple
      (partitionListPaths_admissible cut f nd valid) (by simp) hn hp dense (by omega)
      fit lengths le paid
  exact ⟨v,hv,t,ht,out,h1,h2,h3.trans (Nat.mul_le_mul_right _ (by decide)),h4,h5⟩

end OnlineReachabilityPreservers.Cascade

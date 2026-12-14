import OnlineReachabilityPreservers.CragCore

/-! Half-six output-average cleaning unless every large linear repair
has a robust core of globally maximal common successors with returns. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crag
open Finset Detour LastArc HalfCrossing NarrowBudget AllCrossings
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Fin p → List (Fin n)}
  {i j a b c d e : Fin p} {x y z t v m : Fin n}
open Comparison RowBand IncidenceSample
variable {original mid : Family n p} {r h g : ℕ}

def Repair (original src : Family n p) :=
  (∀ i, (src i).Sublist (original i)) ∧ Unique src ∧ mass original ≤ 2*mass src

def cost (r h g : ℕ) := max 2 (2*(factor r h g * budget))*RowBand.loss 6 1

theorem exists_repair (ss : ∀ i, (original i).Nodup)
    (free : HalfBridgeFree (Before original) 6) : ∃ src, Repair original src := by
  obtain ⟨u,sub,one,_,_,share⟩ := prune_ordered_indices ss (by decide : 3 ≤ 6) free
  exact ⟨u,sub,one,by unfold mass; exact_mod_cast share⟩

theorem indexed (ss : ∀ i, (original i).Nodup) (free : HalfBridgeFree (Before original) 6)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass original)
    (pr : 0 < r) (ph : 0 < h) (pg : 0 < g)
    (repair : Repair original src) (few : ¬ Core src r h g) :
    Clean n p 6 (mass original) (Crag.cost r h g) := by
  have nd i := (repair.1 i).nodup (ss i)
  have ok := localOrderAdmissible_of_sublist (half := true) ss repair.1 free
  have large := repair.2.2
  obtain ⟨keep,sub,pay,ind⟩ := extract nd pr ph pg few
  have flat : Flat n p 6 (mass original) (2*(factor r h g*budget)) := by
    obtain ⟨v,hv,q,hq,l,ps,pl,low,witness⟩ :=
      lift_mass nd ok repair.2.1 sub ind hn hp (Nat.pos_of_mul_pos_left (pos.trans_le large)) pay
    refine ⟨v,hv,q,hq,l,ps,pl,?_,witness⟩
    rw [mul_assoc 2]
    exact large.trans (Nat.mul_le_mul_left _ low)
  by_cases long : p ≤ mass original
  · exact flat.clean long pos (by decide) (by decide)
  have price : 0 < Crag.cost r h g := by
    have := RowBand.loss_pos 6 1
    unfold Crag.cost factor budget
    positivity
  have pay : mass original ≤ Crag.cost r h g * max n p :=
    (show mass original ≤ max n p by omega).trans (Nat.le_mul_of_pos_left _ price)
  obtain ⟨v,hv,l,hl,out,nd,allowed,low,high,caps⟩ := Cascade.linear (k:=6) hn hp pos price pay
  exact ⟨v,hv,l,hl,out,nd,allowed.halfFree,low,high,caps⟩

theorem necessary (ss : ∀ i, (original i).Nodup) (free : HalfBridgeFree (Before original) 6)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < mass original)
    (pr : 0 < r) (ph : 0 < h) (pg : 0 < g)
    (bad : ¬ Clean n p 6 (mass original) (Crag.cost r h g)) :
    (∃ src, Repair original src) ∧ ∀ src, Repair original src → Core src r h g :=
  ⟨exists_repair ss free,fun _ repair => Classical.byContradiction fun few =>
    bad (indexed ss free hn hp pos pr ph pg repair few)⟩

theorem literal (valid : LiteralHalf 6 original) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ mass original) (pr : 0 < r) (ph : 0 < h) (pg : 0 < g)
    (repair : Repair original src) (few : ¬ Core src r h g) :
    ∃ v ≤ n, ∃ l ≤ p, ∃ out : Family v l, LiteralHalf 6 out ∧
      mass original ≤ (18*Crag.cost r h g)*mass out ∧ mass out ≤ mass original ∧
      listOutputAverageCaps out := by
  obtain ⟨v,hv,l,hl,out,inj,ne,nd,free,low,high,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half:=true) (retention:=Crag.cost r h g) original valid.1 (fun i => (valid.2.1 i).1)
      (fun i => (valid.2.1 i).2) valid.2.2 (by decide) hn hp dense
      (fun _ => indexed (fun i => (valid.2.1 i).2) valid.2.2 hn hp (hn.trans_le dense)
        pr ph pg repair few)
  exact ⟨v,hv,l,hl,out,⟨inj,fun i => ⟨ne i,nd i⟩,free⟩,low,high,caps⟩

end OnlineReachabilityPreservers.Crag

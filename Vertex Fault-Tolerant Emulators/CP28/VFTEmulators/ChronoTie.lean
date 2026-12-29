import VFTEmulators.SaladChronology
namespace VFTEmulators.Chrono
open Finset VFTEmulators.Inter
open scoped Classical
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B] {S : Graph V} {k : ℕ}
  (D : View B S k) (τ : ℕ) {j : ℕ}

def earlier (j : ℕ) (e : Sym2 B) (uv : V × V) :=
  (pool D τ j uv).filter fun p => time D p < D.rank e
def fresh (j : ℕ) (e : Sym2 B) (uv : V × V) :=
  (pool D τ j uv).filter fun p => time D p = D.rank e
def rejected (j : ℕ) (e : Sym2 B) (uv : V × V) :=
  fresh D τ j e uv \ chosen D τ (j+1) uv

theorem overflow (e : Sym2 B) (uv : V × V) (h : 0 < (rejected D τ j e uv).card) :
    τ^((j+1)/2) ≤ (earlier D τ j e uv).card + (fresh D τ j e uv).card := by
  obtain ⟨p,m⟩ := card_pos.mp h
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  obtain ⟨inP,t⟩ := mem_filter.mp a
  rw [chosen_eq] at b
  have r := filled inP b
  rw [t] at r
  exact r

theorem tied {e : Sym2 B} (he : e ∈ D.G) (uv : V × V) (pos : 0 < j) :
    (fresh D τ j e uv).card ≤ ((j+1)*2)*τ^((j+1)/2-1) := by
  let A : Shorter V B j := fun i _ => chosen D τ i
  let Q := τ^((j+1)/2-1)
  have one (i : Fin (j+1)) (z : Bool) : (splice D A uv e i z).card ≤ Q := by
    unfold splice
    dsimp only
    split
    · rename_i even
      apply card_image_le.trans
      rw [card_product]
      refine (Nat.mul_le_mul (quota ..) (quota ..)).trans ?_
      rw [← pow_add,show (j-i.val)/2 + i.val/2 = (j+1)/2-1 by omega]
    exact (card_empty ..).le.trans (Nat.zero_le _)
  have two (i : Fin (j+1)) : (univ.biUnion (splice D A uv e i)).card ≤ 2*Q := by
    apply card_biUnion_le.trans
    simpa only [sum_const,card_univ,Fintype.card_bool,smul_eq_mul] using
      sum_le_sum (s := univ) (fun z _ => one i z)
  rw [fresh,now D τ he]
  unfold atEdge
  apply (card_filter_le ..).trans
  apply card_biUnion_le.trans
  rw [mul_assoc]
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => two i)

theorem singleton (e : Sym2 B) (uv : V × V) : rejected D τ 0 e uv = ∅ := by
  have sz : (pool D τ 0 uv).card ≤ 1 := by
    apply card_le_one.mpr
    intro p m q n
    have only (p : Word B) (m : p ∈ pool D τ 0 uv) :
        ∃ a ∈ D.G, p = [a] ∧ projectEdge D.π a = s(uv.1,uv.2) := by
      obtain ⟨a,g,t⟩ := mem_biUnion.mp m
      obtain ⟨_,⟨⟨_,_,alt⟩,_⟩,ep,top⟩ := mem_filter.mp t
      obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (alternating_info alt).1
      obtain rfl := List.mem_singleton.mp top.1
      exact ⟨_,g,rfl,ends_one ep⟩
    obtain ⟨a,g,rfl,eq⟩ := only p m
    obtain ⟨b,h,rfl,f⟩ := only q n
    rw [D.unique g h (eq.trans f.symm)]
  have len : (byTime (pool D τ 0 uv) (time D)).length ≤ 1 := by
    simpa [byTime] using sz
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨m,no⟩ := mem_sdiff.mp hp
  apply no
  rw [chosen_eq,first,show τ^((0+1)/2) = 1 by simp,List.take_of_length_le len]
  exact List.mem_toFinset.mpr (List.mem_mergeSort.mpr (mem_toList.mpr (mem_filter.mp m).1))
end
end VFTEmulators.Chrono

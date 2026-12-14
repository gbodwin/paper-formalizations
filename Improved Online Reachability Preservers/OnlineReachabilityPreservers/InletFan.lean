import OnlineReachabilityPreservers.InletPeel

/-! Local fans can avoid every previously used row and vertex except the pivot. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Inlet
open Finset MixedBlock
variable {n p L h b : ℕ} {rows : Fin p → List (Fin n)} {U : Finset (Slot n p)} {v : Slot n p}

def other {α : Type} [DecidableEq α] (f : Slot n p → α) (v : Slot n p) (e : Finset (Slot n p)) :=
  (e.image f).erase (f v)

theorem bounds {e} (pat : Pattern rows L e) (on : v ∈ e) :
    (other Prod.fst v e).card = 2 ∧ (other Prod.snd v e).card = 2 := by
  have r := card_erase_add_one (mem_image_of_mem Prod.fst on)
  have s := card_erase_add_one (mem_image_of_mem Prod.snd on)
  obtain ⟨_,i,a,c,x,y,z,W,rfl,ia,ic,ac,_,_,_,yx,xz,zy,_⟩ := pat
  have xy := (listBefore_ne yx).symm
  have ux := listBefore_ne xz
  have uy := listBefore_ne zy
  have rr : ((triangle i a c x y z).image Prod.fst).card = 3 := by
    simp [triangle,card_insert_of_notMem,ia,ic,ac]
  have ss : ((triangle i a c x y z).image Prod.snd).card = 3 := by
    rw [show (triangle i a c x y z).image Prod.snd = {x,y,z} by
          simp only [triangle,image_insert,image_singleton]
          ext t; simp only [mem_insert,mem_singleton]; grind]
    simp [card_insert_of_notMem,xy,ux,uy.symm]
  unfold other
  omega

theorem avoid_iff {e R X} : Avoids v R X e ↔
    Disjoint (other Prod.fst v e) R ∧ Disjoint (other Prod.snd v e) X := by
  constructor
  · intro ok
    constructor
    · refine disjoint_left.mpr ?_
      intro j hj
      obtain ⟨ne,on⟩ := mem_erase.mp hj
      obtain ⟨w,hw,rfl⟩ := mem_image.mp on
      exact (ok w hw).1.resolve_left ne
    refine disjoint_left.mpr ?_
    intro x hx
    obtain ⟨ne,on⟩ := mem_erase.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp on
    exact (ok w hw).2.resolve_left ne
  rintro ⟨hr,hx⟩ w hw
  exact ⟨or_iff_not_imp_left.mpr fun ne =>
    disjoint_left.mp hr (mem_erase.mpr ⟨ne,mem_image_of_mem _ hw⟩),
    or_iff_not_imp_left.mpr fun ne =>
    disjoint_left.mp hx (mem_erase.mpr ⟨ne,mem_image_of_mem _ hw⟩)⟩

def Fan (rows : Fin p → List (Fin n)) (L : ℕ) (U : Finset (Slot n p)) (v : Slot n p)
    (D : Finset (Finset (Slot n p))) : Prop :=
  (∀ e ∈ D, Pattern rows L e ∧ e ⊆ U ∧ v ∈ e) ∧
  (D : Set _).PairwiseDisjoint (other Prod.fst v) ∧
  (D : Set _).PairwiseDisjoint (other Prod.snd v)

theorem Rich.fan (rich : Rich rows L h U v) (size : 2*b ≤ h) :
    ∃ D, D.card = b+1 ∧ Fan rows L U v D := by
  classical
  suffices goal : ∀ m ≤ b+1, ∃ D, D.card = m ∧ Fan rows L U v D from goal _ le_rfl
  intro m
  induction m with
  | zero => exact fun _ => ⟨∅,rfl,by simp [Fan]⟩
  | succ m ih =>
    intro hm
    obtain ⟨D,num,ok,dr,dx⟩ := ih (by omega)
    have r : (D.biUnion (other Prod.fst v)).card ≤ h := by
      rw [card_biUnion dr,sum_congr rfl (g := fun _ => 2) (fun e he =>
        bounds (ok e he).1 (ok e he).2.2 |>.1),sum_const,smul_eq_mul,num]; omega
    have x : (D.biUnion (other Prod.snd v)).card ≤ h := by
      rw [card_biUnion dx,sum_congr rfl (g := fun _ => 2) (fun e he =>
        bounds (ok e he).1 (ok e he).2.2 |>.2),sum_const,smul_eq_mul,num]; omega
    obtain ⟨e,pat,sub,on,avoids⟩ := rich _ _ r x
    obtain ⟨freshR,freshX⟩ := avoid_iff.mp avoids
    have newR : ∀ t ∈ D, Disjoint (other Prod.fst v e) (other Prod.fst v t) :=
      fun t ht => freshR.mono_right (subset_biUnion_of_mem _ ht)
    have newX : ∀ t ∈ D, Disjoint (other Prod.snd v e) (other Prod.snd v t) :=
      fun t ht => freshX.mono_right (subset_biUnion_of_mem _ ht)
    have ne : e ∉ D := by
      intro he
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (other Prod.fst v e).card by
        rw [(bounds pat on).1]; decide)
      exact disjoint_left.mp (newR e he) hj hj
    refine ⟨insert e D,by rw [card_insert_of_notMem ne,num],?_,?_,?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact ⟨pat,sub,on⟩
      exact ok t ht
    · rw [coe_insert,Set.pairwiseDisjoint_insert]
      exact ⟨dr,fun t ht _ => newR t ht⟩
    rw [coe_insert,Set.pairwiseDisjoint_insert]
    exact ⟨dx,fun t ht _ => newX t ht⟩

end OnlineReachabilityPreservers.Inlet

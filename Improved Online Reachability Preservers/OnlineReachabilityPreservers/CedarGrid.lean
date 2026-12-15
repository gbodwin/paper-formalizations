import OnlineReachabilityPreservers.CedarOrder

/-! Each displacement table gives simple distinct paths of equal length and constant degree. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cedar
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {A G : Type*} [AddCommGroup G] {L : ℕ}

def Grid (n p l d : ℕ) : Prop :=
  ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
    (∀ i, rows i ≠ [] ∧ (rows i).Nodup ∧ (rows i).length = l) ∧
    BridgeFree (Before rows) 4 ∧ (∑ i, (rows i).length) = l*p ∧
    (∀ v, (occurrences (fun i => (rows i).toFinset) v).card = d) ∧ listOutputAverageCaps rows

theorem grid [Fintype A] [Fintype G] {F : A → Fin L → G} (test : Tests F)
    (long : 2 ≤ L) :
    Grid (L*Fintype.card G) (Fintype.card A*Fintype.card G) L (Fintype.card A) := by
  classical
  let X := Fin L × G
  let I := A × G
  let n := L*Fintype.card G
  let p := Fintype.card A*Fintype.card G
  let raw := walk F
  have rawSimple (i : I) : (raw i).Nodup := simple F i
  have rawDistinct : Function.Injective raw := by
    intro a b eq
    by_contra ne
    let i : Fin L := ⟨0,by omega⟩
    let j : Fin L := ⟨1,by omega⟩
    let hit (x : Fin L) := (x,a.2+F a.1 x)
    have on (x : Fin L) : hit x ∈ raw a := member.mpr rfl
    have also (x : Fin L) : hit x ∈ raw b := eq ▸ on x
    apply test.one (show i < j by exact Nat.zero_lt_one) (apart ne (on i) (also i))
    have h (x : Fin L) : b.2 + F b.1 x = a.2 + F a.1 x := member.mp (also x)
    unfold step
    linear_combination (norm := abel) h i - h j
  have rawDegrees (v : X) : (occurrences (fun i => (raw i).toFinset) v).card = Fintype.card A := by
    let through (j : A) : I := (j,v.2 - F j v.1)
    have unique : Function.Injective through := fun _ _ same => congrArg Prod.fst same
    have all : occurrences (fun i => (raw i).toFinset) v = univ.image through := by
      ext i
      rw [mem_occurrences,List.mem_toFinset,mem_image]
      constructor
      · intro m
        exact ⟨i.1,mem_univ _,Prod.ext rfl (eq_sub_iff_add_eq.mpr (member.mp m)).symm⟩
      · rintro ⟨j,_,rfl⟩
        exact member.mpr (sub_add_cancel ..)
    rw [all,card_image_of_injective _ unique,card_univ]
  have vertexCard : Fintype.card X = n := by simp [X,n]
  have lineCard : Fintype.card I = p := by simp [I,p]
  let vertex := Fintype.equivFinOfCardEq vertexCard
  let line := Fintype.equivFinOfCardEq lineCard
  let rows (i : Fin p) := (raw (line.symm i)).map vertex
  have decode (i : Fin p) : (rows i).map vertex.symm = raw (line.symm i) := by simp [rows,List.map_map]
  have simple (i : Fin p) : (rows i).Nodup := (rawSimple _).map vertex.injective
  have lengths (i : Fin p) : (rows i).length = L := by simp [rows,raw,walk]
  have injective : Function.Injective rows :=
    (List.map_injective_iff.mpr vertex.injective).comp (rawDistinct.comp line.symm.injective)
  have free : BridgeFree (Before rows) 4 := by
    intro d size
    refine ⟨fun bridge => ?_⟩
    let moved : Bridge (Before (raw ∘ line.symm)) d :=
      bridge.mapVertices vertex.symm vertex.symm.injective (fun i _ _ along => by
        simpa only [SourceAudit.BeforeIn,decode,Function.comp_apply] using listBefore_map vertex.symm
          ((decode i).symm ▸ rawSimple (line.symm i)) along)
    exact (legal test size).false
      (moved.mapPaths line.symm line.symm.injective (fun _ _ _ along => along))
  have degrees (v : Fin n) : (occurrences (fun i => (rows i).toFinset) v).card = (Fintype.card A) := by
    have mapped : occurrences (fun i => (rows i).toFinset) v =
        (occurrences (fun j => (raw j).toFinset) (vertex.symm v)).map line.toEmbedding := by
      ext i
      simp only [mem_map_equiv,mem_occurrences,List.mem_toFinset]
      change v ∈ (raw (line.symm i)).map vertex ↔ vertex.symm v ∈ raw (line.symm i)
      constructor
      · intro present
        obtain ⟨x,on,same⟩ := List.mem_map.mp present
        have back : x = vertex.symm v := by rw [← same,Equiv.symm_apply_apply]
        exact back ▸ on
      · intro present
        exact List.mem_map.mpr ⟨vertex.symm v,present,vertex.apply_symm_apply v⟩
    rw [mapped,card_map,rawDegrees]
  have caps : listOutputAverageCaps rows := by
    apply listOutputAverageCaps_of_widths rows simple (Fintype.card A) L
    · intro v
      rw [degrees]
      exact ⟨div_le_self (by positivity) (by norm_num),le_rfl⟩
    · intro i
      rw [lengths]
      exact ⟨div_le_self (by positivity) (by norm_num),le_rfl⟩
  exact ⟨rows,injective,fun i => ⟨List.length_pos_iff.mp (by rw [lengths]; omega),simple i,lengths i⟩,
    free,by simp [lengths,Nat.mul_comm],degrees,caps⟩

end OnlineReachabilityPreservers.Cedar

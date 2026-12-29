import VFTEmulators.SupplySlots
import VFTEmulators.UsefulPath

namespace VFTEmulators
open Finset
noncomputable section
variable {V B : Type*} [DecidableEq V] [DecidableEq B] [Fintype B]
  {J : Graph B} {π : B → V} {ρ : Sym2 B → ℕ} {F : Sym2 B → Finset V}
  {k j τ : ℕ} {sel : List (Sym2 B) → Prop} {p : List (Sym2 B)}
  {e : Sym2 B} {uv : V × V}

local instance symFinite (B : Type*) [Fintype B] [DecidableEq B] : Fintype (Sym2 B) :=
  Fintype.ofSurjective (fun z : B × B => s(z.1,z.2)) (fun e => ⟨orientation e,orient_eq e⟩)

def wordsOf (B : Type*) [Fintype B] [DecidableEq B] (j : ℕ) :=
  (univ : Finset (Fin j → Sym2 B)).image List.ofFn

theorem word_mem : p ∈ wordsOf B j ↔ p.length = j := by
  constructor
  · intro hp
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact List.length_ofFn
  intro h
  obtain ⟨u,hu⟩ := word_exists p h
  exact mem_image.mpr ⟨u,mem_univ _,hu⟩

open scoped Classical in
def family (J : Graph B) (π : B → V) (ρ : Sym2 B → ℕ) (F : Sym2 B → Finset V)
    (k : ℕ) (sel : List (Sym2 B) → Prop) (j : ℕ) (uv : V × V) :=
  (wordsOf B j).filter fun p =>
    Candidate J π ρ F k p ∧ Dispersed ρ sel p ∧ endsAt J π p uv

theorem family_mem : p ∈ family J π ρ F k sel j uv ↔
    p.length = j ∧ Candidate J π ρ F k p ∧ Dispersed ρ sel p ∧ endsAt J π p uv := by
  simp only [family,mem_filter,word_mem]

def Born (ρ : Sym2 B → ℕ) (sel : List (Sym2 B) → Prop) (e : Sym2 B)
    (p : List (Sym2 B)) :=
  ∃ l r, p = l ++ e :: r ∧ (∀ a ∈ p, ρ a ≤ ρ e) ∧ Dispersed ρ sel l ∧ Dispersed ρ sel r

open scoped Classical in
def births (J : Graph B) (π : B → V) (ρ : Sym2 B → ℕ) (F : Sym2 B → Finset V)
    (k : ℕ) (sel : List (Sym2 B) → Prop) (j : ℕ) (uv : V × V) (e : Sym2 B) :=
  (wordsOf B j).filter fun p =>
    Candidate J π ρ F k p ∧ Born ρ sel e p ∧ endsAt J π p uv

theorem births_mem : p ∈ births J π ρ F k sel j uv e ↔
    p.length = j ∧ Candidate J π ρ F k p ∧ Born ρ sel e p ∧ endsAt J π p uv := by
  simp only [births,mem_filter,word_mem]

theorem small_family (unique : Set.InjOn (projectEdge π) ↑J) (hj : j ≤ 1) :
    (family J π ρ F k sel j uv).card ≤ τ^(j/2) := by
  rw [show j/2 = 0 by omega,pow_zero]
  apply card_le_one.mpr
  intro a ha c hc
  obtain ⟨la,ca,_,ea⟩ := family_mem.mp ha
  obtain ⟨lc,cc,_,ec⟩ := family_mem.mp hc
  by_cases h : j = 0
  · rw [h] at la lc
    rw [List.length_eq_zero_iff.mp la,List.length_eq_zero_iff.mp lc]
  have one : j = 1 := by omega
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (la.trans one)
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (lc.trans one)
  have hi := ca.info.2.2.2.2.1 i (by simp)
  have hz := cc.info.2.2.2.2.1 z (by simp)
  obtain ⟨u,v⟩ := uv
  rw [unique hi hz ((ends_one ea).trans (ends_one ec).symm)]

theorem births_bound (hj : 2 ≤ j)
    (ih : ∀ i < j, ∀ ab, (family J π ρ F k sel i ab).card ≤ τ^(i/2)) :
    (births J π ρ F k sel j uv e).card ≤ 2*j*τ^(j/2-1) := by
  classical
  let span := family J π ρ F k sel
  let combine := fun i : Fin j × Bool =>
    let m := i.1.val
    let n := j-1-m
    let q := directed e i.2
    if m/2 + n/2 = j/2-1 then
      ((span m (uv.1,π q.1)) ×ˢ (span n (π q.2,uv.2))).image
        fun t => t.1 ++ e :: t.2
    else ∅
  have cnt : ∀ i : Fin j × Bool, (combine i).card ≤ τ^(j/2-1) := by
    intro i
    dsimp only [combine]
    split
    · rename_i eq
      apply card_image_le.trans
      rw [card_product]
      apply (Nat.mul_le_mul (ih _ i.1.isLt _) (ih _ (by omega) _)).trans
      rw [← pow_add,eq]
    simp
  have sub : births J π ρ F k sel j uv e ⊆ univ.biUnion combine := by
    intro p hp
    obtain ⟨len,can,⟨l,r,rfl,top,dl,dr⟩,⟨x,y,t,eqUV⟩⟩ := births_mem.mp hp
    obtain ⟨u,v,tl,ee,_,tr⟩ := t.splitAt
    obtain ⟨dir,hdir⟩ := dir_pair u v
    rw [← ee] at hdir
    have odd := can.info.2.2.1.position top (by omega)
    rw [List.length_append,List.length_cons] at len
    let i : Fin j × Bool := (⟨l.length,by omega⟩,dir)
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,?_⟩
    have eq : j-1-l.length = r.length := by omega
    have halves : l.length/2 + r.length/2 = j/2-1 := by omega
    dsimp only [combine,i]
    rw [eq,hdir,ite_eq_left halves,← eqUV]
    obtain ⟨cl,cr⟩ := can.children top
    exact mem_image.mpr ⟨(l,r),mem_product.mpr
      ⟨family_mem.mpr ⟨rfl,cl,dl,x,u,tl,rfl⟩,family_mem.mpr ⟨rfl,cr,dr,v,y,tr,rfl⟩⟩,rfl⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Nat.nsmul_eq_mul,mul_comm j 2] using sum_le_sum (s := univ) (fun i _ => cnt i)

end
end VFTEmulators

import VeryFaulty.Product
namespace VeryFaulty.Unit
open Finset Sum
def Wide (T : Tree) (h B g : ℕ) : Prop :=
  Clean T.graph ∧ Function.Injective T.leaf ∧
  ∀ i : T.L, ∃ F ⊆ T.graph, F.card ≤ h ∧ ∃ d ≤ B, Walk (T.graph \ F) one T.root (T.leaf i) d ∧
    ∃ φ, Feasible (T.graph \ F) one φ ∧ φ T.root = 0 ∧ φ (T.leaf i) = d ∧
      ∀ j, j ≠ i → d+g ≤ φ (T.leaf j)

open Comb

theorem wide_next {d h B g : ℕ} {T : Tree} (hd : 0 < d) (gt : Wide T h B g) :
    Wide (next (B+g) T hd) (h+1) (width d (B+g)+B) g := by
  classical
  refine ⟨clean _ T gt.1,?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hh := Prod.mk.inj (Sum.inr.inj he)
    exact Prod.ext hh.1 (gt.2.1 hh.2)
  rintro ⟨r,x⟩
  obtain ⟨F,_,hc,a,ha,p,φ,hφ,h0,hx,hother⟩ := gt.2.2 x
  refine ⟨faults (B+g) T r F,filter_subset _ _,(fault_count _ T r F).trans (by omega),
    r.val + gap (B+g) r + a,Nat.add_le_add (branch _ r) ha,reach _ T r F _ _ p,
    potentialAt (B+g) T r φ,feasible _ T r F φ hφ h0,?_,?_,?_⟩
  · simp [next,start,potentialAt,base,Fin.le_def]
  · simp [next,sub,potentialAt,base,hx]
  rintro ⟨i,y⟩ hne
  change _ ≤ potentialAt (B+g) T r φ (sub (B+g) T i (T.leaf y))
  simp only [sub,potentialAt,base]
  rcases lt_trichotomy i r with hi|rfl|hi
  · have := earlier (B+g) hi
    rw [ite_eq_left hi.le,ite_eq_right hi.ne]; omega
  · have := hother y (fun he => hne (by rw [he]))
    simp only [le_refl,ite_true]; omega
  · have hl : B+g+3 ≤ gap (B+g) i := by
      simpa only [one_mul,gap] using Nat.mul_le_mul_right (B+g+3) (by omega : 1 ≤ d-i.val)
    have := branch (B+g) r
    rw [ite_eq_right hi.not_ge,ite_eq_right hi.ne']
    omega

theorem wide (d : ℕ) (hd : 0 < d) (h g : ℕ) :
    ∃ (T : Tree) (B : ℕ), Wide T h B g ∧ B+g+3 = (g+3)*(d+1)^h ∧ Fintype.card T.L = d^h ∧
      Fintype.card T.V ≤ (g+3)*(h+1)*(d+1)^(h+1) := by
  induction h with
  | zero =>
    have : Subsingleton trivialTree.L := (inferInstance : Subsingleton (Fin 1))
    refine ⟨trivialTree,0,⟨baseGood.simple,baseGood.inj,?_⟩,by simp,by rw [pow_zero]; exact Fintype.card_fin 1,?_⟩
    · intro i
      exact ⟨∅,empty_subset _,by simp,0,le_rfl,.nil,fun _ => 0,
        fun _ _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩,rfl,rfl,fun _ h => (h (Subsingleton.elim _ _)).elim⟩
    · rw [show Fintype.card trivialTree.V = 1 from Fintype.card_fin 1]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | succ h ih =>
    obtain ⟨T,B,gt,hb,hl,hc⟩ := ih
    refine ⟨next (B+g) T hd,_,wide_next hd gt,?_,?_,?_⟩
    · unfold width
      rw [hb,pow_succ]
      rw [add_assoc _ B g,add_assoc,hb]
      ring
    · change Fintype.card (Fin d × T.L) = _; rw [Fintype.card_prod,Fintype.card_fin,hl,pow_succ,mul_comm]
    · have sz := size_next hd (B+g) T
      rw [hb] at sz
      have bound : 2 * Fintype.card (next (B+g) T hd).V ≤ 2*((g+3)*(h+1+1)*(d+1)^(h+1+1)) := by
        rw [sz]
        calc
          _ ≤ (d+1)*((d+1)*(2*((g+3)*(d+1)^h))) + (d+1)*(2*((g+3)*(h+1)*(d+1)^(h+1))) :=
            Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega)))
              (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 2 hc))
          _ = _ := by ring
      omega

/-- A selector with a potential that can match arbitrary core-terminal labels. -/
def Adapt (T : Tree) (h g : ℕ) : Prop :=
  Clean T.graph ∧ Function.Injective T.leaf ∧
  ∀ i : T.L, ∃ F ⊆ T.graph, F.card ≤ h ∧ ∃ d, Walk (T.graph \ F) one T.root (T.leaf i) d ∧
    ∀ m : T.L → ℕ, m i = 0 → (∀ j, m j ≤ g) →
      ∃ φ, Feasible (T.graph \ F) one φ ∧ φ T.root = 0 ∧
        (∀ j, φ (T.leaf j) = d+m j) ∧ ∀ x, φ x ≤ d+g

namespace Tail
variable (T : Tree) (g : ℕ)
abbrev Line := T.L × Fin (g+1)
noncomputable def edges : Edges (Line T g) := by
  classical
  exact univ.filter fun (x,y) => x.1 = y.1 ∧ y.2.val = x.2.val+1
noncomputable def attach : Tree := by
  classical
  exact {
    V := T.V ⊕ Line T g
    L := T.L
    graph := join T.graph (edges T g) (univ.image (fun i => (T.leaf i,(i,0))))
    root := inl T.root
    leaf := fun i => inr (i,Fin.last g)
  }
theorem path (i : T.L) (j : Fin (g+1)) :
    Walk (edges T g) one (i,0) (i,j) j.val := by
  induction j using Fin.induction with
  | zero => exact .nil
  | succ j ih =>
    have h : ((i,j.castSucc),(i,j.succ)) ∈ edges T g := by simp [edges]
    exact ih.forward h

theorem adapt {h B : ℕ} (ht : Wide T h B g) : Adapt (attach T g) h g := by
  classical
  let links := univ.image fun i => (T.leaf i,(i,(0 : Fin (g+1))))
  let G := join T.graph (edges T g) links
  have hs : Clean (edges T g) := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he hf
    simp [edges] at he hf
    omega
  refine ⟨clean_join ht.1 hs,fun _ _ he => (Prod.mk.inj (inr.inj he)).1,?_⟩
  intro i
  obtain ⟨F,hf,hc,d,_,p,φ,hφ,h0,hx,ho⟩ := ht.2.2 i
  let D : Edges (Line T g) := ∅
  have ph : Walk (edges T g \ D) one (i,0) (i,Fin.last g) g := by
    rw [show D = ∅ from rfl,sdiff_empty]
    exact path T g i (Fin.last g)
  have he : (T.leaf i,(i,(0 : Fin (g+1)))) ∈ links := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  refine ⟨fail F D,fail_sub hf (empty_subset _),fail_card.trans (by simpa [D]),d+1+g,
    survive p ph he,?_⟩
  intro m hm hb
  let A := fun v => min (φ v) (d+g)
  let C := fun z : Line T g => min (d+1+g+m z.1) (A (T.leaf z.1)+1+z.2.val)
  refine ⟨Sum.elim A C,?_,?_,?_,?_⟩
  · change Feasible (G \ fail F D) one (Sum.elim A C)
    apply joined_potential (Subset.refl G)
    · exact cap hφ (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)) _
    · rintro ⟨j,a⟩ ⟨k,b⟩ he
      have he' := (mem_filter.mp (mem_sdiff.mp he).1).1
      simp only [edges,mem_filter] at he'
      obtain ⟨_,rfl,hb'⟩ := he'
      simp only [C,one]
      omega
    · intro x y he _
      obtain ⟨j,_,heq⟩ := mem_image.mp he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      simp only [C,A,Fin.val_zero]
      omega
  · simp [attach,A,h0]
  · intro j
    change C (j,Fin.last g) = d+1+g+m j
    simp only [C,A,Fin.val_last]
    by_cases hij : j = i
    · subst j; omega
    · have := ho j hij; have := hb j; omega
  · rintro (v|⟨j,z⟩)
    · change A v ≤ _
      unfold A; omega
    · change C (j,z) ≤ _
      have := hb j
      simp only [C]; omega

end Tail

theorem adapters (d : ℕ) (hd : 0 < d) (h g : ℕ) :
    ∃ T : Tree, Adapt T h g ∧ Fintype.card T.L = d^h ∧
      Fintype.card T.V ≤ (g+3)*(h+1)*(d+1)^(h+1) + d^h*(g+1) := by
  obtain ⟨T,B,ht,_,hl,hc⟩ := wide d hd h g
  refine ⟨Tail.attach T g,Tail.adapt T g ht,hl,?_⟩
  change Fintype.card (T.V ⊕ (T.L × Fin (g+1))) ≤ _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hl]
  exact Nat.add_le_add_right hc _
end VeryFaulty.Unit

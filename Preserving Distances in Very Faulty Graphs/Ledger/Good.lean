import Ledger.Spacing
import VeryFaulty.Comb

/-! T¹ has root-to-leaf lengths j + 3(d-j). Separated subsets include
the output of the paper's greedy rule. No prescribed greedy order is used. -/
namespace VeryFaulty.Unit.Identify
open Finset Comb Sum
variable {d g : ℕ} {I : Type}
abbrev Vertex (d : ℕ) := Node d 0 trivialTree
noncomputable def tree (d : ℕ) := graph 0 trivialTree d
def root (hd : 0 < d) : Vertex d := start 0 trivialTree ⟨0,hd⟩
def leaf (i : Fin d) : Vertex d := sub 0 trivialTree i trivialTree.root
def radius (i : Fin d) := i.val + gap 0 i
noncomputable def cut (i : Fin d) := faults 0 trivialTree i ∅
def Spaced (z : I → Fin d) (g : ℕ) :=
  ∀ x y, x ≠ y → radius (z x) + g ≤ radius (z y) ∨ radius (z y) + g ≤ radius (z x)

def height : Vertex d → ℕ := level 0 trivialTree (fun _ => 0)
theorem slope : Feasible (tree d) one height := by
  rintro (⟨i,a⟩|⟨i,x⟩) (⟨j,b⟩|⟨j,y⟩) he <;>
    rw [tree,mem] at he <;> simp only [Arc,height,level,one] at he ⊢
  · rcases he with ⟨_,_,_⟩|⟨rfl,_⟩ <;> omega
  · obtain ⟨rfl,rfl,rfl⟩ := he
    have := gapPos 0 j
    simp only [last]; omega
  · obtain ⟨rfl,_⟩ := he
    omega

theorem at_leaf (i : Fin d) : height (leaf i) = radius i := rfl

theorem radial (hd : 0 < d) (i : Fin d) :
    Walk (tree d \ cut i) one (root hd) (leaf i) (radius i) ∧
    Far (tree d) (root hd) (leaf i) (radius i) := by
  refine ⟨reach 0 trivialTree i ∅ trivialTree.root 0 .nil,?_⟩
  intro a h
  have w := potential slope h
  rw [at_leaf,show height (root hd) = 0 from rfl,zero_add] at w
  exact w

def after (i : Fin d) (g : ℕ) : Vertex d → ℕ
  | inl ⟨k,a⟩ => if k ≤ i then k.val+a.val else radius i + g
  | inr (k,_) => if k ≤ i then radius k else radius i + g

theorem stable (i : Fin d) (g : ℕ) :
    Feasible (tree d \ cut i) one (after i g) := by
  rintro (⟨j,a⟩|⟨j,x⟩) (⟨k,b⟩|⟨k,y⟩) he <;>
    rw [tree,cut,survives] at he <;> simp only [Arc,Cut,after,one] at he ⊢
  · rcases he with ⟨⟨_,_,_⟩|⟨rfl,_⟩,_⟩ <;> split_ifs <;> omega
  · obtain ⟨⟨rfl,rfl,rfl⟩,_⟩ := he
    have := gapPos 0 k
    simp only [last,radius]; split_ifs <;> omega
  · exact he.1.elim
  · obtain ⟨⟨rfl,_⟩,_⟩ := he
    omega

theorem cut_spec (i : Fin d) : cut i ⊆ tree d ∧ (cut i).card ≤ 1 := by
  classical
  exact ⟨filter_subset _ _,by simpa [cut] using fault_count 0 trivialTree i ∅⟩

theorem lemmaB7 (hd : 0 < d) (z : I → Fin d) (h : Spaced z g) (i : I) :
    Selected (tree d \ cut (z i)) (root hd) (fun x => leaf (z x)) i (radius (z i)) g := by
  obtain ⟨p,q⟩ := radial hd (z i)
  refine ⟨p,fun _ w => q _ (w.mono sdiff_subset),?_,?_⟩
  · intro x hx a w
    have e := potential (stable (z i) g) w
    have start0 : after (z i) g (root hd) = 0 := by
      simp [root,start,after,Fin.le_def]
    rw [start0,zero_add] at e
    simp only [leaf,sub,after] at e
    have := h x i hx
    unfold radius gap at *
    split at e <;> omega
  · intro x y hx a w
    have f := w.mono (show tree d \ cut (z i) ⊆ tree d from sdiff_subset)
    have m := potential slope f
    have n := potential slope f.reverse
    simp only [at_leaf] at m n
    have := h x y hx
    omega

theorem lemmaB7_all (hd : 0 < d) (i : Fin d) :
    Selected (tree d \ cut i) (root hd) leaf i (radius i) 2 := by
  apply lemmaB7 hd id _ i
  intro x y h
  simp only [id,radius,gap]
  omega

/-- Any finished greedy selection covers the original leaves and has
strict radial separation above the exclusion radius. -/
theorem count [Fintype I] (z : I → Fin d) (apart : Spaced z (g+1))
    (cover : ∀ a : Fin d, ∃ i, radius a ≤ radius (z i)+g ∧ radius (z i) ≤ radius a+g) :
    d ≤ Fintype.card I * (2*g+1) ∧ Fintype.card I * (g+1) ≤ 3*d+g+1 := by
  choose f hf using cover
  let pack := fun a : Fin d => (f a, (⟨radius a + g - radius (z (f a)),
    by have := hf a; omega⟩ : Fin (2*g+1)))
  have hp : Function.Injective pack := by
    intro a b eq
    obtain ⟨e,r⟩ := Prod.mk.inj eq
    have s := congrArg Fin.val r
    have t := hf a
    simp only at s
    rw [e] at t s
    have := hf b
    unfold radius gap at t s this
    omega
  let code := fun p : I × Fin (g+1) => (⟨radius (z p.1)+p.2.val,
    by unfold radius gap; omega⟩ : Fin (3*d+g+1))
  have hc : Function.Injective code := by
    rintro ⟨x,a⟩ ⟨y,b⟩ eq
    have s := congrArg Fin.val eq
    simp only [code] at s
    by_cases e : x = y
    · subst y; exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel s))
    · have := apart x y e; omega
  constructor
  · simpa using Fintype.card_le_of_injective _ hp
  · simpa using Fintype.card_le_of_injective _ hc

end VeryFaulty.Unit.Identify

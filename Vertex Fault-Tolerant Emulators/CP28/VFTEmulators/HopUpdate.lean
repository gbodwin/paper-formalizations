import VFTEmulators.HopGate
import VFTEmulators.HopTape
namespace VFTEmulators.FullHop
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
open Pt

def init : L := [s(u,a),s(a,b),s(b,z)]
theorem localWord {B : ℕ} (bound : 4 < B) :
    completed B 3 (init ++ [s(z,c)]) s(z,c) [b,z,c] b c := by
  refine ⟨rfl,rfl,by decide,by decide,?_,?_⟩
  · simp only [List.isChain_cons_cons]
    exact ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,by simp⟩
  let l := init ++ [s(z,c)]
  have all (i : Pt) (e : E) : bucket B l i e = 0 :=
    Nat.div_eq_of_lt (lt_of_le_of_lt
      (List.idxOf_le_length.trans (List.length_filter_le _ _)) (show l.length < B from bound))
  intro _ _ _ _ _ _
  exact (all _ _).trans (all _ _).symm

def step (B : ℕ) {d : ℕ} (t : PathCoins Pt d) (s₀ : State Pt) (p : Pt × Pt) : State Pt :=
  if (Finder.algorithm3 G s₀.2 p.1 p.2 3 1).1 then
    let l := s₀.1 ++ [label p]
    (l, insert (label p) s₀.2 ∪ paths B 3 d t l p.1 p.2 ∅)
  else s₀

def target (s₀ : State Pt) (p : Pt × Pt) : State Pt :=
  (s₀.1 ++ [label p],insert (label p) s₀.2 ∪ extra (label p))

variable {d B : ℕ} (hd : 1 < d) (bound : 4 < B)
include bound
theorem forward (s₀ : State Pt) (x y : Pt)
    (ok : (Finder.algorithm3 G s₀.2 x y 3 1).1 = true)
    (eq : s(x,y) = s(z,c) → s₀.1 = init) :
    step B (coins hd) s₀ (x,y) = target s₀ (x,y) := by
  simp only [step,target,label,ok,ite_true,Prod.mk.injEq,true_and]
  apply Subset.antisymm
  · apply union_subset subset_union_left
    intro e m
    rcases mem_insert.mp (upper hd _ _ _ m) with rfl|a1
    · exact mem_union_left _ (mem_insert_self ..)
    exact mem_union_right _ a1
  apply union_subset subset_union_left
  intro e m
  unfold extra at m
  split at m
  · rename_i g
    have old := eq g
    obtain rfl := mem_singleton.mp m
    apply mem_union_right
    unfold paths
    simp only [old,g]
    exact mem_image.mpr ⟨(b,c),mem_filter.mpr
      ⟨mem_univ _,by decide,[b,z,c],localWord bound,picked hd⟩,rfl⟩
  exact (notMem_empty _ m).elim

end
end VFTEmulators.FullHop

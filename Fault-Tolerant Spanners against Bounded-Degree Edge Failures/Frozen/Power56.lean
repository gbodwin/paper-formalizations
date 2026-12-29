prelude
import Chart56
namespace Pure56
open JointCover Fabric Coordinate Moving Repair52 Prose51
variable {N h s k m p b T t W q D u x B r A : Nat} {G input K : Graph N}

open Grow53
def power (G : Graph N) (h : Nat) : Graph N :=
  ((LocalGraph.vs N).flatMap fun x => (LocalGraph.vs N).map (Prod.mk x)).filter
    (fun e => decide (AtMost id G h e))

theorem memPower {e : Fin N × Fin N} : e ∈ power G h ↔ AtMost id G h e := by
  refine ⟨fun a => of_decide_eq_true (List.mem_filter.mp a).2,fun a => ?_⟩
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e.1,LocalGraph.mem _,
    List.mem_map.mpr ⟨e.2,LocalGraph.mem _,rfl⟩⟩,decide_eq_true a⟩

theorem fromNear {e : Fin N × Fin N} (n : Near (Coordinate.Adj G) (fun _ => 0) h e) :
    e ∈ power G h := by
  obtain ⟨l,z,a,w⟩ := n
  have c : Connects id l h e l := ⟨z,by omega,fun _ u => u⟩
  apply memPower.mpr
  have y : AtMost id G (h*1) e := by
    apply substitute_bound c
    rintro ⟨i,j⟩ m
    rcases a _ m with eq|f|f
    · change i=j at eq
      subst j;exact Host.stay _ _ _ _
    · exact ⟨[(i,j)],.step _,by simp,by simpa using f⟩
    · exact ⟨[(j,i)],.flip (.step (j,i)),by simp,by simpa using f⟩
  simpa using y

def clusters (G : Graph N) (h m k : Nat) := Grow53.choose m k (power G h)
def deck (G : Graph N) (h : Nat) (hm : 4≤m) (hk : 0<k) (big : N≤m^k)
    (enough : N≤(2^p)^T) :
    BoxList (Fin (clusters G h m k).length) (Fin N) (2^p) T := by
  let cs := clusters G h m k
  have base := Grow53.build (power G h) hm hk big
  have d (i : Fin cs.length) := base.2.1.distinct i (List.mem_finRange _)
  have o (i : Fin cs.length) := base.1 _ (cs.get_mem i)
  have l (i : Fin cs.length) : (cs.get i).length≤(2^p)^T := by
    have e := (d i).length_le_of_subset (show cs.get i ⊆ LocalGraph.vs N from fun _ _ => LocalGraph.mem _)
    rw [LocalGraph.size] at e
    exact Nat.le_trans e enough
  exact ⟨cs.get,d,o,l,fun i => chart T (o i) (l i)⟩

theorem padded (hm : 4≤m) (hk : 0<k) (big : N≤m^k) (enough : N≤(2^p)^T) :
    PaddedPower id (power G h) (List.finRange _) (deck G h hm hk big enough) (m*L N) (4*k) := by
  obtain ⟨_,pad,diam⟩ := Grow53.build (power G h) hm hk big
  refine ⟨pad.clean,?_,?_,diam⟩
  · rintro ⟨v,z⟩ e
    obtain ⟨i,hi,a,n⟩ := pad.ball v
    exact ⟨i,hi,Bool.and_eq_true_iff.mpr ⟨decide_eq_true a,decide_eq_true (n z (.inl e))⟩⟩
  · intro v
    simp only [present,hasNode,decide_eq_true_eq]
    exact pad.overlap v
end Pure56

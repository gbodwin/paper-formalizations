import Spanning.BreadthRun

namespace Spanning.Breadth
open Finset
variable {n : ℕ}

def remove (I : Input n) (D : Graph (Vertex n)) : Input n where
  graph := I.graph \ D
  simple _ h := I.simple _ (mem_sdiff.mp h).1
  neighbors u := (I.neighbors u).filter fun v => decide (key u v ∉ D)
  unique u := (I.unique u).filter _
  exactList u v := by simp [I.exactList]

structure Pack (n : ℕ) where
  layers : List (Graph (Vertex n))
  edges : Graph (Vertex n)
  scans : ℕ

def repeatRows : ℕ → Input n → Pack n
| 0,_ => ⟨[],∅,0⟩
| k+1,I =>
  let r := run I
  let s := repeatRows k (remove I r.edges)
  ⟨r.edges :: s.layers,r.edges ∪ s.edges,r.events + (2*I.graph.card+n) + s.scans⟩

inductive Forests : Graph (Vertex n) → List (Graph (Vertex n)) → Graph (Vertex n) → Prop
| nil (G : Graph (Vertex n)) : Forests G [] ∅
| cons {G H J S} : Spans G H → IsForest H → Forests (G \ H) S J →
    Forests G (H :: S) (H ∪ J)

theorem Forests.spec {G H : Graph (Vertex n)} {S} (a : Forests G S H) :
    Layers G S.length H ∧ S.Pairwise Disjoint ∧ (∀ F ∈ S, F ⊆ H) := by
  induction a with
  | nil => exact ⟨.zero _,by simp,by simp⟩
  | @cons G D J S h _ _ ih =>
    obtain ⟨l,p,t⟩ := ih
    refine ⟨.step h l,List.pairwise_cons.mpr ⟨?_,p⟩,?_⟩
    · intro F m
      exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp (l.subset (t F m b))).2 a
    · intro F a
      rcases List.mem_cons.mp a with rfl|e
      · exact subset_union_left
      · exact Subset.trans (t _ e) subset_union_right

theorem repeat_spec (I : Input n) (k : ℕ) :
    let s := repeatRows k I
    s.layers.length = k ∧ Forests I.graph s.layers s.edges ∧
      s.edges.card ≤ k*(n-1) ∧ s.scans ≤ k*(3*n+4*I.graph.card) := by
  induction k generalizing I with
  | zero => exact ⟨rfl,.nil _,by simp [repeatRows],by simp [repeatRows]⟩
  | succ k ih =>
    let J := remove I (run I).edges
    obtain ⟨len,f,sz,t⟩ := ih J
    obtain ⟨a,b,c,d⟩ := breadth_first I
    have sub : J.graph ⊆ I.graph := sdiff_subset
    have u := t.trans (Nat.mul_le_mul_left k (Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 (card_le_card sub)) _))
    rw [repeatRows]
    refine ⟨congrArg Nat.succ len,.cons a b f,?_,?_⟩
    · exact (card_union_le _ _).trans ((Nat.add_le_add c sz).trans_eq (by ring))
    · dsimp only
      rw [d,Nat.succ_mul k]
      unfold J at u
      omega

theorem sparse_pack (I : Input n) (k : ℕ) :
    let s := repeatRows k I
    s.layers.length = k ∧ s.layers.Pairwise Disjoint ∧
    Certificate I.graph s.edges k ∧ s.edges.card ≤ k*(n-1) ∧
    (∀ c, min k (cross I.graph c).card ≤ (cross s.edges c).card) ∧
    s.scans ≤ k*(3*n+4*I.graph.card) := by
  intro s
  obtain ⟨len,f,size,scans⟩ := repeat_spec I k
  obtain ⟨l,d,_⟩ := f.spec
  rw [len] at l
  exact ⟨len,d,l.certificate,size,(claim_2_1 l).2,scans⟩

end Spanning.Breadth

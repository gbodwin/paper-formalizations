import MLWAS.Original
namespace MLWAS.Continuous.Cube
open Finset
noncomputable section
open scoped Classical
open Repair (hits bits imageOf avoids smallSets small_count small_mem pow_bits avoid_card
  hits_le in_avoid repeat_bound union_bound hubBits sample_size sample_sub Weights)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

def inside (S : Finset V) (e : Sym2 V) := ∀ v ∈ e, v ∈ S

def induced (G : Continuous.Graph V) (H : Edges V) (S : Finset V) : Continuous.Graph V where
  E := G.E.filter fun e => e ∈ H ∧ inside S e
  w := G.w
  W := G.W
  pos := G.pos
  loopless x h := G.loopless x (mem_filter.mp h).1
  bounds e h := G.bounds e (mem_filter.mp h).1

theorem convert_walk (r : Continuous.Walk G K x y d) (A : Continuous.Graph V)
    (a : A.w = G.w) : Continuous.Walk A K x y d := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih => rw [← a]; exact .cons e ih

variable [Fintype V]

def cert (G : Continuous.Graph V) (H : Edges V) (S : Finset V) (x : V) :=
  tree (induced G H S) x

theorem cert_sub (G : Continuous.Graph V) (H : Edges V) (S : Finset V) (x : V) :
    cert G H S x ⊆ H :=
  fun _ e => (mem_filter.mp (tree_sub _ _ e)).2.1

theorem cert_size (G : Continuous.Graph V) (H : Edges V) (S : Finset V) (x : V) :
    (cert G H S x).card ≤ S.card := by
  let f := parentEdge (induced G H S) x
  have h : cert G H S x ⊆ S.biUnion f := by
    intro e m
    obtain ⟨y,_,u⟩ := mem_biUnion.mp m
    refine mem_biUnion.mpr ⟨y,?_,u⟩
    unfold parentEdge at u
    split at u
    next p => exact (mem_filter.mp p.choose_spec.1).2.2 y (by simp)
    simp at u
  apply (card_le_card h).trans
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul S (fun y => (f y).card) 1 (fun y _ => by
    unfold f parentEdge; split <;> simp)

def cuts (G : Continuous.Graph V) (S : Finset V) (x : V) (T : Edges V) :=
  G.E.filter fun e => inside S e ∧ ∃ u v, e = s(u,v) ∧
    ∃ t, Continuous.Walk G T x u t ∧ ¬ Within G T x v (t+G.w e)

theorem avoids_cert (G : Continuous.Graph V) (H : Edges V) (S : Finset V) (x : V) :
    Disjoint (cuts G S x (cert G H S x)) H := by
  apply disjoint_left.mpr
  intro e m he
  obtain ⟨eg,u,y,z,rfl,t,r,b⟩ := mem_filter.mp m
  let A := induced G H S
  have inc : cert G H S x ⊆ A.E := tree_sub .. 
  have rr : Continuous.Walk A A.E x y t := convert_walk (r.mono inc) A rfl
  have q := rr.append (.edge (show s(y,z) ∈ A.E from mem_filter.mpr ⟨eg,he,u⟩))
  obtain ⟨j,l,p⟩ := tree_path q
  exact b ⟨_,l,convert_walk p.rev G rfl⟩

def short (D : Trip G) (k : ℕ) := region ∅ D k

def block (H : Edges V) (D : Trip G) (k : ℕ) :=
  cuts G (short D k) D.x (cert G H (short D k) D.x)

def wide (D : Trip G) :=
  G.E.filter fun e => ∃ v ∈ e, ∃ i, Live D v i

def charge (k : ℕ) (H : Edges V) (D : Trip G) (e : Sym2 V) : ℝ :=
  (if e ∈ block H D k then 1 else 0) + (if e ∈ wide D then 1/(k:ℝ) else 0)

theorem positive_fee (k : ℕ) (H : Edges V) (D : Trip G) (e : Sym2 V) :
    0 ≤ charge k H D e := by
  unfold charge; split_ifs <;> positivity

end
end MLWAS.Continuous.Cube


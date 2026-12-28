import SparseV1.Zone
namespace SparseV1
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {e d m l : ℕ} {f : ℕ → V} {T : Finset V}

def error (n d : ℕ) := 2*fringe n d + 4*(d+4) + 2

theorem bridge (A : Base G e d m) (t : Track G A.H f 0 l)
    (hc : Covered A.K T d f l) :
    A.K.edist (f 0) (f l) ≤ ↑(l + error (Fintype.card V) d) ∨
    ∃ u ∈ T, ∃ v ∈ T,
      A.K.edist (f 0) u + (G.edist u v + 2) + A.K.edist v (f l) ≤
        ↑(l + error (Fintype.card V) d) := by
  let n := Fintype.card V
  let I := (Icc 0 l).filter fun i => Close A.K T d (f i)
  by_cases hI : I.Nonempty
  case neg =>
    left
    have h0 := hc 0 l (Nat.zero_le _) le_rfl (fun k hk hn => hI ⟨k,mem_filter.mpr ⟨hk,hn⟩⟩)
    exact h0.trans (ENat.natCast_le_natCast.mpr (by unfold error fringe;omega))
  let i := I.min' hI
  let j := I.max' hI
  have hi : i ∈ I := I.min'_mem hI
  have hj : j ∈ I := I.max'_mem hI
  have hij : i ≤ j := I.min'_le _ hj
  have hjl : j ≤ l := (mem_Icc.mp (mem_filter.mp hj).1).2
  obtain ⟨u,hu,hui⟩ := (mem_filter.mp hi).2
  obtain ⟨v,hv,hvj⟩ := (mem_filter.mp hj).2
  right
  refine ⟨u,hu,v,hv,?_⟩
  have leftCost : A.K.edist (f 0) (f i) ≤ ↑(i+fringe n d) := by
    by_cases hz : i = 0
    · simp [hz]
    have hh := hc 0 (i-1) (by omega) (by omega) (by
      intro k hk h
      obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
      have ge : i ≤ k := I.min'_le k (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1,by omega⟩,h⟩)
      omega)
    have hm := A.mult _ _ (t.step (i := i-1) (by omega) (by omega))
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at hm
    apply ((A.K.edist_triangle (v := f (i-1))).trans (add_le_add hh hm)).trans
    rw [← Nat.cast_add];apply ENat.natCast_le_natCast.mpr
    unfold fringe n;omega
  have rightCost : A.K.edist (f j) (f l) ≤ ↑(l-j+fringe n d) := by
    by_cases hz : j = l
    · simp [hz]
    have hh := hc (j+1) l (by omega) le_rfl (by
      intro k hk h
      obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
      have le : k ≤ j := I.le_max' k (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hk2⟩,h⟩)
      omega)
    have hm := A.mult _ _ (t.step (i := j) (by omega) (by omega))
    apply ((A.K.edist_triangle (v := f (j+1))).trans (add_le_add hm hh)).trans
    rw [← Nat.cast_add];apply ENat.natCast_le_natCast.mpr
    unfold fringe n;omega
  have hgu : G.edist u (f i) ≤ ↑(d+4) := by rw [edist_comm];exact (edist_anti A.sub).trans hui
  have hkv : A.K.edist v (f j) ≤ ↑(d+4) := by rw [edist_comm];exact hvj
  have middle : G.edist u v ≤ ↑(d+4) + (↑(j-i) + ↑(d+4)) := by
    apply (G.edist_triangle (v := f i)).trans
    exact add_le_add hgu ((G.edist_triangle (v := f j)).trans (add_le_add
      (t.metric i j (Nat.zero_le _) hij hjl).le ((edist_anti A.sub).trans hvj)))
  apply (add_le_add (add_le_add ((A.K.edist_triangle (v := f i)).trans
    (add_le_add leftCost hui)) (add_le_add_left middle 2))
      ((A.K.edist_triangle (v := f j)).trans (add_le_add hkv rightCost))).trans
  norm_cast
  unfold error n;omega

theorem prepare (G : SimpleGraph V) (he : 0 < e) (hm : 0 < m) :
    ∃ (K : SimpleGraph V) (T : Finset V), K ≤ G ∧
      K.edgeFinset.card ≤ 8*Fintype.card V*e ∧ T.card ≤ terminals (Fintype.card V) m e ∧
      ∀ x y, K.edist x y ≤ G.edist x y + error (Fintype.card V) (rad m e) ∨
        ∃ u ∈ T, ∃ v ∈ T, K.edist x u + (G.edist u v + 2) + K.edist v y ≤
          G.edist x y + error (Fintype.card V) (rad m e) := by
  obtain ⟨A⟩ := build G (rad m e) he hm
  obtain ⟨T,ht,hsel⟩ := select A he hm
  refine ⟨A.K,T,A.sub,A.cost,ht,?_⟩
  intro x y
  by_cases hr : G.Reachable x y
  · obtain ⟨f,hx,hy,t,hc⟩ := hsel x y hr
    have h := bridge A t hc
    rw [hx,hy,Nat.cast_add,hr.coe_dist_eq_edist] at h
    exact h
  left; simp [edist_eq_top_of_not_reachable hr]

end SparseV1

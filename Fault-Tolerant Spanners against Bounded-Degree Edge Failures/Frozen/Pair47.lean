prelude
import Driver46
import HostScale
namespace Duo47
open JointCover LocalGraph Event38 WalkMix Fabric
variable {U F : Type} [DecidableEq U] [DecidableEq F]
    {n W a T L C D : Nat} {phys : F → U × U} {G : List F}
    {v : V n → U} {f : State n} {p b : E n → List F}

theorem twice (h : Fits f W) : (graph f).length*2 ≤ n*W := by
  calc
    _ = mass (graph f) (fun _ => 2) := (mconst ..).symm
    _ ≤ mass (graph f) (fun e => mass (vs n) (fun z => incident id z e)) := by
      apply mono
      intro e he
      have hn : e.1 ≠ e.2 := fun H => Nat.ne_of_lt (edge_order he).1 (congrArg Fin.val H)
      have h1 := summand (mem e.1) (fun z => hit e.1 z)
      have h2 := summand (mem e.2) (fun z => hit e.2 z)
      simp only [hit,↓reduceIte] at h1 h2
      refine Nat.le_trans (Nat.add_le_add h1 h2) ?_
      rw [← mplus]
      apply mono
      intro z _
      by_cases e1 : z=e.1
      · subst z;simp [incident,hn]
      by_cases e2 : z=e.2
      · subst z;simp [incident,Ne.symm hn]
      simp [e1,e2]
    _ = mass (vs n) (fun x => load id (graph f) x) := swapMass _ _ (fun e z => incident id z e)
    _ ≤ mass (vs n) (fun _ => W) := mono (fun x _ => h x)
    _ = n*W := by rw [mconst,LocalGraph.size]

def piece (G : List F) (f : State n) (p b : E n → List F) :=
  G.filter fun e => decide (e ∈ (graph f).flatMap p ++ (graph f).flatMap b)

theorem mem_piece {e : F} :
    e ∈ piece G f p b ↔ e ∈ union G f p ∨ e ∈ union G f b := by
  simp only [piece,union,List.mem_filter,decide_eq_true_eq,List.mem_append,and_or_left]

omit [DecidableEq U] in
theorem access (hp : Mapped phys v G f L C p) (hb : Mapped phys v G f L D b)
    {x : U} (h : Active phys v (piece G f p b) x) :
    ∃ i, AtMost phys (piece G f p b) L (v i,x) := by
  rcases h with ⟨i,rfl⟩|⟨e,he,hx⟩
  · exact ⟨i,Host.stay ..⟩
  rcases mem_piece.mp he with hm|hm
  · obtain ⟨i,hi⟩ := LocalGraph.access hp (.inr ⟨e,hm,hx⟩)
    exact ⟨i,Host.enlarge (fun _ hy => mem_piece.mpr (.inl hy)) (Nat.le_refl _) hi⟩
  · obtain ⟨i,hi⟩ := LocalGraph.access hb (.inr ⟨e,hm,hx⟩)
    exact ⟨i,Host.enlarge (fun _ hy => mem_piece.mpr (.inr hy)) (Nat.le_refl _) hi⟩

theorem pair_quality (h : Ready W a T f) (nd : G.Nodup) (inj : ∀ x y, v x = v y → x = y)
    (hp : Mapped phys v G f L C p) (hb : Mapped phys v G f L D b) :
    Event38.Quality phys v G (piece G f p b) W a T L C := by
  have sub : union G f p ⊆ piece G f p b := fun _ he => mem_piece.mpr (.inl he)
  have serv : LocalGraph.Host phys v (piece G f p b) (floorLoad W a)
      (80*T*L) (C*costLimit n (40*T) 64) := by
    intro A inst g ds hn hd
    obtain ⟨r,hr⟩ := routed h hp A g ds hn hd
    exact ⟨r,fun x hx => ⟨(hr.1 x hx).1,(hr.1 x hx).2.1,fun _ he => sub ((hr.1 x hx).2.2 _ he)⟩,hr.2⟩
  refine ⟨List.filter_sublist.subset,nd.filter _,?_,?_,?_,serv⟩
  · have bound := (show (piece G f p b).Nodup from nd.filter _).length_le_of_subset
      (l₂ := (graph f).flatMap p ++ (graph f).flatMap b)
      (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    rw [List.length_append] at bound
    apply Nat.le_trans bound
    apply Nat.le_trans (Nat.add_le_add (length_budget (fun x hx => (hp.1 x hx).2.1))
      (length_budget (fun x hx => (hb.1 x hx).2.1)))
    rw [← Nat.add_mul,← Nat.mul_two]
    exact Nat.mul_le_mul_right _ (twice h.high)
  · intro x
    apply Nat.le_trans (h.low x)
    apply Nat.le_trans (degree hp inj x)
    apply Nat.mul_le_mul_right
    unfold load union piece
    rw [Moving.portion,Moving.portion]
    apply mono
    intro e _
    simp only [List.mem_append,decide_eq_true_eq]
    split
    next he => simp [he]
    next => exact Nat.zero_le _
  · intro x y hx hy
    obtain ⟨i,hi⟩ := access hp hb hx
    obtain ⟨j,hj⟩ := access hp hb hy
    exact Host.chain (Host.rev hi) (Host.chain (link h.pos serv i j) hj (Nat.le_refl _))
      (by rw [Nat.add_mul];omega)
end Duo47

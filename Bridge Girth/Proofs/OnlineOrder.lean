import OnlineFloor
set_option autoImplicit false
namespace Bridge.Clean.Distance.Online
open scoped Classical
open Hop
variable {V P R : Type} {G H B F : List (V × V)} {x y z a b : V} {vs l t : List V}
variable {i j k n p T m : Nat} {e : V × V} {w : List (V × V)}
variable {E : Edge P V} {A : P → P → Prop} {s : Rows P V} {ps : List P} {r q : P}
variable {J : Edge Nat V} {S : Rows Nat V}
open Dye
variable {rs : List P}
variable {M U W : Arcs} {a₀ b₀ : Nat}

abbrev Asc (e : Nat × Nat) := e.1<e.2
abbrev SpanGE (e f : Nat × Nat) := f.2-f.1≤e.2-e.1

theorem bigPath (a : Path U i j M) (g : ∀ e∈U, Asc e) : i≤j := by
  induction a with
  | nil => exact Nat.le_refl _
  | step m _ h => exact Nat.le_trans (Nat.le_of_lt (g _ m)) h

theorem onlyArc (a : Connect U i j) (d : i<j) (g : ∀ e∈U, Asc e)
    (r : ∀ e∈U, SpanGE e (i,j)) : (i,j)∈U := by
  obtain ⟨_,p⟩ := a
  cases p with
  | nil => omega
  | @step _ y _ _ m w =>
    have z := bigPath w g
    have c : j-i≤y-i := r _ m
    rwa [show j=y by omega]

theorem edges (ng : M.Nodup) (v : Within M (List.range n)) (g : ∀ e∈M,Asc e)
    (order : M.Pairwise SpanGE) (w : Win (List.range n) k M.length U W) (same : U⊆W)
    (nd : U.Nodup) (f : Within U (List.range n)) (b : ∀ e∈U, Asc e)
    (seen : ∀ e∈M, ∀ j∈U, SpanGE j e ∧ j≠e) : M.length+U.length≤k := by
  induction M generalizing U W with
  | nil => simpa using Nat.le_trans (nd.length_le_of_subset same) (show W.length≤k from w)
  | cons e M ih =>
    obtain ⟨i,j⟩ := e
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp ng
    have n' : ((i,j)::U).Nodup :=
      List.nodup_cons.mpr ⟨fun m => (seen _ (.head _) _ m).2 rfl,nd⟩
    have t : Within ((i,j)::U) (List.range n) := by
      intro e m
      rcases List.mem_cons.mp m with rfl|a
      · exact v _ (.head _)
      exact f _ a
    have a := v _ (.head _)
    obtain ⟨H,q,l⟩ := w _ _ _ ⟨List.subset_cons_of_subset _ (List.Subset.refl _),
      n',t,a.1,a.2,direct (.head _)⟩
    have inc : ∀ e∈(i,j)::U, Asc e := by
      intro e m
      rcases List.mem_cons.mp m with rfl|a
      · exact g _ (.head _)
      exact b _ a
    have m : (i,j)∈H := by
      apply onlyArc q.done (g _ (.head _)) (fun e h => inc e (q.legal h))
      intro e h
      rcases List.mem_cons.mp (q.legal h) with rfl|z
      · exact Nat.le_refl _
      exact (seen _ (.head _) e z).1
    have z := ih tail (fun e h => v e (.tail _ h)) (fun e h => g e (.tail _ h))
      (List.pairwise_cons.mp order).2 l
      (List.cons_subset.mpr ⟨m,List.Subset.trans same q.keep⟩) n' t inc
    have h : ∀ e∈M, ∀ u∈(i,j)::U, SpanGE u e ∧ u≠e := by
      intro e k u h
      rcases List.mem_cons.mp h with rfl|x
      · exact ⟨(List.pairwise_cons.mp order).1 _ k,fun eq => absent (eq.symm ▸ k)⟩
      exact seen e (.tail _ k) _ x
    specialize z h
    rw [List.length_cons] at z ⊢
    omega

end Bridge.Clean.Distance.Online

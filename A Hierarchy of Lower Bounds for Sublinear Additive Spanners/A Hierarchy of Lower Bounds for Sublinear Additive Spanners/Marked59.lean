import Stage59
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)


variable {left : X → V} {right : Y → V} {A : Finset (X × Y)}
  (p : Label F ≃ X) (s : Label J ≃ Y) (B : Basis V left right A d r)

variable (K : Keys X Y V) (M : Matches B K)

include M in
theorem criticalIff {z u v} :
    K z u v ↔ allEdges B u v ∧ ¬ B.mask (fun i => i≠z) u v := by
  constructor
  · intro k
    have a := M.valid _ _ _ k
    have hit {x y} (w : Follows (allEdges B) (left z.1) (right z.2) d x y) : allEdges B x y := by
      obtain ⟨j,c,p⟩ := w
      obtain ⟨i,l,m,n,e⟩ := edgeAt (B.safe (fun _ => True) _ a trivial) p.1
      rw [M.order z a _ _ _ c m,M.order z a _ _ _ p n]
      exact e
    exact ⟨(M.occurs _ _ _ k).elim hit (fun w => B.sym _ _ _ (hit w)),
      fun m => ((M.cuts _ _ _).mp m).2 _ k rfl⟩
  rintro ⟨e,w⟩
  by_contra h
  exact w ((M.cuts _ _ _).mpr ⟨e,fun i k q => h (q ▸ k)⟩)

include M in
theorem exactSplit : splitMask B := by
  intro f g h u v e
  rw [M.cuts,M.cuts]
  by_cases x : ∃ z, K z u v
  · obtain ⟨z,w⟩ := x
    exact (h z).imp (fun k => ⟨e,fun _ a => (privateKey B K M w a).symm ▸ k⟩)
      (fun k => ⟨e,fun _ a => (privateKey B K M w a).symm ▸ k⟩)
  exact Or.inl ⟨e,fun z a => False.elim (x ⟨z,a⟩)⟩

open Hierarchy.High
theorem markedHost [Fintype V] {G : Graph V} {S T : Finset V} {c : ℕ} (g : Tall G γ)
    (hg : 0<γ) (hc : 0<c) (sep : Disjoint S T)
    (r : S.card*T.card*γ ≤ c*(kept G S T γ).card) (l : ℕ) :
    ∃ (U : Stage l γ 0 V ↥S ↥T) (key : ↥U.pairs → Sym2 V),
      U.B.mask (fun _ => True)=(keep G S T γ).adj ∧
      (kept G S T γ).card ≤ 2*(U.pairs.card*γ*(2*c)*γ) ∧
      (∀ z, key z ∈ route G S T γ z.val) ∧
      Matches U.B (fun z u v => ∃ w : ↥U.pairs, z=w.val ∧ s(u,v)=key w) := by
  obtain ⟨A,m,n,p⟩ := Terminal.select G S T γ g hc r
  obtain ⟨B,z,key,k,f⟩ := labelled G S T γ g A m p
  let a : ↥S ↪ V := ⟨Subtype.val,fun _ _ h => Subtype.ext h⟩
  let b : ↥T ↪ V := ⟨Subtype.val,fun _ _ h => Subtype.ext h⟩
  have s (x : ↥S) (y : ↥T) : a x≠b y := fun h =>
    Finset.disjoint_left.mp sep x.property ((show x.val=y.val from h).symm ▸ y.property)
  have eq : dist l γ 0=γ := by simp [dist]
  have w : ∃ C : Basis V a b A (dist l γ 0) ((2*l-1)^0), C.mask=B.mask := by
    rw [eq,pow_zero];exact ⟨B,rfl⟩
  refine ⟨first l hg a b s A B,key,?_,n,k,startMatch _ l hg a b s A B f⟩
  exact (congrFun (Classical.choose_spec w) (fun _ => True)).trans z

end Tower
end

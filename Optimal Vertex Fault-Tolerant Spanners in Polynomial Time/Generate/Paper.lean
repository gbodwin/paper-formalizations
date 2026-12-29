import Generate.Graph
noncomputable section
namespace PolynomialVFT.Generate
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Dense and sparse cases of the fast branch on p. 19. D bounds log_f n. -/
theorem polynomial (G : SimpleGraph V) (rank : V ≃ Fin (Fintype.card V))
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (k f D : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hd : 1 ≤ D) (hpoly : Fintype.card V ≤ f^D) :
    (¬Dense G f ∧ Result G G w k f 1) ∨
    (Dense G f ∧ Certified G w rank k f (2*D) D (8*D*f) (fastPlan f D)) := by
  rcases deterministic_from_52 G rank w hw k f D hk hf hd hpoly with h|⟨hg,p,hp,rest⟩
  · exact .inl h
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨ep,_,_,pkg,ev⟩ := rest
  subst p
  refine .inr ⟨hg,certified hk hf hd hg pkg (e:=serial (search (4*f*D)).1) ⟨rfl,?_⟩ (ready_fast hf hd)⟩
  intro j x
  exact congrArg Prod.fst (ev j x)

/-- General branch of Theorem 1.2 with the δ = 2 instance on p. 19. -/
theorem all_faults (G : SimpleGraph V) (rank : V ≃ Fin (Fintype.card V))
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (k f : ℕ) (hk : 1 ≤ k) (hf : 1 ≤ f) :
    (¬Dense G f ∧ Result G G w k f 1) ∨
    (Dense G f ∧ Certified G w rank k f 2 (depth V)
      (1048576*(8*f)^4*(depth V)^2) (general f (depth V))) := by
  let : NeZero (8*f) := ⟨by omega⟩
  rcases deterministic_from_51 G rank w hw k f hk hf with h|⟨hg,p,r,hp,hr,rest⟩
  · exact .inl h
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨_,_,ep,er,pkg,ev⟩ := rest
  subst p r
  have hl : 1 ≤ depth V := by unfold depth; omega
  refine .inr ⟨hg,certified hk hf hl hg pkg (e:=index _ _) ⟨rfl,?_⟩ (ready_general hf hl)⟩
  intro j x
  exact (recover _ _ _ _ j _).trans (ev j x)

end PolynomialVFT.Generate

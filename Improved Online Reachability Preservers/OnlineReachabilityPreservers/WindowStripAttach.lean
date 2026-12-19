import OnlineReachabilityPreservers.WindowStripPort

/-! Attaching the terminal rows. Every path into a terminal consists
of ordinary steps followed by exactly one terminal row. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.WindowStrip.Pattern
open Layout
variable {N t d : ℕ} [NeZero d] [Nontrivial (ZMod d)] (p : Pattern N t)

abbrev Vertex (N t d : ℕ) [Nontrivial (ZMod d)] := Vtx N d ⊕ Target N t d
abbrev Index (d : ℕ) [Nontrivial (ZMod d)] := Row N d ⊕ p.Port d

inductive Link : p.Index d → Vertex N t d → Vertex N t d → Prop
  | old {i x y} (s : Layout.Step i x y) : Link (.inl i) (.inl x) (.inl y)
  | last (e : p.Port d) : Link (.inr e) (.inl (p.start e)) (.inr (p.finish e))

def core : Vertex N t d → Vtx N d := Sum.elim id (fun _ => mark (spine 0) 1)

def origin : p.Index d → Row N d := Sum.elim id (fun _ => .inl 1)

variable {p} {i : p.Index d} {x y : Vertex N t d}

theorem Link.left (h : p.Link i x y) : x = .inl (core x) := by cases h <;> rfl

theorem Link.back (h : p.Link i x y) (ordinary : y = .inl (core y)) :
    i = .inl (p.origin i) ∧ Step (p.origin i) (core x) (core y) := by
  cases h with
  | old s => exact ⟨rfl,s⟩
  | last => contradiction

variable {k : ℕ} (b : Bridge (@Link N t d _ _ p) k)

theorem vertex_core (i : Fin (k+1)) : b.vertex i.castSucc = .inl (core (b.vertex i.castSucc)) :=
  (b.arcStep i).left

theorem core_prefix (i : Fin (k+1)) :
    StripWalk i.val (core (b.vertex 0)) (core (b.vertex i.castSucc)) := by
  induction i using Fin.induction with
  | zero => rw [Fin.castSucc_zero];exact .nil _
  | succ i ih =>
    have h := b.arcStep i.castSucc
    rw [Fin.succ_castSucc] at h
    exact .next ih (h.back (vertex_core b i.succ)).2

theorem old_river (short : k+2 ≤ 6)
    (endOld : b.vertex (Fin.last _) = .inl (core (b.vertex (Fin.last _)))) : False := by
  have all (i) : b.vertex i = .inl (core (b.vertex i)) := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨u,rfl⟩|rfl
    · exact vertex_core b u
    exact endOld
  have steps (i) := (b.arcStep i).back (all _)
  have river := b.riverStep.back endOld
  let bad : Bridge (@Step N d _ _) k := by
    refine ⟨core ∘ b.vertex,p.origin ∘ b.arc,p.origin b.river,?_,?_,?_,river.2,fun i => (steps i).2⟩
    · intro i j e
      exact b.distinctVertices ((all i).trans ((congrArg Sum.inl e).trans (all j).symm))
    · intro i j e
      exact b.distinctArcs ((steps i).1.trans ((congrArg Sum.inl e).trans (steps j).1.symm))
    intro i e
    exact b.river_ne_arc i (river.1.trans ((congrArg Sum.inl e).trans (steps i).1.symm))
  exact (bridgeFree N d short).false bad

theorem classify {i : p.Index d} {x y : Vertex N t d} (h : p.Link i x y) :
    y = .inl (core y) ∨ ∃ e, i = .inr e ∧ x = .inl (p.start e) ∧ y = .inr (p.finish e) := by
  cases h with
  | old => exact .inl rfl
  | last e => exact .inr ⟨e,rfl,rfl,rfl⟩

theorem precedence (short : k+2 ≤ 6) :
    ∃ e f, b.river = Sum.inr e ∧ b.arc (Fin.last _) = Sum.inr f ∧
      ¬ (f : p.Port d).2.1 ≤ (e : p.Port d).2.1 := by
  obtain ⟨e,r,start,last⟩ := (classify b.riverStep).resolve_left (old_river b short)
  have h := b.arcStep (Fin.last _)
  rw [Fin.succ_last] at h
  rcases classify h with old|⟨f,a,atF,sink⟩
  · exact (old_river b short old).elim
  refine ⟨e,f,r,a,fun le => ?_⟩
  have path := core_prefix b (Fin.last _)
  rw [start,atF] at path
  have eq := p.end_route (show k ≤ 4 by omega)
    (show StripWalk k (p.start e) (p.start f) from path)
    (Sum.inr.inj (last.symm.trans sink)) le
  exact b.river_ne_arc (Fin.last _) (r.trans ((congrArg Sum.inr eq).trans a.symm))

end OnlineReachabilityPreservers.WindowStrip.Pattern

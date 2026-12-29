import Switch.Shell
namespace VeryFaulty.Unit.Switch
open Finset
variable {V R D C : Type} [Fintype V] [Fintype C]
    (G : Edges V) (O : R → Edges V) (c : D → C) (r : D → R)
open scoped Classical in
noncomputable def mask (z : D → Bool) (k : C) (i : R) :=
  decide (∀ d, c d = k → r d = i → z d = true)
noncomputable def many (z : D → Bool) : Edges (C × V) := by
  classical
  exact univ.filter fun (u,v) => u.1 = v.1 ∧
    (u.2,v.2) ∈ pruning G O (mask c r z u.1)
variable {G O c r} {z : D → Bool}
theorem many_mem {x y : C × V} : (x,y) ∈ many G O c r z ↔ x.1 = y.1 ∧
    (x.2,y.2) ∈ pruning G O (mask c r z x.1) := by simp [many]

theorem many_clean (a : ∀ b, Clean (pruning G O b)) : Clean (many G O c r z) := by
  intro x y e f
  obtain ⟨h,p⟩ := many_mem.mp e
  have q := (many_mem.mp f).2
  rw [← h] at q
  exact a _ p q

theorem many_short {x y : V} {k : C} {l : ℕ}
    (p : Walk (pruning G O (mask c r z k)) one x y l) :
    Walk (many G O c r z) one (k,x) (k,y) l :=
  walk_map p (Prod.mk k) (fun _ _ e => many_mem.mpr ⟨rfl,e⟩)

theorem many_pull {x y : C × V} {l : ℕ} (p : Walk (many G O c r z) one x y l) :
    x.1 = y.1 ∧ Walk (pruning G O (mask c r z x.1)) one x.2 y.2 l := by
  induction p with
  | nil => exact ⟨rfl,.nil⟩
  | forward _ e ih =>
    obtain ⟨a,b⟩ := many_mem.mp e
    rw [← ih.1] at b
    exact ⟨ih.1.trans a,ih.2.forward b⟩
  | backward _ e ih =>
    obtain ⟨a,b⟩ := many_mem.mp e
    rw [a,← ih.1] at b
    exact ⟨ih.1.trans a.symm,ih.2.backward b⟩

theorem many_fixed (G : Edges V) (dj : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (inj : Function.Injective (fun d => (c d,r d))) : Fixed (many G O c r) := by
  classical
  intro x y
  have eq (b : D → Bool) : (x,y) ∈ many G O c r b ↔
      (x.1 = y.1 ∧ (x.2,y.2) ∈ G) ∧ ∀ d, c d = x.1 → (x.2,y.2) ∈ O (r d) → b d = true := by
    simp only [many_mem,pruning,mem_filter,mask,decide_eq_true_eq]
    exact ⟨fun ⟨a,h,f⟩ => ⟨⟨a,h⟩,fun d k e => f _ e d k rfl⟩,
      fun ⟨⟨a,h⟩,f⟩ => ⟨a,h,fun i e d k q => f d k (q.symm ▸ e)⟩⟩
  by_cases a : x.1 = y.1 ∧ (x.2,y.2) ∈ G
  · by_cases b : ∃ d, c d = x.1 ∧ (x.2,y.2) ∈ O (r d)
    · obtain ⟨d,h,k⟩ := b
      refine .inr ⟨d,fun z => ?_⟩
      rw [eq]
      refine ⟨fun u => u.2 _ h k,fun u => ⟨a,fun e l p => ?_⟩⟩
      have : e = d := inj (Prod.ext (l.trans h.symm) (by
        by_contra n
        exact disjoint_left.mp (dj _ _ n) p k))
      exact this.symm ▸ u
    · exact .inl fun z => by
        rw [eq,eq]
        exact ⟨fun _ => ⟨a,fun _ _ _ => rfl⟩,fun _ =>
          ⟨a,fun d h k => (b ⟨d,h,k⟩).elim⟩⟩
  · exact .inl fun z => by rw [eq,eq]; simp [a]
end VeryFaulty.Unit.Switch

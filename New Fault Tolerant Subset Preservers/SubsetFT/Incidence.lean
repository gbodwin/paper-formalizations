import SubsetFT.Multiplicity
import SubsetFT.Detour
namespace SubsetFT.Select
open Review Directed Std Scale
variable {n : Nat} {s t x y z : Fin n} {G : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {p lastQ : Fin n → Fin n} {l : Hit.V n}

theorem offLCA (next : Next (Below G w s p) x y z)
    (xt : Below G w s p x t) (no : ¬ Below G w s p y t) :
    LCA (Below G w s p) x t z := by
  refine ⟨xt,next.1.trans next.2.2.1,?_⟩
  intro v vt vz
  rcases vz.compare next.2.2.1 with vy|yv
  · rcases next.1.compare vy with xv|vx
    · rcases next.2.2.2 _ xv vy with rfl|rfl
      · exact next.1.self
      exact False.elim (no vt)
    exact vx
  exact False.elim (no (yv.trans vt))

def steps (s : Fin n) : Hit.V n → Edges n
  | [] => []
  | u::r => (s,u) :: steps u r

theorem stepsLen (s : Fin n) (l : Hit.V n) : (steps s l).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons u l ih => simp [steps,ih]

theorem stepsMem {u v : Fin n} (e : Arc s l u v) : (u,v) ∈ steps s l := by
  obtain ⟨i,j,h⟩ := e
  induction i generalizing s l with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at h
    rw [h.1,h.2,steps]
    exact List.mem_cons_self
  | cons a i ih =>
    rw [List.cons_append,List.cons.injEq] at h
    cases l with
    | nil => simp at h
    | cons b l =>
      rw [steps]
      exact List.mem_cons_of_mem _ (ih h.2)

theorem leftoverEdges (pos : Positive G w) (un : Unique G w)
    (hp : Intersections (Below G w s p) lastQ) (S : Hit.V n) :
    ∃ E : Edges n, E.length ≤ n*height n ∧
      ∀ t, t ∈ S → ∀ x, LCA (Below G w s p) x t (lastQ x) →
        ∀ l, Pick (cut G (.vertex x)) w s t l → l.length ≤ n/S.length →
        ∀ u v, Arc s l u v → (u,v) ∈ E := by
  obtain ⟨D,k,r⟩ := claim22 pos hp S
  let F := fun (j : Fin n × Fin n) (E : Edges n) =>
    ∀ l, Pick (cut G (.vertex j.2)) w s j.1 l → l.length ≤ n/S.length → steps s l ⊆ E
  have each : ∀ j, ∃ E : Edges n, E.length ≤ n/S.length ∧ F j E := by
    intro j
    by_cases a : ∃ l, Pick (cut G (.vertex j.2)) w s j.1 l ∧ l.length ≤ n/S.length
    · obtain ⟨l,b,c⟩ := a
      exact ⟨steps s l,by rwa [stepsLen],fun m h _ => by rw [only un (cutSub _ _) h b];exact fun _ e => e⟩
    exact ⟨[],by simp,fun m h k => False.elim (a ⟨m,h,k⟩)⟩
  obtain ⟨E,h,v⟩ := bundle D F _ each
  refine ⟨E,?_,?_⟩
  · apply Nat.le_trans h
    apply Nat.le_trans (Nat.mul_le_mul_right _ k)
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  intro t ht x lca l a b i j e
  obtain ⟨_,sub,f⟩ := v (t,x) (r t ht x lca)
  exact sub (f l a b (stepsMem e))

def Patch (G : Rel n) (w : Cost n A) (s : Fin n) (p : Fin n → Fin n)
    (D E : Edges n) :=
  ∀ x, ∃ q, Out (cut G (.vertex x)) (tree (cut G (.vertex x)) q) w s ∧
    ∀ v z, (v,z) ∈ D → LCA (Below G w s p) x v z → (q v,v) ∈ E

theorem parents (pos : Positive G w) (s : Fin n) (p : Fin n → Fin n) (D : Edges n) :
    ∃ E : Edges n, E.length = D.length ∧ Patch G w s p D E := by
  classical
  have one : ∀ i : Fin n × Fin n, ∃ x, ∀ y, LCA (Below G w s p) y i.1 i.2 → x = y := by
    intro i
    by_cases h : ∃ x, LCA (Below G w s p) x i.1 i.2
    · obtain ⟨x,h⟩ := h
      exact ⟨x,fun _ k => lca_unique pos h k⟩
    exact ⟨s,fun y k => False.elim (h ⟨y,k⟩)⟩
  have trees := fun x => makeTree (G := cut G (.vertex x)) (w := w) (fun _ _ h => pos h.1) s
  let q := fun x => Classical.choose (trees x)
  refine ⟨D.map (fun i => (q (Classical.choose (one i)) i.1,i.1)),by simp,?_⟩
  intro x
  refine ⟨q x,Classical.choose_spec (trees x),?_⟩
  intro v z mem h
  exact List.mem_map.mpr ⟨_,mem,by rw [Classical.choose_spec (one (v,z)) x h]⟩

omit [Scale A] in
theorem incidence (hp : Intersections (Below G w s p) lastQ) :
    ∃ D : Edges n, D.length ≤ n*height n ∧
      ∀ x v, Below G w s p x v → (v,lastQ x) ∈ D := by
  let F := fun v (D : Edges n) => ∀ x, Below G w s p x v → (v,lastQ x) ∈ D
  have each : ∀ v, ∃ D : Edges n, D.length ≤ height n ∧ F v D := by
    intro v
    obtain ⟨Z,k,r⟩ := hp v
    exact ⟨Z.map (Prod.mk v),by simpa,fun x h => List.mem_map.mpr ⟨_,r _ h,rfl⟩⟩
  obtain ⟨D,k,r⟩ := bundle (List.finRange n) F _ each
  refine ⟨D,by simpa using k,?_⟩
  intro x v h
  obtain ⟨_,sub,f⟩ := r v (List.mem_finRange _)
  exact sub (f x h)
end SubsetFT.Select

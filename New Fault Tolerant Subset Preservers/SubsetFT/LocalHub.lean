import SubsetFT.Tail
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {s t x y u v : Fin n} {G : Rel n} {p : Fin n → Fin n}
variable {a b c : A} {w : Cost n A} {H : Edges n} {X S W : Hit.V n}

theorem trees (pos : Positive G w) (z : Fin n) (W : Hit.V n) :
    ∃ B : Edges n, B.length ≤ 2*W.length ∧ Base (inside G W) w z B := by
  obtain ⟨p,out⟩ := makeTree (G := inside G W) (w := w) (fun _ _ e => pos e.1) z
  obtain ⟨q,back⟩ := makeReverse (G := inside G W) (w := w) (fun _ _ e => pos e.1) z
  refine ⟨W.map (fun v => (p v,v)) ++ W.map (fun u => (u,q u)),
    by simp;omega,⟨_,out,?_⟩,_,back,?_⟩
  · rintro i j ⟨e,rfl⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j,e.2.2,rfl⟩)
  · rintro i j ⟨e,rfl⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i,e.2.1,rfl⟩)

theorem visited {G : Rel n} {W : Hit.V n} {u v z : Fin n} {a : A}
    (pos : a ≠ 0) (h : Through (inside G W) w u v a z) : z ∈ W := by
  obtain ⟨_,_,l,r,rfl⟩ := h
  cases l with
  | step _ e => exact e.2.2
  | nil =>
    cases r.flip with
    | nil => exact False.elim (pos (Scale.add_zero 0))
    | step _ e => exact e.2.1

theorem localRecord {G : Rel n} {W : Hit.V n} {u v : Fin n} {a : A}
    (pos : Positive G w) (h : Best G w u v a) (q : Walk (inside G W) w u v a) :
    ∃ V : Hit.V n, V.Nodup ∧ (∀ z, z ∈ V → z ∈ W ∧ Through (inside G W) w u v a z) ∧
      ∃ U : Edges n, U.length ≤ V.length ∧ Walk (keep G U) w u v a := by
  by_cases eq : a = 0
  · have same := walkZero pos h.1 (by rw [eq]; exact le_refl _)
    subst v a
    exact ⟨[],by simp,by simp,[],Nat.le_refl _,.nil⟩
  have opt : Best (inside G W) w u v a :=
    ⟨q,fun _ p => h.2 (p.mono (fun _ _ e => e.1))⟩
  obtain ⟨V,nd,ok,U,lu,r⟩ := recordPath (fun _ _ e => pos e.1) opt
  exact ⟨V,nd,fun z hz => ⟨visited eq (ok z hz),ok z hz⟩,
    U,lu,r.mono (fun _ _ e => ⟨e.1.1,e.2⟩)⟩

theorem enlarge {G : Rel n} {W X : Hit.V n} {u v z : Fin n} {a : A} {B : Edges n}
    (sub : W ⊆ X) (base : Base (inside G X) w z B)
    (opt : Best G w u v a) (hit : Through (inside G W) w u v a z) :
    Walk (keep G B) w u v a := by
  obtain ⟨b,c,l,r,rfl⟩ := hit
  have inc : Sub (inside G W) (inside G X) := fun _ _ e => ⟨e.1,sub e.2.1,sub e.2.2⟩
  have h : Best (inside G X) w u v (b+c) :=
    ⟨(l.append r).mono inc,fun _ q => opt.2 (q.mono (fun _ _ e => e.1))⟩
  exact (hubWalk base h ⟨_,_,l.mono inc,r.mono inc,rfl⟩).mono (fun _ _ e => ⟨e.1.1,e.2⟩)

end SubsetFT.Path

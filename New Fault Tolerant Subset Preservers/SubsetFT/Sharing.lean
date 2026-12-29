import SubsetFT.Neighborhood
namespace SubsetFT.Multi
open Directed Rect Sharp
variable {n : Nat} {C : Type}

theorem visited {G : Rel n} {W : Hit.V n} {u v z : Fin n} {a : Nat}
    (pos : a ≠ 0) (h : Through (inside G W) (unit n) u v a z) : z ∈ W := by
  obtain ⟨_,_,l,r,rfl⟩ := h
  cases l with
  | step _ e => exact e.2.2
  | nil =>
    cases r.flip with
    | nil => exact False.elim (pos rfl)
    | step _ e => exact e.2.1

theorem localRecord {G : Rel n} {W : Hit.V n} {u v : Fin n} {a : Nat}
    (h : Best G (unit n) u v a) (w : Walk (inside G W) (unit n) u v a) :
    ∃ V : Hit.V n, V.Nodup ∧ (∀ z, z ∈ V → z ∈ W ∧ Through (inside G W) (unit n) u v a z) ∧
      ∃ U : Edges n, U.length ≤ V.length ∧ Walk (keep G U) (unit n) u v a := by
  by_cases eq : a = 0
  · have same := walkZero (positive G) h.1 (Nat.le_of_eq eq)
    subst v a
    exact ⟨[],by simp,by simp,[],Nat.le_refl _,.nil⟩
  have opt : Best (inside G W) (unit n) u v a :=
    ⟨w,fun _ p => h.2 (p.mono (fun _ _ e => e.1))⟩
  obtain ⟨V,nd,ok,U,lu,r⟩ := recordPath (positive _) opt
  exact ⟨V,nd,fun z hz => ⟨visited eq (ok z hz),ok z hz⟩,
    U,lu,r.mono (fun _ _ e => ⟨e.1.1,e.2⟩)⟩

theorem enlarge {G : Rel n} {W X : Hit.V n} {u v z : Fin n} {a : Nat} {B : Edges n}
    (sub : W ⊆ X) (base : Base (inside G X) (unit n) z B)
    (opt : Best G (unit n) u v a) (hit : Through (inside G W) (unit n) u v a z) :
    Walk (keep G B) (unit n) u v a := by
  obtain ⟨b,c,l,r,rfl⟩ := hit
  have inc : Sub (inside G W) (inside G X) := fun _ _ e => ⟨e.1,sub e.2.1,sub e.2.2⟩
  have h : Best (inside G X) (unit n) u v (b+c) :=
    ⟨(l.append r).mono inc,fun _ q => opt.2 (q.mono (fun _ _ e => e.1))⟩
  exact (hubWalk base h ⟨_,_,l.mono inc,r.mono inc,rfl⟩).mono (fun _ _ e => ⟨e.1.1,e.2⟩)

noncomputable def fee (F : Frame n) (L : Nat) (i : Fin n × Fin n) := (F.bill L i.1).length

theorem sharing [DecidableEq C] (f : Frame n) (L : Nat) (E : Edges n) (colors : List C)
    (J : C → Rel n) (F : Fin n × Fin n → Edges n → Prop) (D : Nat) (pd : 0 < D)
    (jobs : ∀ i, i ∈ E → ∃ c, c ∈ colors ∧ Local (J c) (unit n) (f.patch L i.1) (F i)) :
    ∃ B : Edges n, B.length * D ≤ colors.length * (height n*n) * D * D +
        2*(E.map (fee f L)).sum + E.length * 2 * D ∧
      ∀ i, i ∈ E → ∃ U, U ⊆ B ∧ F i U := by
  classical
  let Pool := cross colors (cross (List.range (height n)) (List.finRange n))
  let treeAt := fun (z : C × Nat × Fin n) => localTrees (J z.1) z.2.2 (f.pool L z.2.1 z.2.2)
  let H := fun z => Classical.choose (treeAt z)
  let P := fun (i : Fin n × Fin n) (B : Edges n) (W : List (C × Nat × Fin n)) =>
    W.Nodup ∧ W ⊆ Pool ∧ (∃ U : Edges n, U.length ≤ W.length ∧ F i (B ++ U)) ∧
      ∀ z, z ∈ W → (H z).length ≤ 2*fee f L i ∧ F i (B ++ H z)
  have pick : ∀ i, ∃ b : Edges n × List (C × Nat × Fin n), b.1.length ≤ 2 ∧
      (i ∈ E → P i b.1 b.2) := by
    intro i
    by_cases hi : i ∈ E
    · obtain ⟨c,hc,B,u,v,a,lb,best,w,k⟩ := jobs i hi
      obtain ⟨V,nd,ok,U,lu,r⟩ := localRecord best w
      refine ⟨(B,V.map (fun z => (c,f.row i.1,z))),lb,fun _ => ⟨?_,?_,⟨U,by simpa,k U r⟩,?_⟩⟩
      · apply List.pairwise_map.mpr
        exact List.Pairwise.imp (fun ne e => ne (congrArg (fun z => z.2.2) e)) nd
      · intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact cross_mem.mpr ⟨hc,cross_mem.mpr ⟨List.mem_range.mpr
          (tier_bound (Frame.patch_mem.mp (ok y hy).1).1),List.mem_finRange _⟩⟩
      · intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        obtain ⟨sub,len⟩ := Frame.sandwich (ok y hy).1
        have h := Classical.choose_spec (treeAt (c,f.row i.1,y))
        exact ⟨Nat.le_trans h.1 (Nat.mul_le_mul_left 2 len),k _ (enlarge sub h.2 best (ok y hy).2)⟩
    · exact ⟨([],[]),by simp,fun e => False.elim (hi e)⟩
  let A' := fun i => (Classical.choose (pick i)).1
  let W := fun i => (Classical.choose (pick i)).2
  have k : ∀ i, i ∈ E → P i (A' i) (W i) := fun i => (Classical.choose_spec (pick i)).2
  obtain ⟨B,len,h⟩ := localPack (fee f L) E W Pool (fun i U => F i (A' i ++ U)) D pd
    (fun i hi => ⟨(k i hi).1,(k i hi).2.1,(k i hi).2.2.1⟩)
    (fun z _ => ⟨H z,fun i hi hz => (k i hi).2.2.2 _ hz⟩)
  refine ⟨B ++ E.flatMap A',?_,?_⟩
  · unfold Pool at len
    rw [cross_len,cross_len,List.length_range,List.length_finRange] at len
    rw [List.length_append,Nat.add_mul,List.length_flatMap]
    exact Nat.add_le_add len (Nat.mul_le_mul_right D
      (sumBound E _ 2 (fun i _ => (Classical.choose_spec (pick i)).1)))
  intro i hi
  obtain ⟨U,sub,r⟩ := h i hi
  refine ⟨_,?_,r⟩
  intro e he
  rcases List.mem_append.mp he with a|b
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,a⟩)
  · exact List.mem_append_left _ (sub b)
end SubsetFT.Multi

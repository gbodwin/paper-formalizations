import SubsetFT.LocalHub
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {s t x y u v : Fin n} {G : Rel n} {p : Fin n → Fin n}
variable {a b c : A} {w : Cost n A} {H : Edges n} {X S W : Hit.V n}

variable {C : Type}
def ServiceAt (G : Rel n) (w : Cost n A) (W : Hit.V n) (F : Edges n → Prop) :=
  ∃ B : Edges n, B.length ≤ 3 ∧ ∃ u v a, Best G w u v a ∧
    Walk (inside G W) w u v a ∧ ∀ U, Walk (keep G U) w u v a → F (B ++ U)

theorem share [DecidableEq C] (W : Hit.V n) (district pool : Fin n → Hit.V n)
    (fee : Fin n × Fin n → Nat) (E : Edges n) (colors : List C)
    (J : C → Rel n) (F : Fin n × Fin n → Edges n → Prop) (D : Nat) (pd : 0 < D)
    (pos : ∀ c, Positive (J c) w)
    (bounds : ∀ i, i ∈ E → ∀ z, z ∈ district i.1 →
      z ∈ W ∧ district i.1 ⊆ pool z ∧ (pool z).length ≤ fee i)
    (jobs : ∀ i, i ∈ E → ∃ c, c ∈ colors ∧ ServiceAt (J c) w (district i.1) (F i)) :
    ∃ B : Edges n, B.length * D ≤ colors.length * W.length * D * D +
        2*(E.map fee).sum + E.length * 3 * D ∧
      ∀ i, i ∈ E → ∃ U, U ⊆ B ∧ F i U := by
  classical
  let Pool := cross colors W
  let treeAt := fun (z : C × Fin n) => trees (pos z.1) z.2 (pool z.2)
  let H := fun z => Classical.choose (treeAt z)
  let P := fun (i : Fin n × Fin n) (B : Edges n) (W : List (C × Fin n)) =>
    W.Nodup ∧ W ⊆ Pool ∧ (∃ U : Edges n, U.length ≤ W.length ∧ F i (B ++ U)) ∧
      ∀ z, z ∈ W → (H z).length ≤ 2*fee i ∧ F i (B ++ H z)
  have pick : ∀ i, ∃ b : Edges n × List (C × Fin n), b.1.length ≤ 3 ∧
      (i ∈ E → P i b.1 b.2) := by
    intro i
    by_cases hi : i ∈ E
    · obtain ⟨c,hc,B,lb,u,v,a,best,w,k⟩ := jobs i hi
      obtain ⟨V,nd,ok,U,lu,r⟩ := localRecord (pos c) best w
      refine ⟨(B,V.map (fun z => (c,z))),lb,fun _ => ⟨?_,?_,⟨U,by simpa,k U r⟩,?_⟩⟩
      · apply List.pairwise_map.mpr
        exact List.Pairwise.imp (fun ne e => ne (congrArg (fun z => z.2) e)) nd
      · intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact cross_mem.mpr ⟨hc,(bounds i hi y (ok y hy).1).1⟩
      · intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        obtain ⟨sub,len⟩ := (bounds i hi y (ok y hy).1).2
        have h := Classical.choose_spec (treeAt (c,y))
        exact ⟨Nat.le_trans h.1 (Nat.mul_le_mul_left 2 len),k _ (enlarge sub h.2 best (ok y hy).2)⟩
    · exact ⟨([],[]),by simp,fun e => False.elim (hi e)⟩
  let A' := fun i => (Classical.choose (pick i)).1
  let W := fun i => (Classical.choose (pick i)).2
  have k : ∀ i, i ∈ E → P i (A' i) (W i) := fun i => (Classical.choose_spec (pick i)).2
  obtain ⟨B,len,h⟩ := localPack (fee) E W Pool (fun i U => F i (A' i ++ U)) D pd
    (fun i hi => ⟨(k i hi).1,(k i hi).2.1,(k i hi).2.2.1⟩)
    (fun z _ => ⟨H z,fun i hi hz => (k i hi).2.2.2 _ hz⟩)
  refine ⟨B ++ E.flatMap A',?_,?_⟩
  · unfold Pool at len
    rw [cross_len] at len
    rw [List.length_append,Nat.add_mul,List.length_flatMap]
    exact Nat.add_le_add len (Nat.mul_le_mul_right D
      (sumBound E _ 3 (fun i _ => (Classical.choose_spec (pick i)).1)))
  intro i hi
  obtain ⟨U,sub,r⟩ := h i hi
  refine ⟨_,?_,r⟩
  intro e he
  rcases List.mem_append.mp he with a|b
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,a⟩)
  · exact List.mem_append_left _ (sub b)
end SubsetFT.Path

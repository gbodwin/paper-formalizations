import SubsetFT.Traffic
namespace SubsetFT.Directed
open Std Scale
variable {n : Nat} {I C : Type}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {G : Rel n} {u v : Fin n} {a : A}

def Through (G : Rel n) (w : Cost n A) (u v : Fin n) (a : A) (z : Fin n) :=
  ∃ b c, Walk G w u z b ∧ Walk G w z v c ∧ a = b+c

theorem recordPath (pos : Positive G w) (h : Best G w u v a) :
    ∃ V : Hit.V n, V.Nodup ∧ (∀ z, z ∈ V → Through G w u v a z) ∧
      ∃ U : Edges n, U.length ≤ V.length ∧ Walk (keep G U) w u v a := by
  have q := h.1
  induction q with
  | nil => exact ⟨[],by simp,by simp,[],Nat.le_refl _,.nil⟩
  | @step x y d p e ih =>
    have k : Best G w u x d := ⟨p,fun _ r => (shift _ _ _).mp (h.2 (.step r e))⟩
    obtain ⟨V,nd,ok,U,len,r⟩ := ih k
    refine ⟨y::V,List.nodup_cons.mpr ⟨?_,nd⟩,?_,(x,y)::U,Nat.succ_le_succ len,
      .step (r.mono (fun _ _ f => ⟨f.1,List.mem_cons_of_mem _ f.2⟩)) ⟨e,List.mem_cons_self⟩⟩
    · intro mem
      obtain ⟨b,c,left,right,eq⟩ := ok y mem
      have le := le_trans (h.2 left) (grow (right.ge pos))
      rw [← eq] at le
      exact pos e (leftShift.mp (show d+w x y ≤ d+0 by rwa [add_zero]))
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ⟨_,0,h.1,.nil,(add_zero _).symm⟩
      obtain ⟨b,c,l,t,eq⟩ := ok z m
      exact ⟨_,_,l,.step t e,by rw [eq,assoc]⟩

theorem hubWalk {B : Edges n} {z : Fin n} (base : Base G w z B)
    (h : Best G w u v a) (th : Through G w u v a z) :
    Walk (keep G B) w u v a := by
  obtain ⟨⟨_,out,ct⟩,_,back,cr⟩ := base
  obtain ⟨b,c,l,r,rfl⟩ := th
  exact ((back.2 (h.left l r)).mono (fun _ _ e => ⟨back.1 e,cr _ _ e⟩)).append
    ((out.2 (h.right l r)).mono (fun _ _ e => ⟨out.1 e,ct _ _ e⟩))

/-- The base is shared. Each request needs at most two connectors and one
shortest middle path inside a common graph of its class. -/
def Service (G : Rel n) (w : Cost n A) (F : Edges n → Prop) :=
  ∃ (B : Edges n) (u v : Fin n) (a : A), B.length ≤ 2 ∧ Best G w u v a ∧
    ∀ U, Walk (keep G U) w u v a → F (B ++ U)

theorem batch [DecidableEq C] (E : List I) (colors : List C) (J : C → Rel n)
    (F : I → Edges n → Prop) (D : Nat) (pd : 0 < D)
    (pos : ∀ c, Positive (J c) w)
    (jobs : ∀ i, i ∈ E → ∃ c, c ∈ colors ∧ Service (J c) w (F i)) :
    ∃ B : Edges n, B.length * D ≤ colors.length * n * D * D +
        E.length * (2*n) + E.length * 2 * D ∧
      ∀ i, i ∈ E → ∃ U, U ⊆ B ∧ F i U := by
  classical
  let Pool := cross colors (List.finRange n)
  let H := fun (z : C × Fin n) => Classical.choose (bothTrees (pos z.1) z.2)
  let P := fun (i : I) (B : Edges n) (W : List (C × Fin n)) =>
    W.Nodup ∧ W ⊆ Pool ∧ (∃ U : Edges n, U.length ≤ W.length ∧ F i (B ++ U)) ∧
      ∀ z, z ∈ W → F i (B ++ H z)
  have pick : ∀ i, ∃ b : Edges n × List (C × Fin n), b.1.length ≤ 2 ∧
      (i ∈ E → P i b.1 b.2) := by
    intro i
    by_cases hi : i ∈ E
    · obtain ⟨c,hc,B,u,v,a,lb,best,k⟩ := jobs i hi
      obtain ⟨V,nd,ok,U,lu,r⟩ := recordPath (pos c) best
      refine ⟨(B,V.map (fun z => (c,z))),lb,fun _ => ⟨?_,?_,⟨U,by simpa,k U r⟩,?_⟩⟩
      · apply List.pairwise_map.mpr
        exact List.Pairwise.imp (fun ne e => ne (congrArg Prod.snd e)) nd
      · intro z hz
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
        exact cross_mem.mpr ⟨hc,List.mem_finRange _⟩
      · intro z hz
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
        exact k _ (hubWalk (Classical.choose_spec (bothTrees (pos c) y)).2 best (ok y hy))
    · exact ⟨([],[]),by simp,fun e => False.elim (hi e)⟩
  let A' := fun i => (Classical.choose (pick i)).1
  let W := fun i => (Classical.choose (pick i)).2
  have k : ∀ i, i ∈ E → P i (A' i) (W i) := fun i => (Classical.choose_spec (pick i)).2
  obtain ⟨B,len,h⟩ := pack E W Pool (fun i U => F i (A' i ++ U)) D pd
    (fun i hi => ⟨(k i hi).1,(k i hi).2.1,(k i hi).2.2.1⟩)
    (fun z _ => ⟨H z,(Classical.choose_spec (bothTrees (pos z.1) z.2)).1,
      fun i hi hz => (k i hi).2.2.2 _ hz⟩)
  refine ⟨B ++ E.flatMap A',?_,?_⟩
  · unfold Pool at len
    rw [cross_len,List.length_finRange] at len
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
end SubsetFT.Directed

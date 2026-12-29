import SubsetFT.ChosenHubs
namespace SubsetFT.Uniform
open Std Scale Rect Select
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {n L : Nat} {G : Rel n} {w : Cost n A}
variable {R : Hit.V n} {B : Edges n}

theorem perPair (pos : Positive G w) (proj : projects G (unit n) w)
    (hub : Hubs G w R B) (hit : Splits G w L R) (s t : Fin n) :
    ∃ D : Edges n, D.length ≤ extra L ∧
      ∀ f, single true true f → Supports G (refineCost w) s t f (D ++ B) := by
  by_cases ex : ∃ d, Walk G (refineCost w) s t d
  · obtain ⟨_,p⟩ := ex
    obtain ⟨a,h⟩ := shortest (positiveRef pos) p
    obtain ⟨A,la,k⟩ := storeEnds pos hub hit s t .ok trivial
    obtain ⟨b,r,le⟩ := k a ⟨_,h.1.mono (fun _ _ e => ⟨e,trivial⟩),le_refl _⟩
    have z := r.mono (cutSub _ _)
    have eq : b = a := le_antisymm le (h.2 (z.mono (fun _ _ e => e.1)))
    subst b
    obtain ⟨V,lv,test⟩ := ends (fun _ _ e => e.1) z (fewHops proj (fun _ _ e => e) h) L
    obtain ⟨M,lm,add⟩ := bundle V
      (fun x D => Supports G (refineCost w) s t (.vertex x) (D ++ B)) (2*L)
      (fun x => storeEnds pos hub hit s t (.vertex x) rfl)
    have sub : A ++ B ⊆ (A ++ M) ++ B := by
      intro e he
      exact List.mem_append.mpr ((List.mem_append.mp he).imp (List.mem_append_left _) id)
    refine ⟨A ++ M,?_,?_⟩
    · have := Nat.mul_le_mul_right (2*L) lv
      rw [List.length_append]; unfold extra; omega
    intro f hf
    cases f with
    | ok => exact k.more sub
    | edge _ _ => simp [single] at hf
    | pair _ _ => simp [single] at hf
    | vertex x =>
      by_cases mem : x ∈ V
      · obtain ⟨D,subD,hD⟩ := add _ mem
        apply hD.more
        intro e he
        exact List.mem_append.mpr ((List.mem_append.mp he).imp
          (fun j => List.mem_append_right _ (subD j)) id)
      rintro c ⟨d,q,kd⟩
      have ad := h.2 (q.mono (cutSub _ _))
      by_cases healthy : Walk (cut (keep G (A ++ B)) (.vertex x)) (refineCost w) s t a
      · exact ⟨_,healthy.mono (expand sub),le_trans ad kd⟩
      have far := (test x mem).resolve_left healthy
      obtain ⟨i,j,l,_,e⟩ := split_walk (x := x) z
        (fun u v g bad => vertexMark x u v (fun h => bad ⟨g,h⟩)) healthy
      obtain ⟨b',h'⟩ := shortest (fun _ _ e => positiveRef pos e.1) q
      have ab := (fewHops proj (fun _ _ e => e) h).2 (hops (h'.1.mono (cutSub _ _)))
      rw [e] at ab
      change i.hops+j.hops ≤ b'.hops at ab
      have long : L < b'.hops := by
        apply Nat.lt_of_not_ge
        intro small
        exact far.1 ⟨_,(hops l).mono (fun _ _ e => e.1),by omega⟩
      obtain ⟨_,w,le⟩ := farRoute pos proj hub hit h' far long
      exact ⟨_,w.mono (expand (fun _ E => List.mem_append_right _ E)),
        le_trans le (le_trans (h'.2 q) kd)⟩
  · refine ⟨[],Nat.zero_le _,?_⟩
    rintro f _ _ ⟨_,q,_⟩
    exact False.elim (ex ⟨_,q.mono (cutSub _ _)⟩)

theorem rectangle (pos : Positive G w) (proj : projects G (unit n) w)
    (hub : Hubs G w R B) (hit : Splits G w L R) (S T : Hit.V n) :
    ∃ D : Edges n, D.length ≤ S.length*T.length*extra L ∧
      Preserves G (keep G (D ++ B)) (refineCost w) (productPairs S T) (single true true) := by
  let F := fun (p : Fin n × Fin n) (D : Edges n) =>
    ∀ f, single true true f → Supports G (refineCost w) p.1 p.2 f (D ++ B)
  obtain ⟨D,len,k⟩ := bundle (cross S T) F (extra L) (fun p => perPair pos proj hub hit p.1 p.2)
  rw [cross_len] at len
  refine ⟨D,len,preserves_of_route (fun _ _ e => e.1) ?_⟩
  intro f hf s t h
  obtain ⟨_,sub,j⟩ := k (s,t) (cross_mem.mpr h)
  apply (j f hf).more
  intro e he
  exact List.mem_append.mpr ((List.mem_append.mp he).imp (fun k => sub k) id)

def Regime (dir : Bool) (G : Rel n) (w : Cost n A) :=
  (dir = true → Unlabelled.DAG G) ∧
    (dir = false → (∀ x, ¬G x x) ∧ MetricSymm G w)

theorem core {dir : Bool} (pos : Positive G w)
    (mode : Regime dir G w)
    (U : Hit.V n) (nd : U.Nodup) :
    ∃ H, AtMost dir H (n*U.length*price dir n) ∧
      Preserves G H (refineCost w) (productPairs U U) (General dir) := by
  cases dir with
  | true =>
    obtain ⟨H,⟨D,cov,len⟩,h⟩ := Unlabelled.theorem33 (w := refineCost w)
      (fun _ _ e => nonneg (positiveRef pos) e) (mode.1 rfl) U nd
    exact ⟨H,⟨D,cov,by simpa only [price,ite_true,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
      using len⟩,h⟩
  | false =>
    obtain ⟨H,_,⟨D,cov,len⟩,h⟩ := Windows.theorem14 (w := refineCost w)
      (fun _ _ e => nonneg (positiveRef pos) e) (mode.2 rfl).1 (by
        obtain ⟨_,sy,eq⟩ := mode.2 rfl
        exact ⟨sy,fun i j => by unfold refineCost;rw [eq i j]⟩) U nd
    exact ⟨H,⟨D,cov,by simpa [price,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using len⟩,h⟩

theorem hubs {dir : Bool} (pos : Positive G w)
    (mode : Regime dir G w)
    (R : Hit.V n) :
    ∃ B : Edges n, B.length ≤ n*R.length*(2*price dir n+2) ∧ Hubs G w R B := by
  obtain ⟨U,nd,lu,sub⟩ := Rect.distinct R
  obtain ⟨H,⟨D,cov,len⟩,pr⟩ := core pos mode U nd
  obtain ⟨E,le,k⟩ := bundle R (Base G (refineCost w)) _ (bothTrees (positiveRef pos))
  let B := E ++ (D ++ D.map Prod.swap)
  refine ⟨B,?_,?_,?_⟩
  · have c := Nat.le_trans len (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n lu))
    unfold B
    rw [List.length_append,List.length_append,List.length_map,Nat.mul_add,
      Nat.mul_left_comm (n*R.length) 2,← Nat.mul_assoc R.length 2 n, Nat.mul_right_comm R.length 2 n] at *
    rw [Nat.mul_comm R.length n] at le
    omega
  · intro r hr
    obtain ⟨_,h,⟨T,o,u⟩,⟨W,i,v⟩⟩ := k r hr
    exact ⟨⟨T,o,fun x y e => List.mem_append_left _ (h (u x y e))⟩,
      ⟨W,i,fun x y e => List.mem_append_left _ (h (v x y e))⟩⟩
  · intro r z hr hz f hf b w
    have gen : General dir f := .inl (by cases f <;> simp [single] at *)
    obtain ⟨_,q,l⟩ := (pr.2 f gen r z ⟨sub hr,sub hz⟩ b).mp w
    refine ⟨_,q.mono ?_,l⟩
    intro x y e
    refine ⟨⟨pr.1 e.1,List.mem_append_right _ ?_⟩,e.2⟩
    rcases cov e.1 with h|⟨_,h⟩
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)
end SubsetFT.Uniform

import SubsetFT.Ends
import SubsetFT.OneLog
namespace SubsetFT.Rect
variable {n L : Nat} {G : Rel n} {R : Hit.V n} {B : Edges n}

def extra (L : Nat) := 2*L + (2*(L+1))*(2*L)

/-- Pick one optimum in the baseline subgraph. Only the first and last L+1
vertices of this particular walk need explicit end repairs. -/
theorem perPair (hub : Hubs G R B) (hit : Splits G (unit n) L R) (s t : Fin n) :
    ∃ D : Edges n, D.length ≤ extra L ∧
      ∀ f, single true true f → Supports G (unit n) s t f (D ++ B) := by
  by_cases ex : ∃ d, Walk G (unit n) s t d
  · obtain ⟨_,p⟩ := ex
    obtain ⟨a,h⟩ := shortest (positive G) p
    obtain ⟨A,la,k⟩ := storeEnds hub hit s t .ok trivial
    obtain ⟨b,r,le⟩ := k a ⟨_,h.1.mono (fun _ _ e => ⟨e,trivial⟩),Nat.le_refl _⟩
    have z := r.mono (cutSub _ _)
    have eq : b = a := Nat.le_antisymm le (h.2 (z.mono (fun _ _ e => e.1)))
    subst b
    obtain ⟨V,lv,test⟩ := ends (fun _ _ e => e.1) z h L
    obtain ⟨M,lm,add⟩ := bundle V
      (fun x D => Supports G (unit n) s t (.vertex x) (D ++ B)) (2*L)
      (fun x => storeEnds hub hit s t (.vertex x) rfl)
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
      by_cases healthy : Walk (cut (keep G (A ++ B)) (.vertex x)) (unit n) s t a
      · exact ⟨_,healthy.mono (expand sub),Nat.le_trans ad kd⟩
      have far := (test x mem).resolve_left healthy
      obtain ⟨i,j,l,_,e⟩ := split_walk (x := x) z
        (fun u v g bad => vertexMark x u v (fun h => bad ⟨g,h⟩)) healthy
      obtain ⟨b',h'⟩ := shortest (positive _) q
      have ab := h.2 (h'.1.mono (cutSub _ _))
      obtain ⟨_,w,le⟩ := farRoute hub hit h' far
        ⟨i,by omega,l.mono (fun _ _ e => e.1)⟩
      exact ⟨_,w.mono (expand (fun _ E => List.mem_append_right _ E)),
        Nat.le_trans le (Nat.le_trans (h'.2 q) kd)⟩
  · refine ⟨[],Nat.zero_le _,?_⟩
    rintro f _ _ ⟨_,q,_⟩
    exact False.elim (ex ⟨_,q.mono (cutSub _ _)⟩)

theorem rectangle (hub : Hubs G R B) (hit : Splits G (unit n) L R) (S T : Hit.V n) :
    ∃ D : Edges n, D.length ≤ S.length*T.length*extra L + B.length ∧
      Preserves G (keep G D) (unit n) (productPairs S T) (single true true) := by
  let F := fun (p : Fin n × Fin n) (D : Edges n) =>
    ∀ f, single true true f → Supports G (unit n) p.1 p.2 f (D ++ B)
  obtain ⟨D,len,k⟩ := bundle (cross S T) F (extra L) (fun p => perPair hub hit p.1 p.2)
  rw [cross_len] at len
  refine ⟨D ++ B,by rw [List.length_append]; omega,preserves_of_route (fun _ _ e => e.1) ?_⟩
  intro f hf s t h
  obtain ⟨_,sub,j⟩ := k (s,t) (cross_mem.mpr h)
  apply (j f hf).more
  intro e he
  exact List.mem_append.mpr ((List.mem_append.mp he).imp (fun k => sub k) id)

theorem distinct (xs : Hit.V n) :
    ∃ ys : Hit.V n, ys.Nodup ∧ ys.length ≤ xs.length ∧ xs ⊆ ys := by
  induction xs with
  | nil => exact ⟨[],by simp,Nat.le_refl _,fun _ e => e⟩
  | cons x xs ih =>
    obtain ⟨ys,nd,len,h⟩ := ih
    by_cases mem : x ∈ ys
    · refine ⟨ys,nd,by simp; omega,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|k
      · exact mem
      · exact h k
    · refine ⟨x::ys,List.nodup_cons.mpr ⟨mem,nd⟩,by simpa,?_⟩
      intro z hz
      exact List.mem_cons.mpr ((List.mem_cons.mp hz).imp id (fun k => h k))

def price (dir : Bool) (n : Nat) := if dir then 68*depth n else 320*(5+height n)

theorem core {dir : Bool} (mode : Mode dir G (unit n)) (simple : ∀ x, ¬G x x)
    (U : Hit.V n) (nd : U.Nodup) :
    ∃ H, AtMost dir H (n*U.length*price dir n) ∧
      Preserves G H (unit n) (productPairs U U) (General dir) := by
  cases dir with
  | true =>
    obtain ⟨H,⟨D,cov,len⟩,h⟩ := theorem33 (w := unit n)
      (fun _ _ _ => Nat.zero_le _) (mode.1 rfl) U nd
    exact ⟨H,⟨D,cov,by simpa only [price,ite_true,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
      using len⟩,h⟩
  | false =>
    obtain ⟨H,_,⟨D,cov,len⟩,h⟩ := Windows.theorem14 (w := unit n)
      (fun _ _ _ => Nat.zero_le _) simple (mode.2 rfl) U nd
    exact ⟨H,⟨D,cov,by simpa [price,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using len⟩,h⟩

theorem hubs {dir : Bool} (mode : Mode dir G (unit n)) (simple : ∀ x, ¬G x x)
    (R : Hit.V n) :
    ∃ B : Edges n, B.length ≤ n*R.length*(2*price dir n+2) ∧ Hubs G R B := by
  obtain ⟨U,nd,lu,sub⟩ := distinct R
  obtain ⟨H,⟨D,cov,len⟩,pr⟩ := core mode simple U nd
  obtain ⟨E,le,k⟩ := bundle R (Base G (unit n)) _ (bothTrees (positive G))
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
end SubsetFT.Rect

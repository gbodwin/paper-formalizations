import SubsetFT.Random16
namespace SubsetFT.Draw
open Std Scale Review Select Reduction
variable {n : Nat} {G : Rel n} {S : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}

/-- Assemble lines 636–652 without a previous subset theorem. The tree
pool is shared among all sources. Each source adds its own parent list,
auxiliary records, and leftover paths. -/
theorem assemble15 (pos : Positive G w) (sym : MetricSymm G w) (un : Unique G w)
    (S : Hit.V n) (nd : S.Nodup) :
    AtMost false (ShortUnion G w S) ((3+8*height n)*n*S.length) := by
  obtain ⟨B,lb,roots⟩ := bundle S (Base G w) (2*n) (bothTrees pos)
  let P := fun (s : Fin n) (D : Edges n) =>
    ∀ t, t ∈ S → ∀ f, single false true f → ∀ l, Pick (cut G f) w s t l →
      l.length ≤ n/S.length → ∀ i j, Arc s l i j → (i,j) ∈ B ++ D
  have each : ∀ s, ∃ D, D.length ≤ n+8*n*height n ∧ P s D := by
    intro s
    obtain ⟨p,out⟩ := makeTree pos s
    let T := (List.finRange n).map (fun v => (p v,v))
    have cover : ∀ i j, tree G p i j → (i,j) ∈ T := by
      rintro _ j ⟨_,rfl⟩
      exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
    have base : Trees G w p (B ++ T) S := by
      refine ⟨fun i j e => List.mem_append_right _ (cover i j e),?_⟩
      intro t ht
      obtain ⟨_,inc,_,R,back,cov⟩ := roots t ht
      exact ⟨R,back,fun i j e => List.mem_append_left _ (inc (cov i j e))⟩
    obtain ⟨z,h⟩ := Select.partition pos s p
    have hp := lemma13 pos h
    obtain ⟨H,_,⟨E,cov,len⟩,recs⟩ := exhaustive21 pos sym un out base nd hp
    obtain ⟨D,ld,left⟩ := leftoverEdges pos un hp S
    refine ⟨T ++ (E ++ D),?_,?_⟩
    · simp only [T,List.length_append,List.length_map,List.length_finRange]
      rw [Nat.mul_assoc 7] at len
      rw [Nat.mul_assoc 8];omega
    intro t ht f hf l pick small i j e
    have plain : Pick G w s t l → (i,j) ∈ B ++ (T ++ (E ++ D)) := by
      rintro ⟨a,q,best⟩
      obtain ⟨_,r⟩ := trace un (fun _ _ g => g) out.1 q best ⟨_,out.2 best,le_refl _⟩
      exact List.mem_append_right _ (List.mem_append_left _ (cover i j (arcIn r e)))
    cases f with
    | ok =>
      obtain ⟨a,q,best⟩ := pick
      exact plain ⟨_,changeGraph (cutSub _ _) q,best.1.mono (cutSub _ _),
        fun _ r => best.2 (r.mono (fun _ _ g => ⟨g,trivial⟩))⟩
    | edge | pair => simp [single] at hf
    | vertex x =>
      have reach := pick.choose_spec.2.1.mono (cutSub _ _)
      obtain ⟨k,orig⟩ := existsPick pos reach
      by_cases eq : k = l
      · subst k; exact plain orig
      by_cases a : LCA (Below G w s p) x t (z x)
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (left _ ht _ a _ pick small _ _ e)))
      have xt := Directed.belongs (dV:=true) pos out (changed un out orig pick eq)
      have xz := (h x xt.self).1
      have record : Record G w s p S (fun x j => z x = j) t (z x) l :=
        ⟨ht,x,k,rfl,xz,a,orig,pick,eq⟩
      rcases recs t _ _ record small i j e with b|b
      · rw [← List.append_assoc];exact List.mem_append_left _ b
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        ((cov b).resolve_right (by simp))))
  obtain ⟨E,len,all⟩ := bundle S P _ each
  refine ⟨B ++ E,?_,?_⟩
  · rintro i j ⟨s,t,f,l,hs,ht,hf,p,k,e⟩
    obtain ⟨_,sub,w⟩ := all s hs
    left
    exact List.mem_append.mpr ((List.mem_append.mp (w _ ht _ hf _ p k i j e)).imp id
      (fun g => sub g))
  rw [List.length_append]
  apply Nat.le_trans (Nat.add_le_add lb len)
  rw [← Nat.mul_add,Nat.mul_comm S.length]
  have z : 2*n+(n+8*n*height n) = (3+8*height n)*n := by
    rw [Nat.add_mul,Nat.mul_right_comm 8];omega
  rw [z];exact Nat.le_refl _
end SubsetFT.Draw

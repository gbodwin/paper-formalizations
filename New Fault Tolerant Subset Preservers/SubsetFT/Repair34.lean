import SubsetFT.Signed
namespace SubsetFT.Unlabelled
open Rect
variable {n : Nat} {G : Rel n}
theorem hubs (dag : DAG G) 
    (R : Hit.V n) :
    ∃ B : Edges n, B.length ≤ n*R.length*(2*price true n+2) ∧ Hubs G R B := by
  obtain ⟨U,nd,lu,sub⟩ := distinct R
  obtain ⟨H,⟨D,cov,len⟩,pr⟩ := theorem33 (w := unit n)
    (fun _ _ _ => Nat.zero_le _) dag U nd
  have len : D.length ≤ n*U.length*price true n := by
    simpa only [price,ite_true,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using len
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
    have gen : General true f := .inl (by cases f <;> simp [single] at *)
    obtain ⟨_,q,l⟩ := (pr.2 f gen r z ⟨sub hr,sub hz⟩ b).mp w
    refine ⟨_,q.mono ?_,l⟩
    intro x y e
    refine ⟨⟨pr.1 e.1,List.mem_append_right _ ?_⟩,e.2⟩
    rcases cov e.1 with h|⟨_,h⟩
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)
theorem rect_bound {G : Rel n} (dag : DAG G)
     (S T : Hit.V n) (ndS : S.Nodup) (ndT : T.Nodup) :
    ∃ D : Edges n, D.length^3 ≤ cap true n (S.length*T.length) ∧
      Preserves G (keep G D) (unit n) (productPairs S T) (single true true) := by
  have sl := ndS.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  have tl := ndT.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at sl tl
  by_cases hp : 0 < S.length*T.length
  · have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.pos_of_mul_pos_left hp) tl
    obtain ⟨pos,le,h,low⟩ := rounded hp (Nat.mul_le_mul sl tl)
    let l := cutoff n (S.length*T.length) n
    have choice : n ≤ (n/l+1)*l := by
      have := Nat.div_add_mod n l
      have := Nat.mod_lt n (show 0 < l from pos)
      rw [Nat.succ_mul,Nat.mul_comm (n/l)]; omega
    have positive' : Positive G (refineCost (unit n)) := fun _ _ _ z =>
      Nat.not_succ_le_zero 0 z.1
    obtain ⟨R,lr,hit⟩ := landmarks positive' hn choice
    obtain ⟨B,lb,hub⟩ := hubs dag R
    obtain ⟨D,len,k⟩ := rectangle hub hit S T
    exact ⟨D,total pos le h low lr (Nat.le_trans len (Nat.add_le_add_left lb _)),k⟩
  · refine ⟨[],Nat.zero_le _,preserves_of_route (fun _ _ e => e.1) ?_⟩
    rintro _ _ s t ⟨hs,ht⟩
    exact False.elim (hp (Nat.mul_pos (List.length_pos_of_mem hs) (List.length_pos_of_mem ht)))
theorem checked (g : Matrix n) (dag : DAG (rel g))
     (S T : Hit.V n) (ndS : S.Nodup) (ndT : T.Nodup) :
    accept true g S T (output true g S T) = true := by
  unfold output
  cases e : seek (accept true g S T) [] (candidates g) with
  | some D => exact found _ _ _ e
  | none =>
    obtain ⟨D,len,pr⟩ := rect_bound dag S T ndS ndT
    let M := (candidates g).filter fun e => D.contains e
    have inc : M.Sublist (candidates g) := List.filter_sublist
    have nd := (candidates_nd g).sublist inc
    have le : M.length ≤ D.length :=
      nd.length_le_of_subset (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2)
    have eq : keep (rel g) M.reverse = keep (rel g) D := by
      funext a b
      apply propext
      simp [keep,M,candidates,cross_mem,rel]; exact fun h _ => h
    apply False.elim
    apply exhaustive _ _ _ e inc
    rw [List.append_nil,accept,Bool.and_eq_true,decide_eq_true_eq,List.length_reverse,
      test_iff,eq]
    exact ⟨Nat.le_trans (Nat.pow_le_pow_left le _) len,pr⟩


theorem theorem34 (g : Matrix n) (dag : DAG (rel g)) (S T : Hit.V n)
    (ndS : S.Nodup) (ndT : T.Nodup) : Guarantee true g S T := by
  have e := checked g dag S T ndS ndT
  rw [accept,Bool.and_eq_true,decide_eq_true_eq,test_iff] at e
  have eq : rel (result true g S T) = keep (rel g) (output true g S T) := by
    funext i j
    simp [rel,result,keep]
  unfold Guarantee
  rw [eq]
  exact ⟨by simp,fun _ _ h => .inl h.2,e.1,e.2⟩
end SubsetFT.Unlabelled

import SubsetFT.Repair32
namespace SubsetFT.Unlabelled
open Std Scale
variable {n L : Nat} {s t : Fin n} {G T R : Rel n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
theorem short_stage (pos : Positive G w) (out : Out G T w s) (back : InTree G R w t)
    (ord : DAG G) {B : Edges n}
    (ct : ∀ x y, T x y → (x,y) ∈ B) (cr : ∀ x y, R x y → (x,y) ∈ B)
    (L : Nat) (fs : List (Fault n)) :
    ∃ M : Edges n, M.length ≤ 4*L ∧ ∀ f, f ∈ fs → General true f →
      (∃ a, Cheap G w s t L f a) → Supports G w s t f (M ++ B) := by
  classical
  by_cases any : ∃ f, f ∈ fs ∧ ∃ a, Cheap G w s t L f a
  · obtain ⟨g,_,a,⟨_,D,len,q⟩,least⟩ := minimum fs (Cheap G w s t L)
      (fun _ _ c h => ⟨c,h,fun _ k => h.1.2 k.1.1⟩) any
    let add := fun f => Classical.choose (dagBridge pos out back ord ct cr f)
    refine ⟨D ++ (risks D).map add,?_,?_⟩
    · rw [List.length_append,List.length_map,riskLength]; omega
    rintro f mem hf ⟨b,h⟩
    by_cases hit : f ∈ risks D
    · apply (Classical.choose_spec (dagBridge pos out back ord ct cr f)).more
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨f,hit,rfl⟩))
      · exact List.mem_append_right _ he
    · rintro c ⟨d,r,k⟩
      exact ⟨a,q.mono (fun _ _ e =>
        ⟨⟨e.1.1,List.mem_append_left _ (List.mem_append_left _ e.2)⟩,outside hf hit e.2⟩),
        le_trans (least f mem b h) (le_trans (h.1.2 r) k)⟩
  · exact ⟨[],Nat.zero_le _,fun f mem _ h => False.elim (any ⟨f,mem,h⟩)⟩

theorem shared (pos : Positive G w) (ord : DAG G) (U : Hit.V n) (L : Nat) :
    ∃ D : Edges n, D.length ≤ U.length*U.length*(4*L) + U.length*(2*n) ∧
      ∀ s t, s ∈ U → t ∈ U → ShortOK true G w L s t D := by
  obtain ⟨B,len,h⟩ := bundle U (Base G w) (2*n) (bothTrees pos)
  let F := fun (p : Fin n × Fin n) (M : Edges n) =>
    p.1 ∈ U → p.2 ∈ U → ShortOK true G w L p.1 p.2 (M ++ B)
  have each : ∀ i, ∃ M : Edges n, M.length ≤ 4*L ∧ F i M := by
    rintro ⟨s,t⟩
    by_cases mem : s ∈ U ∧ t ∈ U
    · obtain ⟨_,sl,⟨T,out,ct⟩,_⟩ := h s mem.1
      obtain ⟨_,tl,_,⟨R,back,cr⟩⟩ := h t mem.2
      obtain ⟨M,l,a⟩ := short_stage pos out back ord (fun x y e => sl (ct x y e))
        (fun x y e => tl (cr x y e)) L (faults n)
      exact ⟨M,l,fun _ _ f hf => a f (allFaults f) hf⟩
    · exact ⟨[],Nat.zero_le _,fun hs ht => False.elim (mem ⟨hs,ht⟩)⟩
  obtain ⟨M,l,j⟩ := bundle (cross U U) F _ each
  rw [cross_len] at l
  refine ⟨M ++ B,by rw [List.length_append]; omega,?_⟩
  intro s t hs ht f hf cheap
  obtain ⟨m,sub,k⟩ := j (s,t) (cross_mem.mpr ⟨hs,ht⟩)
  apply (k hs ht f hf cheap).more
  intro e he
  exact List.mem_append.mpr ((List.mem_append.mp he).imp (fun x => sub x) id)

theorem dag_given_split (nn : Nonnegative G w) (ord : DAG G) {U : Hit.V n}
    (split : Splits G w L U) :
    ∃ H, AtMost true H (U.length*U.length*(4*L) + U.length*(2*n)) ∧
      Preserves G H w (productPairs U U) (General true) := by
  have pos : Positive G (refineCost w) := fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))
  obtain ⟨D,len,k⟩ := shared pos ord U L
  refine ⟨keep G D,⟨D,fun _ _ e => .inl e.2,len⟩,
    Preserves.drop (preserves_of_route (fun _ _ e => e.1) ?_)⟩
  rintro f hf s t ⟨hs,ht⟩ b ⟨d,p,le⟩
  obtain ⟨a,h⟩ := shortest (fun _ _ e => pos e.1) p
  obtain ⟨z,q,l⟩ := extend split k hf hs ht h
  exact ⟨_,q,le_trans l (le_trans (h.2 p) le)⟩
theorem theorem33 (nn : Nonnegative G w) (ord : DAG G) (S : Hit.V n) (nd : S.Nodup) :
    ∃ H, AtMost true H (68*n*S.length*depth n) ∧
      Preserves G H w (productPairs S S) (General true) := by
  have count := nd.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at count
  obtain ⟨L,U,sub,split,small,lim⟩ := choose_split (w := w) (G := G) (fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))) S count
  obtain ⟨H,⟨D,cov,len⟩,pr⟩ := dag_given_split nn ord split
  exact ⟨H,⟨D,cov,Nat.le_trans len (budget small lim (Nat.succ_pos _))⟩,
    pr.1,fun f hf s t pair => pr.2 f hf s t ⟨sub pair.1,sub pair.2⟩⟩
end SubsetFT.Unlabelled

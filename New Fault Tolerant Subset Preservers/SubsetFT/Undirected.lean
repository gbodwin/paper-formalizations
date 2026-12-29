import SubsetFT.Store
namespace SubsetFT
open Std Scale
variable {n L : Nat} {s t : Fin n} {p : Fin n → Fin n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {G : Rel n} {w : Cost n A}

theorem off_list (G : Rel n) (w : Cost n A) (s t : Fin n) (p : Fin n → Fin n) (L : Nat)
    (vs : List (Fin n)) :
    ∃ D : Edges n, D.length ≤ vs.length*L ∧
      ∀ x, x ∈ vs → Rare G w s p x t → (∃ a, Cheap G w s t L (.vertex x) a) →
        Supports G w s t (.vertex x) D := by
  classical
  let F := fun x D => Rare G w s p x t → (∃ a, Cheap G w s t L (.vertex x) a) →
    Supports G w s t (.vertex x) D
  have each : ∀ x, ∃ D : Edges n, D.length ≤ L ∧ F x D := by
    intro x
    by_cases e : ∃ a, Cheap G w s t L (.vertex x) a
    · obtain ⟨a,h,D,len,q⟩ := e
      refine ⟨D,len,?_⟩
      rintro _ _ b ⟨_,r,k⟩
      exact ⟨_,q.mono (fun _ _ e => ⟨⟨e.1.1,e.2⟩,e.1.2⟩),le_trans (h.2 r) k⟩
    · exact ⟨[],Nat.zero_le _,fun _ k => False.elim (e k)⟩
  obtain ⟨D,len,h⟩ := bundle vs F L each
  refine ⟨D,len,?_⟩
  intro x hx r cheap
  obtain ⟨_,sub,k⟩ := h x hx
  exact (k r cheap).more sub

theorem pair_store {B : Edges n} (pos : Positive G w) (simple : ∀ a, ¬ G a a)
    (sym : MetricSymm G w) (stockS : Stock G w s B) (baseT : Base G w t B) (L : Nat) :
    ∃ D : Edges n, D.length ≤ (5+height n)*L ∧ ShortOK false G w L s t (D ++ B) := by
  classical
  obtain ⟨p,out,ct,patch⟩ := stockS
  obtain ⟨_,R,back,cr⟩ := baseT
  let add := fun f => Classical.choose (regular pos simple sym out back ct cr patch f)
  by_cases any : ∃ f, f ∈ faults n ∧ ∃ a, Cheap G w s t L f a
  · obtain ⟨g,_,a,⟨_,D,len,q⟩,least⟩ := minimum (faults n) (Cheap G w s t L)
      (fun _ _ c h => ⟨c,h,fun _ k => h.1.2 k.1.1⟩) any
    obtain ⟨vs,nv,cover⟩ := rareList G w s p t
    obtain ⟨Y,ny,off⟩ := off_list G w s t p L vs
    refine ⟨Y ++ (D ++ (Trouble D).map add),?_,?_⟩
    · rw [nv] at ny
      rw [List.length_append,List.length_append,List.length_map,trouble_len,Nat.add_mul]
      omega
    rintro f hf ⟨b,h⟩
    by_cases hit : f ∈ Trouble D
    · by_cases special : Off G w s p t f
      · obtain ⟨x,rfl,r⟩ := special
        exact (off x (cover x r) r ⟨b,h⟩).more (fun _ e =>
          List.mem_append_left _ (List.mem_append_left _ e))
      apply (Classical.choose_spec (regular pos simple sym out back ct cr patch f) special).more
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨f,hit,rfl⟩)))
      · exact List.mem_append_right _ he
    · rintro c ⟨d,r,k⟩
      exact ⟨a,q.mono (fun _ _ e =>
        ⟨⟨e.1.1,List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ e.2))⟩,
          safe hf hit e.2⟩),le_trans (least f (allFaults _) b h) (le_trans (h.1.2 r) k)⟩
  · exact ⟨[],Nat.zero_le _,fun f _ h => False.elim (any ⟨f,allFaults _,h⟩)⟩

def sizeU (n u L : Nat) := u*u*((5+height n)*L) + u*(n*(height n+1)) + u*(2*n)

theorem all_store (pos : Positive G w) (simple : ∀ a, ¬ G a a)
    (sym : MetricSymm G w) (U : Hit.V n) (L : Nat) :
    ∃ D : Edges n, D.length ≤ sizeU n U.length L ∧
      ∀ s t, s ∈ U → t ∈ U → ShortOK false G w L s t D := by
  obtain ⟨C,lc,hc⟩ := bundle U (Stock G w) _ (stock pos)
  obtain ⟨E,le,he⟩ := bundle U (Base G w) _ (bothTrees pos)
  let B := C ++ E
  let F := fun (p : Fin n × Fin n) (M : Edges n) =>
    p.1 ∈ U → p.2 ∈ U → ShortOK false G w L p.1 p.2 (M ++ B)
  have each : ∀ i, ∃ M : Edges n, M.length ≤ (5+height n)*L ∧ F i M := by
    rintro ⟨s,t⟩
    by_cases mem : s ∈ U ∧ t ∈ U
    · obtain ⟨_,sl,p,out,ct,patch⟩ := hc s mem.1
      obtain ⟨_,tl,⟨T,oo,co⟩,⟨R,back,cr⟩⟩ := he t mem.2
      have bs : Stock G w s B := by
        refine ⟨p,out,fun x y e => List.mem_append_left _ (sl (ct x y e)),?_⟩
        intro f
        obtain ⟨q,hq,k⟩ := patch f
        exact ⟨q,hq,fun v e => List.mem_append_left _ (sl (k v e))⟩
      have bt : Base G w t B := ⟨⟨T,oo,fun x y e => List.mem_append_right _ (tl (co x y e))⟩,
        ⟨R,back,fun x y e => List.mem_append_right _ (tl (cr x y e))⟩⟩
      obtain ⟨M,l,a⟩ := pair_store pos simple sym bs bt L
      exact ⟨M,l,fun _ _ => a⟩
    · exact ⟨[],Nat.zero_le _,fun hs ht => False.elim (mem ⟨hs,ht⟩)⟩
  obtain ⟨M,l,j⟩ := bundle (cross U U) F _ each
  rw [cross_len] at l
  refine ⟨M ++ B,?_,?_⟩
  · unfold B sizeU; rw [List.length_append,List.length_append]; omega
  intro s t hs ht f hf cheap
  obtain ⟨m,sub,k⟩ := j (s,t) (cross_mem.mpr ⟨hs,ht⟩)
  apply (k hs ht f hf cheap).more
  intro e he
  exact List.mem_append.mpr ((List.mem_append.mp he).imp (fun x => sub x) id)

theorem size_bound {u s : Nat} (small : u ≤ 2*s) (lim : s*L ≤ 4*depth n*n) :
    sizeU n u L ≤ 68*n*s*depth n*(5+height n) := by
  have b := budget small lim (Nat.succ_pos _)
  apply Nat.le_trans _ (Nat.mul_le_mul_right (5+height n) b)
  unfold sizeU
  rw [Nat.add_mul (u*u*(4*L)), Nat.mul_comm (5+height n) L, ← Nat.mul_assoc (u*u) L,
      Nat.mul_left_comm (u*u) 4 L, Nat.mul_assoc 4, Nat.mul_left_comm u 2 n,
      ← Nat.mul_assoc u n, Nat.mul_assoc 2, Nat.mul_add (u*n) 5, Nat.mul_add (u*n) (height n),
      Nat.mul_one,Nat.mul_comm (u*n) 5]
  omega

/-- Theorem 3, general upper bound. Two logarithmic factors, including
the factor for selecting landmarks. The same H serves both fault models. -/
theorem theorem3 (nn : Nonnegative G w) (simple : ∀ a, ¬G a a) (sym : MetricSymm G w)
    (S : Hit.V n) (nd : S.Nodup) :
    ∃ H, Symm H ∧ AtMost false H (68*n*S.length*depth n*(5+height n)) ∧
      Preserves G H w (productPairs S S) (General false) := by
  have count := nd.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at count
  have pos : Positive G (refineCost w) := fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))
  have sym' : MetricSymm G (refineCost w) :=
    ⟨sym.1,fun a b => by simp [refineCost,sym.2 a b]⟩
  obtain ⟨L,U,sub,split,small,lim⟩ := choose_split pos S count
  obtain ⟨D,len,k⟩ := all_store pos simple sym' U L
  let H : Rel n := fun x y => G x y ∧ ((x,y) ∈ D ∨ (y,x) ∈ D)
  refine ⟨H,fun _ _ e => ⟨sym.1 e.1,e.2.symm⟩,
    ⟨D,fun _ _ e => e.2.imp id (fun h => ⟨rfl,h⟩),Nat.le_trans len (size_bound small lim)⟩,
    Preserves.drop (preserves_of_route (fun _ _ e => e.1) ?_)⟩
  rintro f hf s t ⟨hs,ht⟩ b ⟨d,r,le⟩
  obtain ⟨a,h⟩ := shortest (fun _ _ e => pos e.1) r
  obtain ⟨z,q,l⟩ := extend split k hf (sub hs) (sub ht) h
  exact ⟨_,q.mono (fun _ _ e => ⟨⟨e.1.1,.inl e.1.2⟩,e.2⟩),le_trans l (le_trans (h.2 r) le)⟩
end SubsetFT

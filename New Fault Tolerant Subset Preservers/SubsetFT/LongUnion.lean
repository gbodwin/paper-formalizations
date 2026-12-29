import SubsetFT.Charged
namespace SubsetFT.Draw
open Review Std Scale Select Path Rect
variable {n L : Nat} {s t x u v y : Fin n} {G H : Rel n} {l m : Hit.V n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A} {a b c : A}

theorem unionCost {N d r s L : Nat} (small : s ≤ N)
    (size : d*L ≤ 4*s*s) (low : r ≤ N) :
    (d+r)*L ≤ 4*N*N+N*L := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans size (Nat.mul_le_mul (Nat.mul_le_mul_left _ small) small))
    (Nat.mul_le_mul_right _ low)

def Collect (F : Plan n A) (y t : Fin n) (L : Nat) (E : Edges n) :=
  ∀ x u v a b c l, F.anc y x → F.anc x t →
    Walk (F.C x) F.w F.s u a → route (F.J t) F.w v u l b →
    Walk (F.C x) F.w v t c → Best (F.C x) F.w F.s t (a+b+c) →
    L ≤ (u::l).length → Held F x u l E

theorem allTargets (F : Plan n A) (un : Unique F.G F.w) (y : Fin n)
    (S : Hit.V n) (h : 0 < L) :
    let N := (F.area y).length
    ∃ E : Edges n, E.length * L ≤ S.length*(4*N*N+N*L) ∧
      ∀ t, t ∈ S → Collect F y t L E := by
  intro N
  induction S with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons t S ih =>
    obtain ⟨E,len,works⟩ := ih
    obtain ⟨R,D,B,k,j,_,ok⟩ := charge F un y t h
    have bound := unionCost (List.length_filter_le _ _) j k
    refine ⟨(D++R)++E,?_,?_⟩
    · rw [List.length_append,List.length_append,Nat.add_mul,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm (S.length*_)]
      exact Nat.add_le_add bound len
    intro i g x u v a b c l yx xt q r z best long m n e
    rcases List.mem_cons.mp g with rfl|mem
    · exact Plan.growStore (fun _ he => List.mem_append_left _ he)
        ((ok _ _ _ _ _ _ _ yx xt q r z best long).1 _ _ e)
    exact Plan.growStore (fun _ he => List.mem_append_right _ he)
      (works _ mem _ _ _ _ _ _ _ yx xt q r z best long _ _ e)

def root (G : Rel n) (w : Cost n A) (s : Fin n) (pos : Positive G w) (p : Fin n → Fin n)
    (out : Out G (tree G p) w s) : Plan n A :=
  ⟨G,w,s,p,(List.finRange n).map fun i => (p i,i),pos,out,by
    rintro i j ⟨_,rfl⟩
    exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

/-- The actual selected partial-detour union beyond the original root tree.
One tie breaker is fixed for all subgraphs, roots, thresholds and demands. -/
theorem corrected (G : Rel n) :
    ∃ (A : Type) (_ : Zero A) (_ : Add A) (_ : LE A) (_ : Scale A) (w : Cost n A)
      (pos : Positive G w), projects G (unit n) w ∧ Unique G w ∧
      (∀ H, Sub H G → Consistent (Pick H w)) ∧
      ∀ s, ∃ p, ∃ out : Out G (tree G p) w s, ∀ (y : Fin n) (S : Hit.V n) (L : Nat), 0 < L →
        let F := root G w s pos p out
        let N := (F.area y).length
        ∃ E : Edges n, E.length*L ≤ S.length*(4*N*N+N*L) ∧
          ∀ t, t ∈ S → Collect F y t L E := by
  obtain ⟨B,z,ad,o,sc,W,pos,_,proj,un,cons⟩ := theorem11 (positive G)
  refine ⟨B,z,ad,o,sc,W,pos,proj,un,cons,?_⟩
  intro s
  obtain ⟨p,out⟩ := makeTree pos s
  exact ⟨p,out,fun y S _ h => allTargets (root G W s pos p out) un y S h⟩
end SubsetFT.Draw

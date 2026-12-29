import SubsetFT.LongUnion
namespace SubsetFT.Draw
open Review Std Scale Select Path Rect
variable {n L : Nat} {s t x u v y : Fin n} {G H : Rel n} {l m : Hit.V n}

theorem cost {a : Nat} (r : route G (unit n) t s l a) : a = l.length := by
  induction l generalizing a s with
  | nil => exact r.2
  | cons x l ih =>
    obtain ⟨_,b,q,rfl⟩ := r
    rw [ih q,List.length_cons,Nat.add_comm]

theorem unitLong (J : Rel n) (U : Hit.V n) (h : 0 < L) :
    let G := Sharp.inside J U
    ∃ D : Edges n, D.length*L ≤ 4*U.length*U.length ∧
      ∀ i j b, Best G (unit n) i j b → L ≤ b+1 → Walk (keep G D) (unit n) i j b := by
  intro G
  obtain ⟨A,z,ad,o,sc,W,pos,_,proj,un,_⟩ := theorem11 (positive J)
  obtain ⟨D,_,_,len,mem,_⟩ := selected pos un U h
  refine ⟨D,len,?_⟩
  intro i j b best long
  have sub : Sub G J := fun _ _ e => e.1
  have existsW : ∀ {v d}, Walk G (unit n) i v d → ∃ a, Walk G W i v a := by
    intro v d q
    induction q with
    | nil => exact ⟨_,.nil⟩
    | step _ e ih => obtain ⟨_,p⟩ := ih;exact ⟨_,.step p e⟩
  obtain ⟨_,r⟩ := existsW best.1
  obtain ⟨l,d,q,k⟩ := existsPick (fun _ _ e => pos (sub e)) r
  obtain ⟨b',orig,least⟩ := proj sub q k
  have eq := least.unique best
  subst b'
  rw [cost orig] at long
  exact list_to_walk (routeOn orig (fun x y e =>
    ⟨arcIn orig e,(mem x y).mpr ⟨i,j,l,⟨_,q,k⟩,long,e⟩⟩))

theorem bank {B : Nat} (F : Plan n Nat) (hu : F.w = unit n) (y : Fin n) (S : Hit.V n)
    (hL : 0 < L) (large : (F.area y).length ≤ L*B) :
    let N := (F.area y).length
    ∃ D : Edges n, D.length ≤ S.length*(4*N*B + N) ∧
      ∀ t, t ∈ S → ∀ x, F.anc y x → F.anc x t → ∀ Z,
      F.Trip x t (fun _ b => L ≤ b+1) Z → F.goal x t (Z ++ D) := by
  intro N
  let P := fun t D => ∀ x, F.anc y x → F.anc x t → ∀ Z,
      F.Trip x t (fun _ b => L ≤ b+1) Z → F.goal x t (Z ++ D)
  have each : ∀ t, ∃ M : Edges n, M.length ≤ 4*N*B+N ∧ P t M := by
    intro t
    let W := eligible F y t
    obtain ⟨R,l,k⟩ := F.reentry y t
    obtain ⟨D,len,far⟩ := unitLong (F.J t) W hL
    have small : D.length ≤ 4*N*B := by
      have le : W.length ≤ N := List.length_filter_le _ _
      apply Nat.le_of_mul_le_mul_right _ hL
      exact Nat.le_trans len (Nat.le_trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left 4 le) (Nat.le_trans le large))
        (Nat.le_of_eq (by ac_rfl)))
    refine ⟨D ++ R,by rw [List.length_append];exact Nat.add_le_add small l,?_⟩
    rintro x yx xt Z ⟨u,v,a,b,c,left,m,right,best,long⟩
    have localSub : Sub (Sharp.inside (F.J t) W) (F.C x) := fun _ _ e => Plan.avoids xt e.1
    have lc := left.mono Plan.forget
    have rc := right.mono Plan.forget
    have pref : Within (F.store x (Z ++ (D ++ R))) F.w F.s v (a+b) := by
      rcases Plan.dichotomy y (lc.mono (cutSub _ _)) m with ins|other
      · rw [restrict] at ins
        have opt : Best (Sharp.inside (F.J t) W) F.w u v b :=
          ⟨ins,fun _ q => leftShift.mp ((shift _ _ _).mp
            (best.2 ((lc.append (q.mono localSub)).append rc)))⟩
        rw [hu] at opt
        have w := far _ _ _ opt long
        rw [← hu] at w
        refine ⟨_,(left.mono (Plan.growStore (fun _ h => List.mem_append_left _ h))).append
          (w.mono ?_),le_refl _⟩
        exact fun _ _ e => ⟨⟨(localSub e.1).1,List.mem_append_left _
          (List.mem_append_right _ (List.mem_append_left _ e.2))⟩,(localSub e.1).2⟩
      obtain ⟨_,q,k'⟩ := other
      obtain ⟨_,r,le⟩ := k x yx xt _ _ q
      exact ⟨_,r.mono (Plan.growStore (fun _ h => List.mem_append_right _
        (List.mem_append_right _ h))),le_trans le k'⟩
    rintro _ ⟨_,q,le⟩
    obtain ⟨_,r,h⟩ := pref
    exact ⟨_,r.append (right.mono (Plan.growStore (fun _ h => List.mem_append_left _ h))),
      le_trans ((shift _ _ _).mpr h) (le_trans (best.2 q) le)⟩
  obtain ⟨D,l,k⟩ := bundle S P _ each
  refine ⟨D,l,?_⟩
  intro t ht x yx xt Z tr
  obtain ⟨M,sub,h⟩ := k t ht
  apply Plan.growGoal _ (h x yx xt Z tr)
  intro e he
  exact (List.mem_append.mp he).elim (fun a => List.mem_append_left _ a)
    (fun a => List.mem_append_right _ (sub a))

end SubsetFT.Draw

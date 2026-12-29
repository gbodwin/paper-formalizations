import SubsetFT.Reentry
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {s t x y u v : Fin n} {G : Rel n} {p : Fin n → Fin n}
variable {a b c : A} {w : Cost n A} {H : Edges n} {X S W : Hit.V n}

namespace Plan
variable {F : Plan n Nat} {B L : Nat}

theorem bank (F : Plan n Nat) (hu : F.w = unit n) (y : Fin n) (S : Hit.V n)
    (hL : 0 < L) (large : (F.area y).length ≤ L*B) :
    let N := (F.area y).length
    ∃ D : Edges n, D.length ≤ S.length*(2*N*B + N) ∧
      ∀ t, t ∈ S → ∀ x, F.anc y x → F.anc x t → ∀ Z,
      F.Trip x t (fun _ b => L < b) Z → F.goal x t (Z ++ D) := by
  intro N
  let W := F.area y
  let P := fun t D => ∀ x, F.anc y x → F.anc x t → ∀ Z,
      F.Trip x t (fun _ b => L < b) Z → F.goal x t (Z ++ D)
  have each : ∀ t, ∃ M : Edges n, M.length ≤ 2*N*B+N ∧ P t M := by
    intro t
    obtain ⟨R,l,k⟩ := F.reentry y t
    obtain ⟨D,len,far⟩ := longInside (F.J t) W L
    have small : D.length ≤ 2*N*B := by
      apply Nat.le_of_mul_le_mul_right _ hL
      exact Nat.le_trans len (Nat.le_trans (Nat.mul_le_mul_right (2*N) large)
        (Nat.le_of_eq (by ac_rfl)))
    refine ⟨D ++ R,by rw [List.length_append];exact Nat.add_le_add small l,?_⟩
    rintro x yx xt Z ⟨u,v,a,b,c,left,m,right,best,long⟩
    have localSub : Sub (inside (F.J t) W) (F.C x) := fun _ _ e => avoids xt e.1
    have lc := left.mono forget
    have rc := right.mono forget
    have pref : Within (F.store x (Z ++ (D ++ R))) F.w F.s v (a+b) := by
      rcases dichotomy y (lc.mono (cutSub _ _)) m with ins|other
      · have opt : Best (inside (F.J t) W) F.w u v b :=
          ⟨ins,fun _ q => leftShift.mp ((shift _ _ _).mp
            (best.2 ((lc.append (q.mono localSub)).append rc)))⟩
        rw [hu] at opt
        have w := far _ _ _ opt long
        rw [← hu] at w
        refine ⟨_,(left.mono (growStore (fun _ h => List.mem_append_left _ h))).append
          (w.mono ?_),le_refl _⟩
        exact fun _ _ e => ⟨⟨(localSub e.1).1,List.mem_append_left _
          (List.mem_append_right _ (List.mem_append_left _ e.2))⟩,(localSub e.1).2⟩
      obtain ⟨_,q,k'⟩ := other
      obtain ⟨_,r,le⟩ := k x yx xt _ _ q
      exact ⟨_,r.mono (growStore (fun _ h => List.mem_append_right _
        (List.mem_append_right _ h))),le_trans le k'⟩
    rintro _ ⟨_,q,le⟩
    obtain ⟨_,r,h⟩ := pref
    exact ⟨_,r.append (right.mono (growStore (fun _ h => List.mem_append_left _ h))),
      le_trans ((shift _ _ _).mpr h) (le_trans (best.2 q) le)⟩
  obtain ⟨D,l,k⟩ := bundle S P _ each
  refine ⟨D,l,?_⟩
  intro t ht x yx xt Z tr
  obtain ⟨M,sub,h⟩ := k t ht
  apply growGoal _ (h x yx xt Z tr)
  intro e he
  exact (List.mem_append.mp he).elim (fun a => List.mem_append_left _ a)
    (fun a => List.mem_append_right _ (sub a))

noncomputable abbrev d (F : Plan n Nat) := level F.G F.s
noncomputable def hood (F : Plan n Nat) (y : Fin n) (L : Nat) (x : Fin n) :=
  (F.area y).filter fun v => decide (near L (F.d v) (F.d x))
theorem mem_hood : v ∈ F.hood y L x ↔ F.anc y v ∧ near L (F.d v) (F.d x) := by
  simp [hood,area,anc,member_branch]

theorem localJob (F : Plan n Nat) (hu : F.w = unit n)
    (y x t : Fin n) (yx : F.anc y x) (D : Edges n)
    (paid : F.anc x t → ∀ Z, F.Trip x t (fun _ b => L < b) Z → F.goal x t (Z ++ D)) :
    F.ReadyAt (F.hood y (L+1) x) x t (fun Z => F.goal x t (Z ++ D)) := by
  rcases F.initialTrip x t (fun a _ => a ≤ F.d x + 1) (by
    intro i a b best h
    rw [hu] at best
    unfold d
    rw [rank best]
    rcases h with le|⟨u,v,_,le⟩
    · omega
    rw [hu] at le
    exact le) with free|⟨xt,Z,l,u,v,a,b,c,left,m,right,best,cap⟩
  · exact ⟨[],by simp,.inl (growGoal (by simp) free)⟩
  by_cases long : L < b
  · exact ⟨Z,by omega,.inl (paid xt Z ⟨u,v,a,b,c,left,m,right,best,long⟩)⟩
  have tr : F.Trip x t (fun i j => i ≤ F.d x + 1 ∧ j ≤ L) Z :=
    ⟨u,v,a,b,c,left,m,right,best,cap,by omega⟩
  have h := ready (W := F.hood y (L+1) x) xt tr l (by
    rintro i j ⟨a,b⟩ z r xz q le
    apply mem_hood.mpr
    refine ⟨yx.trans xz,?_⟩
    change Below F.G F.w F.s F.p x z at xz
    rw [hu] at xz q
    obtain ⟨_,_,_,sz⟩ := onPath xz
    have := sz.2 q
    unfold near d at *
    rw [rank sz]
    omega)
  obtain ⟨U,l,h|⟨k,u,v,b,m,opt,ok⟩⟩ := h
  · exact ⟨U,l,.inl (growGoal (fun _ j => List.mem_append_left _ j) h)⟩
  exact ⟨U,l,.inr ⟨k,u,v,b,m,opt,fun R w =>
    growGoal (fun _ j => List.mem_append_left _ j) (ok R w)⟩⟩
end Plan
end SubsetFT.Path

import SubsetFT.RawBound
namespace SubsetFT.Unlabelled
open Std Scale Review Rect

instance : Scale Int where
  add_zero := Int.add_zero
  comm := Int.add_comm
  assoc := Int.add_assoc
  shift := by intros; omega

variable {n : Nat} {G T R : Rel n} {s t x z : Fin n}
variable {A : Type} [Zero A] [Add A] {w : Cost n A}

theorem suffix {l a} (dag : DAG G) (h : After G x z) (q : route G w t z l a) :
    x ∉ z::l ∧ route (cut G (.vertex x)) w t z l a := by
  induction l generalizing z a with
  | nil => exact ⟨by simp [h.2],q⟩
  | cons y l ih =>
    obtain ⟨e,b,r,eq⟩ := q
    have ne : y ≠ x := by rintro rfl;exact dag e h.1
    obtain ⟨m,p⟩ := ih ⟨join h.1 e,Ne.symm ne⟩ r
    exact ⟨fun g => (List.mem_cons.mp g).elim h.2 m,⟨e,Ne.symm h.2,ne⟩,b,p,eq⟩

variable [LE A] [Scale A]
theorem existsBest {H : Rel n} {d} (dag : DAG G) (sub : Sub H G)
    (offset : ∃ c, Nonnegative G (adjust G c w)) (q : Walk H w s t d) :
    ∃ a, Best H w s t a := by
  obtain ⟨c,nn⟩ := offset
  have pos : Positive H (refineCost (adjust G c w)) :=
    fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn (sub e)))
  obtain ⟨_,u,_⟩ := (charge dag sub c q).lift
  obtain ⟨a,b⟩ := shortest pos u
  obtain ⟨v,p,k⟩ := refund dag sub b.1.drop
  refine ⟨v,p,?_⟩
  intro j r
  obtain ⟨y,g,eq⟩ := (charge dag sub c r).lift
  exact (shift _ _ (tax G c s t)).mp (by rw [← k,← eq];exact (b.2 g).1)

/-- One arc for any internal x on any s-t walk with a surviving route.
No uniqueness, positive-weight or distance-change condition on the split. -/
theorem exactConnector (dag : DAG G) (offset : ∃ c, Nonnegative G (adjust G c w))
    (out : Out G T w s) (back : InTree G R w t) (ns : s ≠ x) (nt : t ≠ x)
    (sx : Reach G s x) (xt : Reach G x t)
    (survivor : ∃ d, Walk (cut G (.vertex x)) w s t d) :
    ∃ y z b c, cut G (.vertex x) y z ∧ Walk (cut T (.vertex x)) w s y b ∧
      Best G w s y b ∧ (∀ l d, route G w t z l d →
        x ∉ z::l ∧ route (cut G (.vertex x)) w t z l d) ∧
      Walk (cut R (.vertex x)) w z t c ∧ Best G w z t c ∧
      Best (cut G (.vertex x)) w s t (b+w y z+c) := by
  obtain ⟨_,q⟩ := survivor
  obtain ⟨_,opt⟩ := existsBest dag (cutSub _ _) offset q
  have us : ¬After G x s := fun h => ns (anti dag sx h.1)
  have dt : After G x t := ⟨xt,Ne.symm nt⟩
  obtain ⟨y,z,b,d,c,uy,dz,p,g,span,h,bz,win⟩ := Select.splitPath (U:=fun y => ¬After G x y)
    (D:=After G x) (O:=fun _ => False) us dt (fun _ k => k)
    (fun _ _ _ h g => h g) out.1 back.1 (w:=w)
    (by
      intro i d u k
      obtain ⟨b,best⟩ := existsBest dag (fun _ _ e => e) offset (k.mono (cutSub _ _))
      have nr : ¬ Reach G x i := by
        intro h
        apply u
        refine ⟨h,?_⟩
        cases k with
        | nil => exact Ne.symm ns
        | step _ e => exact Ne.symm e.2.2
      refine ⟨b,best,?_⟩
      suffices ∀ j a, Walk T w s j a → ¬ Reach G x j → Walk (cut T (.vertex x)) w s j a
        from this _ _ (out.2 best) nr
      intro j a r
      induction r with
      | nil => exact fun _ => .nil
      | step _ e ih =>
        intro h
        have f : ∀ v, ¬Reach G x v → v ≠ x := by
          intro v g; rintro rfl;exact g ⟨_,.nil⟩
        have l := fun g => h (join g (out.1 e))
        exact .step (ih l) ⟨e,f _ l,f _ h⟩)
    (by
      intro i d h k
      obtain ⟨c,b⟩ := existsBest dag (fun _ _ e => e) offset (k.mono (cutSub _ _))
      exact ⟨c,b,survives dag h back.1 (back.2 b)⟩)
    opt
  rcases span with ⟨e,rfl⟩|⟨_,_,_,_,f,_⟩
  · exact ⟨_,_,_,_,e,p,g,fun _ _ k => suffix dag dz k,h,bz,win⟩
  exact False.elim f

theorem integer32 (dag : DAG G) (w : Cost n Int) (s t : Fin n) :
    ∃ H, AtMost true H (3*n) ∧ Preserves G H w (onePair s t) (single true true) :=
  signed32 (fun _ => by omega) dag w s t

theorem zeroTax (nn : Nonnegative G w) : ∃ c, Nonnegative G (adjust G c w) := by
  have h : ∀ i, times (0:A) i = 0 := by
    intro i;induction i with
    | zero => rfl
    | succ i ih => rw [times,ih,add_zero]
  refine ⟨0,fun u v e => ?_⟩
  unfold adjust tax
  rw [h,add_zero]
  exact nn e

theorem projectTree {a c : A} (dag : DAG G) (nn : Nonnegative G (adjust G c w))
    (sub : Sub T G)
    (keepBest : ∀ {b}, Best G (refineCost (adjust G c w)) s t b →
      Walk T (refineCost (adjust G c w)) s t b)
    (opt : Best G w s t a) : Walk T w s t a := by
  have idG : Sub G G := fun _ _ e => e
  have pos : Positive G (refineCost (adjust G c w)) :=
    fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))
  obtain ⟨_,u,eq⟩ := (charge dag idG c opt.1).lift
  obtain ⟨b,best⟩ := shortest pos u
  obtain ⟨v,q,k⟩ := refund dag sub (keepBest best).drop
  have l : v ≤ a := (shift _ _ (tax G c s t)).mp (by rw [← k,← eq];exact (best.2 u).1)
  rwa [le_antisymm (opt.2 (q.mono sub)) l]

theorem both (dag : DAG G) (offset : ∃ c, Nonnegative G (adjust G c w)) (s t : Fin n) :
    ∃ p q, Out G (tree G p) w s ∧ InTree G (rev (tree (rev G) q)) w t := by
  obtain ⟨c,nn⟩ := offset
  have pos : Positive G (refineCost (adjust G c w)) :=
    fun _ _ e h => Nat.not_succ_le_zero 0 (h.2 (nn e))
  obtain ⟨p,out⟩ := makeTree pos s
  obtain ⟨q,back⟩ := makeReverse pos t
  exact ⟨p,q,⟨out.1,fun _ _ => projectTree dag nn out.1 (fun h => out.2 h)⟩,
    back.1,fun _ _ => projectTree dag nn back.1 (fun h => back.2 h)⟩
end SubsetFT.Unlabelled

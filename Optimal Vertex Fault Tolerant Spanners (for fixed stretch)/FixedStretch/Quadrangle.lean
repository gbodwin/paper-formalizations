import FixedStretch.Incidence

namespace FixedStretch
open SimpleGraph VFTSpanners Sum
attribute [local instance] Classical.propDecidable

variable {A : Type} {R : A → A → Prop}

def NoHex (R : A → A → Prop) := ∀ a b c x y z, R a x → R b x → R b y →
    R c y → R c z → R a z → a ≠ b → x ≠ y → x ≠ z → False

private theorem left_neighbor {x : A} {b : A ⊕ A}
    (h : (incidence R).Adj (inl x) b) : ∃ y, b = inr y ∧ R x y := by
  cases b with
  | inl _ => exact False.elim h
  | inr y => exact ⟨y,rfl,h⟩

private theorem right_neighbor {x : A} {b : A ⊕ A}
    (h : (incidence R).Adj (inr x) b) : ∃ y, b = inl y ∧ R y x := by
  cases b with
  | inr _ => exact False.elim h
  | inl y => exact ⟨y,rfl,h⟩

private theorem pentagon {a b c d e : A ⊕ A}
    (ab : (incidence R).Adj a b) (bc : (incidence R).Adj b c)
    (cd : (incidence R).Adj c d) (de : (incidence R).Adj d e)
    (ea : (incidence R).Adj e a) : False := by
  cases a with
  | inl x =>
    obtain ⟨_,rfl,_⟩ := left_neighbor ab
    obtain ⟨_,rfl,_⟩ := right_neighbor bc
    obtain ⟨_,rfl,_⟩ := left_neighbor cd
    obtain ⟨_,rfl,_⟩ := right_neighbor de
    exact ea
  | inr x =>
    obtain ⟨_,rfl,_⟩ := right_neighbor ab
    obtain ⟨_,rfl,_⟩ := left_neighbor bc
    obtain ⟨_,rfl,_⟩ := right_neighbor cd
    obtain ⟨_,rfl,_⟩ := left_neighbor de
    exact ea

private theorem hexagon (hh : NoHex R) {a b c d e f : A ⊕ A}
    (ab : (incidence R).Adj a b) (bc : (incidence R).Adj b c)
    (cd : (incidence R).Adj c d) (de : (incidence R).Adj d e)
    (ef : (incidence R).Adj e f) (fa : (incidence R).Adj f a)
    (hn : [b,c,d,e,f,a].Nodup) : False := by
  cases a with
  | inl _ =>
    obtain ⟨_,rfl,h1⟩ := left_neighbor ab
    obtain ⟨_,rfl,h2⟩ := right_neighbor bc
    obtain ⟨_,rfl,h3⟩ := left_neighbor cd
    obtain ⟨_,rfl,h4⟩ := right_neighbor de
    obtain ⟨_,rfl,h5⟩ := left_neighbor ef
    simp at hn
    exact hh _ _ _ _ _ _ h1 h2 h3 h4 h5 fa (by grind) (by grind) (by grind)
  | inr _ =>
    obtain ⟨_,rfl,h1⟩ := right_neighbor ab
    obtain ⟨_,rfl,h2⟩ := left_neighbor bc
    obtain ⟨_,rfl,h3⟩ := right_neighbor cd
    obtain ⟨_,rfl,h4⟩ := left_neighbor de
    obtain ⟨_,rfl,h5⟩ := right_neighbor ef
    simp at hn
    exact hh _ _ _ _ _ _ h2 h3 h4 h5 fa h1 (by grind) (by grind) (by grind)

theorem girth_six (hs : NoSquare R) (hh : NoHex R) : HighGirth (incidence R) 6 := by
  intro a p hp
  have h5 := girth_four R hs a p hp
  by_contra! h6
  cases p with
  | nil => simp at h5
  | @cons _ b _ ab q =>
    cases q with
    | nil => simp at h5
    | @cons _ c _ bc r =>
      cases r with
      | nil => simp at h5
      | @cons _ d _ cd s =>
        cases s with
        | nil => simp at h5
        | @cons _ e _ de t =>
          cases t with
          | nil => simp at h5
          | @cons _ f _ ef u =>
            cases u with
            | nil => exact pentagon ab bc cd de ef
            | @cons _ z _ fz w =>
              simp only [Walk.length_cons] at h6
              have he := Walk.eq_of_length_eq_zero (p := w) (by omega)
              subst z
              have hw : w = .nil := Walk.eq_of_length_le_one (by omega) (by simp)
              subst w
              have hn := (Walk.cons_isCycle_iff _ _).mp hp
              exact hexagon hh ab bc cd de ef fz ((Walk.isPath_def _).mp hn.1)

variable {F : Type} [Field F]
def quad (p l : F × F × F) : Prop :=
  p.2.1 + l.2.1 = p.1*l.1 ∧ p.2.2 + l.2.2 = p.1*l.1^2

theorem pt_eq {a b x : F × F × F} (ha : quad a x) (hb : quad b x)
    (he : a.1 = b.1) : a = b := by
  unfold quad at ha hb
  rw [he] at ha
  exact Prod.ext he (Prod.ext (add_right_cancel (ha.1.trans hb.1.symm))
    (add_right_cancel (ha.2.trans hb.2.symm)))

theorem ln_eq {a x y : F × F × F} (hx : quad a x) (hy : quad a y)
    (he : x.1 = y.1) : x = y := by
  unfold quad at hx hy
  rw [he] at hx
  exact Prod.ext he (Prod.ext (add_left_cancel (hx.1.trans hy.1.symm))
    (add_left_cancel (hx.2.trans hy.2.symm)))

theorem quad_square : NoSquare (quad (F := F)) := by
  intro a b x y ax bx by' ay hab
  have hd : (a.1-b.1)*(x.1-y.1) = 0 := by
    linear_combination -ax.1 + bx.1 - by'.1 + ay.1
  rcases mul_eq_zero.mp hd with h|h
  · exact (hab (pt_eq ax bx (sub_eq_zero.mp h))).elim
  · exact ln_eq ax ay (sub_eq_zero.mp h)

theorem quad_hex : NoHex (quad (F := F)) := by
  intro a b c x y z ax bx by' cy cz az hab hxy hxz
  have h : (a.1-b.1)*(x.1-y.1)*(x.1-z.1) = 0 := by
    linear_combination -ax.2 + bx.2 - by'.2 + cy.2 - cz.2 + az.2 +
      (y.1 + z.1) * (ax.1 - bx.1 + by'.1 - cy.1 + cz.1 - az.1)
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact hab (pt_eq ax bx (sub_eq_zero.mp h))
    · exact hxy (ln_eq bx by' (sub_eq_zero.mp h))
  · exact hxz (ln_eq ax az (sub_eq_zero.mp h))

theorem quad_edges [Fintype F] :
    Fintype.card F ^ 4 ≤ (incidence (quad (F := F))).edgeFinset.card := by
  have h := count_incidences (quad (F := F)) (T := (F × F × F) × F)
    Prod.fst (fun z => (z.2,z.1.1*z.2-z.1.2.1,z.1.1*z.2^2-z.1.2.2))
    (by intro i; simp [quad]) (fun _ _ h h' => Prod.ext h (congrArg Prod.fst h'))
  simpa only [Fintype.card_prod,pow_succ,pow_zero,one_mul,mul_assoc] using h

theorem girth_three : GirthFamily 3 := by
  refine ⟨2^4,by decide,?_⟩
  intro N
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes N
  let _ : Fact p.Prime := ⟨h⟩
  have hn : N ≤ 2*p^3 := hp.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) p).trans
    (by omega))
  obtain ⟨G,hg,he⟩ := pad (incidence (quad (F := ZMod p))) (2*p^3) 6
    (by simp [Fintype.card_sum,Fintype.card_prod,ZMod.card]; exact le_of_eq (by ring))
    (girth_six quad_square quad_hex)
  have hm := quad_edges (F := ZMod p)
  rw [ZMod.card,he] at hm
  exact ⟨_,hn,G,hg,(le_of_eq (by ring : (2*p^3)^4 = 2^4*(p^4)^3)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 3))⟩

end FixedStretch

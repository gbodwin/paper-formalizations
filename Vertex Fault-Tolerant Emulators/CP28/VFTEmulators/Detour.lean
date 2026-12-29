import VFTEmulators.Metric
import Mathlib.Tactic.NormNum

namespace VFTEmulators
open scoped ENNReal
variable {V : Type*} {G H : Graph V} {F : Finset V} {x y : V} {a : ℝ≥0∞}

theorem Route.back (p : Route G unitW F x y a) : Route G unitW F y x a := by
  induction p with
  | nil hx => exact .nil hx
  | @cons x y z a hx e p ih =>
    have q : Route G unitW F y x 1 := by
      simpa [unitW] using Route.cons (w := unitW) p.start e.rev (.nil hx)
    rw [add_comm]
    exact ih.join q

/-- A walk either travels entirely at input cost in H or reaches a dense vertex.
Both directions of the prefix are certified. -/
theorem first_dense (D : V → Prop)
    (light : ∀ x y, Adj G x y → ¬D x → Adj H x y)
    (p : Route G unitW F x y a) :
    (cost G H unitW F x y ≤ a ∧ cost G H unitW F y x ≤ a) ∨
    ∃ u b c, D u ∧ cost G H unitW F x u ≤ b ∧ cost G H unitW F u x ≤ b ∧
      Route G unitW F u y c ∧ b+c = a := by
  induction p with
  | nil hx => left; simp [cost, self _ _ hx]
  | @cons x y z a hx e p ih =>
    by_cases h : D x
    · right
      exact ⟨x,0,_,h,(self _ _ hx).le,(self _ _ hx).le,.cons hx e p,zero_add _⟩
    have l := light x y e h
    have r : cost G H unitW F x y ≤ 1 :=
      (edge _ hx p.start l).trans (edge unitW hx p.start e)
    have s : cost G H unitW F y x ≤ 1 :=
      (edge _ p.start hx l.rev).trans (edge unitW p.start hx e.rev)
    rcases ih with ⟨u,v⟩ | ⟨w,b,c,hw,u,v,q,eq⟩
    · left
      exact ⟨(tri H _ F x y z).trans (add_le_add r u),
        (tri H _ F z y x).trans ((add_le_add v s).trans_eq (add_comm _ _))⟩
    · right
      exact ⟨w,1+b,c,hw,(tri H _ F x y w).trans (add_le_add r u),
        (tri H _ F w y x).trans ((add_le_add v s).trans_eq (add_comm _ _)),
        q, by rw [add_assoc, eq]; rfl⟩

theorem dense_suffices (D : V → Prop) {r f : ℕ}
    (light : ∀ x y, Adj G x y → ¬D x → Adj H x y)
    (bridge : UnderFaults f fun F x y => D x → D y →
      cost G H unitW F x y ≤ dist G unitW F x y + r) :
    Additive G H f r := by
  intro F hF x y _ _
  refine ⟨no_contraction .., ?_⟩
  unfold dist
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro t
  change cost G H unitW F x y ≤ t.val + r
  rcases first_dense D light t.property with ⟨l,_⟩ | ⟨u,b,c,hu,l,_,p,eq⟩
  · exact l.trans le_self_add
  rw [← eq]
  apply (tri H _ F x u y).trans
  rw [add_assoc]
  apply add_le_add l
  rcases first_dense D light p.back with ⟨_,m⟩ | ⟨v,d,e,hv,_,m,q,eq'⟩
  · exact m.trans le_self_add
  have h := (bridge F hF u v p.start q.start hu hv).trans (add_le_add (dist_le q.back) le_rfl)
  exact (tri H _ F u v y).trans ((add_le_add h m).trans_eq (by rw [← eq']; ac_rfl))

theorem shortcut (hx : x ∉ F) (hy : y ∉ F) (link : x = y ∨ Adj H x y) :
    cost G H unitW F x y ≤ dist G unitW F x y := by
  rcases link with rfl | e
  · simp [cost, self _ _ hx]
  exact edge _ hx hy e

theorem via_left {u : V} {r : ℝ≥0∞}
    (hx : x ∉ F) (hu : u ∉ F) (g : Adj G x u) (h : Adj H x u)
    (p : cost G H unitW F u y ≤ dist G unitW F u y + r) :
    cost G H unitW F x y ≤ dist G unitW F x y + (2+r) := by
  have a : cost G H unitW F x u ≤ 1 := (edge _ hx hu h).trans (edge unitW hx hu g)
  have b : dist G unitW F u y ≤ 1 + dist G unitW F x y :=
    (tri G _ F u x y).trans (add_le_add (edge unitW hu hx g.rev) le_rfl)
  refine (tri H _ F x u y).trans ((add_le_add a (p.trans (add_le_add b le_rfl))).trans_eq ?_)
  rw [← one_add_one_eq_two]
  ac_rfl

theorem plus_two {u : V}
    (hx : x ∉ F) (hu : u ∉ F) (hy : y ∉ F) (g : Adj G x u) (h : Adj H x u)
    (link : u = y ∨ Adj H u y) :
    cost G H unitW F x y ≤ dist G unitW F x y + 2 := by
  simpa using via_left (y := y) (r := 0) hx hu g h (by simpa using
    (shortcut (G := G) hu hy link))

theorem plus_four {u v : V}
    (hx : x ∉ F) (hu : u ∉ F) (hv : v ∉ F) (hy : y ∉ F)
    (g : Adj G x u) (h : Adj H x u) (g' : Adj G y v) (h' : Adj H y v)
    (link : u = v ∨ Adj H u v) :
    cost G H unitW F x y ≤ dist G unitW F x y + 4 := by
  have a : cost G H unitW F v y ≤ 1 := (edge _ hv hy h'.rev).trans (edge unitW hv hy g'.rev)
  have b : dist G unitW F u v ≤ dist G unitW F u y + 1 :=
    (tri G _ F u y v).trans (add_le_add le_rfl (edge unitW hy hv g'))
  have c : cost G H unitW F u y ≤ dist G unitW F u y + 2 := by
    refine (tri H _ F u v y).trans ((add_le_add ((shortcut hu hv link).trans b) a).trans_eq ?_)
    rw [add_assoc, one_add_one_eq_two]
  convert via_left hx hu g h c using 2
  norm_num

end VFTEmulators

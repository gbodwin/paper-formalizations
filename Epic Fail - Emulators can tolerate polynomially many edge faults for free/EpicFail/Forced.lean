import EpicFail.Spine
noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {x y z u v : V} {l t a b : List V} {e : Sym2 V}
  {h : ℕ} {p q : Record V}

theorem force (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (hp : Valid H r B h p) (hq : Valid H r B h q)
    (eq : endpoints p = endpoints q) (le : r q.1 ≤ r p.1) :
    ∃ x y a b, s(x,y) ∈ insert p.1 (partners B p.1) ∧ line q = spine x y a b ∧
      Within H x a ∧ Within H y b ∧ a.length + b.length = 2*h ∧
      (endpoints p).1 = a.getLastD x ∧ (endpoints p).2 = b.getLastD y := by
  obtain ⟨l,_,fl,ll,nl,el,al⟩ := hp.flat
  obtain ⟨t,et,ft,lt,_,_,at'⟩ := hq.flat
  rw [← eq] at et ft at'
  have hit : ∃ a ∈ edges (endpoints p).1 t, a = p.1 ∨ (p.1,a) ∈ B := by
    refine exchange simple hi hd nl el (fl.trans ft.symm) ?_ ?_ (.inl ⟨by omega,?_⟩)
    · intro a ha
      exact (List.mem_append.mp ha).elim (fun h => (al a h).1) (fun h => (at' a h).1)
    · intro a ha
      exact (List.mem_append.mp ha).elim (fun h => (al a h).2.1)
        (fun h => (at' a h).2.1.trans le)
    · intro a ha block
      have same := (al a ha).2.2.resolve_right (fun no => no (in_partners.mpr (.inl block)))
      subst a
      exact (lt_irrefl (r p.1)) (Finset.mem_filter.mp (hd.1 _ block).2).2
  obtain ⟨e,he,hb⟩ := hit
  obtain ⟨x,y,a,b,hm,rfl⟩ := mark he
  obtain ⟨ia,ib⟩ := within_spine hm (fun e g => (at' e g).1)
  obtain ⟨ff,gg,_⟩ := spine_eq hm
  refine ⟨x,y,a,b,Finset.mem_insert.mpr (hb.imp_right fun h => in_partners.mpr (.inl h)),
    et.trans hm.symm,ia,ib,?_,ff,ft.symm.trans gg⟩
  have := congrArg List.length hm
  simp only [spine,List.length_append,List.length_reverse,List.length_cons] at this
  omega

theorem outside (hp : SCUM H r B h u v l t)
    (he : s(x,y) ∈ insert s(u,v) (partners B s(u,v))) :
    x ∉ l ∧ y ∉ t := by
  have nd := hp.simple
  rw [List.nodup_append,List.nodup_reverse] at nd
  rcases Finset.mem_insert.mp he with eq|ha
  · have no := nd.2.2
    have sub := nd.2.1
    simp only [List.nodup_cons,List.mem_cons,not_or] at sub
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨fun h => no _ (List.mem_reverse.mpr h) _ (by simp) rfl,sub.2.1⟩
    · exact ⟨fun h => no _ (List.mem_reverse.mpr h) _ (by simp) rfl,sub.1.2⟩
  · have out := hp.outward
    rw [chain,chain,Sym2.eq_swap (a := v) (b := u)] at out
    exact ⟨fun h => out.1.1 _ h (Finset.mem_biUnion.mpr ⟨_,ha,Sym2.mem_toFinset.mpr (by simp)⟩),
      fun h => out.2.1 _ h (Finset.mem_biUnion.mpr ⟨_,ha,Sym2.mem_toFinset.mpr (by simp)⟩)⟩

omit [DecidableEq V] in
theorem rigid (out : x ∉ l) (suf : (x::a) <:+ (u::l)) : u = x ∧ l = a := by
  obtain ⟨d,hd⟩ := suf
  cases d with
  | nil => exact List.cons.inj hd.symm
  | cons z d =>
    rw [List.cons_append] at hd
    exact (out (by rw [← (List.cons.inj hd).2]; simp)).elim

theorem leg_case (pos : 0 < h) (len : l.length = h) (good : chain B u l)
    (nd : (u::l).Nodup) (il : Within H u l) (ia : Within H x a) (out : x ∉ l)
    (eq : l.getLastD u = a.getLastD x) :
    0 < a.length ∧ ((u = x ∧ l = a) ∨ Diverge H B u x h a.length l a) := by
  refine ⟨?_,?_⟩
  · by_contra! bad
    have ha := List.eq_nil_of_length_eq_zero (by omega : a.length = 0)
    subst a
    change l.getLastD u = x at eq
    obtain ⟨d,rfl⟩ := peel_last (by omega : 0 < l.length) eq
    exact out (by simp)
  · by_cases suf : (x::a) <:+ (u::l)
    · exact .inl (rigid out suf)
    exact .inr ⟨len,rfl,eq,nd,good,il,ia,suf⟩

theorem both_legs (pos : 0 < h) (hp : SCUM H r B h u v l t)
    (he : s(x,y) ∈ insert s(u,v) (partners B s(u,v)))
    (ia : Within H x a) (ib : Within H y b)
    (eq : l.getLastD u = a.getLastD x) (eq' : t.getLastD v = b.getLastD y) :
    (Within H u l ∧ Within H v t) ∧ 0 < a.length ∧ 0 < b.length ∧
      ((u = x ∧ l = a) ∨ Diverge H B u x h a.length l a) ∧
      ((v = y ∧ t = b) ∨ Diverge H B v y h b.length t b) := by
  obtain ⟨hl,ht⟩ := outside hp he
  have nd := hp.simple
  rw [List.nodup_append,List.nodup_reverse] at nd
  have nl : (u::l).Nodup := List.nodup_cons.mpr
    ⟨fun h => nd.2.2 u (List.mem_reverse.mpr h) u (by simp) rfl,nd.1⟩
  have nt := (List.nodup_cons.mp nd.2.1).2
  have il : Within H u l := fun e g => (hp.earlier e (List.mem_append_left _ g)).1
  have it : Within H v t := fun e g => (hp.earlier e (List.mem_append_right _ g)).1
  have out := hp.outward
  rw [chain,chain] at out
  obtain ⟨pa,la⟩ := leg_case pos hp.left out.1.2 nl il ia hl eq
  obtain ⟨pb,lb⟩ := leg_case pos hp.right out.2.2 nt it ib ht eq'
  exact ⟨⟨il,it⟩,pa,pb,la,lb⟩
end EpicFail.Odd

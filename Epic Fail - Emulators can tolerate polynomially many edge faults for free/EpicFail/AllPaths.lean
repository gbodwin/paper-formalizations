import EpicFail.GeneralMeets
noncomputable section
namespace EpicFail.Odd
variable {V : Type*} [DecidableEq V] {H : Edges V} {B : Blocks V}
  {r : Sym2 V → ℕ} {u v w z : V} {p q c d : List V}
  {h m D : ℕ}

/-- Definition 7 with both paths directed from the same start to the same end.
All choices of direction for both middle edges are included. -/
def IsMeet (H : Edges V) (r : Sym2 V → ℕ) (B : Blocks V) (h : ℕ) (P Q : List V) :=
  P ≠ Q ∧ ∃ u v w z p q c d, SCUM H r B h u v p q ∧ SCUM H r B h w z c d ∧
    p.getLastD u = c.getLastD w ∧ q.getLastD v = d.getLastD z ∧
    P = spine u v p q ∧ Q = spine w z c d

theorem SCUM.flat (hp : SCUM H r B h u v p q) :
    ∃ a, spine u v p q = (p.getLastD u)::a ∧ a.getLastD (p.getLastD u) = (q.getLastD v) ∧
      a.length = 2*h+1 ∧ (edges (p.getLastD u) a).Nodup ∧ s(u,v) ∈ edges (p.getLastD u) a ∧
      ∀ e ∈ edges (p.getLastD u) a, e ∈ H ∧ r e ≤ r s(u,v) ∧
        (e = s(u,v) ∨ e ∉ partners B s(u,v)) := by
  obtain ⟨a,eq,_⟩ := unwind u p (v::q)
  obtain ⟨_,hf,he⟩ := spine_eq eq
  change spine u v p q = (p.getLastD u) :: a at eq
  change edges (p.getLastD u) a = _ at he
  refine ⟨a,eq,hf,?_,edge_nodup (eq ▸ (show (spine u v p q).Nodup from hp.simple)),?_,?_⟩
  · have len := congrArg List.length eq
    simp only [spine,List.length_append,List.length_reverse,List.length_cons,hp.left,
      hp.right] at len
    omega
  · rw [he]; simp
  · rw [he]
    intro e hm
    simp only [List.mem_append,List.mem_reverse,List.mem_cons] at hm
    have mid := hp.middle
    have earlier := hp.earlier
    have out := hp.outward
    rw [chain,chain,Sym2.eq_swap (a := v) (b := u)] at out
    rcases hm with hl|rfl|ht
    · obtain ⟨hm,hr⟩ := earlier _ (List.mem_append_left _ hl)
      exact ⟨hm,hr.le,.inr (not_partner out.1.1 hl)⟩
    · exact ⟨mid,le_rfl,.inl rfl⟩
    · obtain ⟨hm,hr⟩ := earlier _ (List.mem_append_right _ ht)
      exact ⟨hm,hr.le,.inr (not_partner out.2.1 ht)⟩

theorem marked (simple : ∀ x, s(x,x) ∉ H) (hi : Set.InjOn r (H : Set _))
    (hd : Double H r (2*h+1) B) (hp : SCUM H r B h u v p q) (hq : SCUM H r B h w z c d)
    (eq : p.getLastD u = c.getLastD w) (eq2 : q.getLastD v = d.getLastD z) (le : r s(w,z) ≤ r s(u,v)) :
    ∃ x y a b, s(x,y) ∈ insert s(u,v) (partners B s(u,v)) ∧ spine w z c d = spine x y a b ∧
      Within H x a ∧ Within H y b ∧ a.length + b.length = 2*h ∧
      (p.getLastD u) = a.getLastD x ∧ (q.getLastD v) = b.getLastD y := by
  obtain ⟨l,_,fl,ll,nl,el,al⟩ := hp.flat
  obtain ⟨t,et,ft,lt,_,_,at'⟩ := hq.flat
  rw [← eq] at et ft at'
  rw [← eq2] at ft
  have hit : ∃ a ∈ edges (p.getLastD u) t, a = s(u,v) ∨ (s(u,v),a) ∈ B := by
    refine exchange simple hi hd nl el (fl.trans ft.symm) ?_ ?_ (.inl ⟨by omega,?_⟩)
    · intro a ha
      exact (List.mem_append.mp ha).elim (fun h => (al a h).1) (fun h => (at' a h).1)
    · intro a ha
      exact (List.mem_append.mp ha).elim (fun h => (al a h).2.1)
        (fun h => (at' a h).2.1.trans le)
    · intro a ha block
      have same := (al a ha).2.2.resolve_right (fun no => no (in_partners.mpr (.inl block)))
      subst a
      exact (lt_irrefl (r s(u,v))) (Finset.mem_filter.mp (hd.1 _ block).2).2
  obtain ⟨e,he,hb⟩ := hit
  obtain ⟨x,y,a,b,hm,rfl⟩ := mark he
  obtain ⟨ia,ib⟩ := within_spine hm (fun e g => (at' e g).1)
  obtain ⟨ff,gg,_⟩ := spine_eq hm
  refine ⟨x,y,a,b,Finset.mem_insert.mpr (hb.imp_right fun h => in_partners.mpr (.inl h)),
    et.trans hm.symm,ia,ib,?_,ff,ft.symm.trans gg⟩
  have := congrArg List.length hm
  simp only [spine,List.length_append,List.length_reverse,List.length_cons] at this
  omega

variable {α : Type*} [DecidableEq α]
def both (S : Edges V) (T : V → V → Finset α) :=
  S.biUnion fun e => T (Three.ends e).1 (Three.ends e).2 ∪ T (Three.ends e).2 (Three.ends e).1

omit [DecidableEq V] in
theorem two_bound (S : Edges V) (T : V → V → Finset α)
    (cap : ∀ u v, s(u,v) ∈ S → (T u v).card ≤ m) :
    (both S T).card ≤ S.card * (2*m) := by
  apply Finset.card_biUnion_le_card_mul
  intro e he
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (cap _ _ (by rw [Three.spec]; exact he))
    (cap _ _ (by rw [Sym2.eq_swap,Three.spec]; exact he)))

omit [DecidableEq V] in
theorem two_mem {S : Edges V} {T : V → V → Finset α} {a : α}
    (hs : s(u,v) ∈ S) (ht : a ∈ T u v) : a ∈ both S T := by
  refine Finset.mem_biUnion.mpr ⟨_,hs,Finset.mem_union.mpr ?_⟩
  rcases Sym2.eq_iff.mp (Three.spec s(u,v)) with ⟨h,g⟩|⟨h,g⟩
  · left; rw [h,g]; exact ht
  · right; rw [h,g]; exact ht

def symmClosure (S : Finset (List V × List V)) := S ∪ S.image Prod.swap
theorem closure_bound (S : Finset (List V × List V)) :
    (symmClosure S).card ≤ 2*S.card := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

end EpicFail.Odd

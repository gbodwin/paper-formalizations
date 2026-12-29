import PathDiscrepancy.Junction

/-! Local step of degree-two suppression. Discard a single cut on an original edge. -/
namespace PathDiscrepancy.Grid
open Finset Ordered Drawing
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {C : Finset R} {ψ : ℕ → R} {K : Finset (Site C)} {E : Finset Edge}
variable {p q r : Site C} {e f : Edge} {B D : Site C → Prop}

def dropSite (B : Site C → Prop) (q v : Site C) := B v ∧ v ≠ q

omit [IsStrictOrderedRing R] in
theorem segment.restrict (a : segment E ψ B p q) (sub : ∀ x, D x → B x)
    (dp : D p) (dq : D q) : segment E ψ D p q := by
  obtain ⟨e,he,i,m,n,_,_,gap⟩ := a
  exact ⟨e,he,i,m,n,m ▸ dp,n ▸ dq,fun z l u h => gap z l u (sub _ h)⟩

omit [IsStrictOrderedRing R] in
theorem network.restrict (a : network E ψ B p q) (sub : ∀ x, D x → B x)
    (dp : D p) (dq : D q) : network E ψ D p q :=
  a.imp (fun h => h.restrict sub dp dq) (fun h => h.restrict sub dq dp)

omit [IsStrictOrderedRing R] in
theorem network.drop (a : network E ψ B p r) (ne : p ≠ q) (nr : r ≠ q) :
    network E ψ (dropSite B q) p r := by
  apply a.restrict (fun _ h => h.1)
  · refine ⟨?_,ne⟩
    rcases a with ⟨_,_,_,m,_,h,_⟩|⟨_,_,_,_,m,_,h,_⟩ <;> exact m.symm ▸ h
  · refine ⟨?_,nr⟩
    rcases a with ⟨_,_,_,_,m,_,h,_⟩|⟨_,_,_,m,_,h,_⟩ <;> exact m.symm ▸ h

theorem Protected.bypass_right (g : Protected ψ E K) (out : q ∉ K)
    (a : segment E ψ B p q) (b : segment E ψ B q r) (W : R) :
    segment E ψ (dropSite B q) p r ∧ tariff W p q + tariff W q r = tariff W p r := by
  obtain ⟨e,he,ae⟩ := a
  obtain ⟨f,hf,bf⟩ := b
  change sectionOf ψ e B p q at ae
  change sectionOf ψ f B q r at bf
  obtain rfl := g.unique out he hf ae.ends.2 bf.ends.1
  obtain ⟨⟨l,pq,_⟩,mp,mq,bp,_,gap⟩ := ae
  obtain ⟨⟨_,qr,u⟩,_,mr,_,br,gap'⟩ := bf
  refine ⟨⟨e,he,⟨l,pq.trans qr,u⟩,mp,mr,⟨bp,?_⟩,⟨br,?_⟩,?_⟩,?_⟩
  · exact fun h => pq.ne (congrArg (fun v : Site C => v.1.val) (mp.trans h))
  · exact fun h => qr.ne' (congrArg (fun v : Site C => v.1.val) (mr.trans h))
  · intro z left right hz
    rcases lt_trichotomy z.val q.1.val with lt|eq|gt
    · exact gap z left lt hz.1
    · exact hz.2 ((congrArg (mark ψ e) (Subtype.ext eq)).trans mq.symm)
    exact gap' z gt right hz.1
  rw [mp,mq,mr]
  exact tariff_add ψ e W pq qr

theorem Protected.bypass (g : Protected ψ E K) (out : q ∉ K)
    (a : network E ψ B p q) (b : network E ψ B q r) (ne : p ≠ r) (W : R) :
    network E ψ (dropSite B q) p r ∧ tariff W p q + tariff W q r = tariff W p r := by
  rcases a with a|a <;> rcases b with b|b
  · obtain ⟨h,c⟩ := g.bypass_right out a b W
    exact ⟨.inl h,c⟩
  · obtain ⟨e,he,ae⟩ := a
    obtain ⟨f,hf,bf⟩ := b
    change sectionOf ψ e B p q at ae
    change sectionOf ψ f B r q at bf
    obtain rfl := g.unique out he hf ae.ends.2 bf.ends.2
    exact (ne (ae.incoming bf)).elim
  · obtain ⟨e,he,ae⟩ := a
    obtain ⟨f,hf,bf⟩ := b
    change sectionOf ψ e B q p at ae
    change sectionOf ψ f B q r at bf
    obtain rfl := g.unique out he hf ae.ends.1 bf.ends.1
    exact (ne (ae.outgoing bf)).elim
  obtain ⟨h,c⟩ := g.bypass_right out b a W
  refine ⟨.inr h,?_⟩
  rw [tariff_symm W p q,tariff_symm W q r,add_comm,c,tariff_symm]

end PathDiscrepancy.Grid

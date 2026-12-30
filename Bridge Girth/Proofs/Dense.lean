import Clean
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {A : P → P → Prop} {B : P × Nat → P × Nat → Prop}
    {s : Rows P V} {ps : List P} {vs : List V} {k T p n : Nat}

noncomputable def retained (s : Rows P V) (K : P → V → Prop) :=
  select s (fun x => K x.1 x.2)

theorem halfSize (nd : s.Nodup) {K : P → V → Prop} (half : Half (inc s) K) :
    s.length ≤ 2*(retained s K).length := by
  classical
  let pay := fun v => Classical.choose (half v)
  have spec := fun v => Classical.choose_spec (half v)
  let g := fun (x : P × V) => ((pay x.2 x.1).1,x.2)
  let f := fun (x : P × V) => (g x,(pay x.2 x.1).2)
  let t := retained s K
  let target := t.map (fun x => (x,true)) ++ t.map (fun x => (x,false))
  have le : s.length ≤ target.length := by
    apply cardMap (f := f) nd
    · rintro ⟨p,v⟩ mem
      have fits : g (p,v) ∈ t := sel.mpr ((spec v).1 p mem)
      unfold f target
      simp only [List.mem_append]
      cases (pay (p,v).2 (p,v).1).2 with
      | true => exact .inl (List.mem_map.mpr ⟨_,fits,rfl⟩)
      | false => exact .inr (List.mem_map.mpr ⟨_,fits,rfl⟩)
    · rintro ⟨p,v⟩ _ ⟨q,w⟩ _ eq
      obtain ⟨a,b⟩ := Prod.mk.inj eq
      obtain ⟨c,d⟩ := Prod.mk.inj a
      change v = w at d
      subst w
      exact Prod.ext ((spec v).2 p q (Prod.ext c b)) rfl
  simpa [target,t,Nat.two_mul] using le

theorem Data.filtered (d : Data E s ps vs) (K : P → V → Prop) :
    Data (restrict E K) (retained s K) ps vs := by
  have e : inc (retained s K) = (fun p x => inc s p x ∧ K p x) := by
    funext p x
    exact propext sel
  refine ⟨?_,sub.nodup d.nd,d.labels,d.vertices,fun x hx => d.row x (sel.mp hx).1,
    fun x hx => d.col x (sel.mp hx).1⟩
  rw [e]
  exact d.sys.restrictTo K

theorem Data.linear (d : Data E s ps vs) (rank : P → Nat)
    (inj : ∀ p ∈ ps, ∀ q ∈ ps, rank p = rank q → p = q) :
    Linear (restrict E (keep E rank)) := by
  intro p q x y a b
  rcases Nat.lt_trichotomy (rank p) (rank q) with lt|eq|lt
  · have seen := b.2.1
    rw [keep] at seen
    exact seen p lt ⟨x,b.1,a.1⟩ a.2.2
  · have same := inj p (d.row (p,x) (d.sys.support a.1).1)
      q (d.row (q,y) (d.sys.support b.1).1) eq
    subst q
    exact d.sys.irr (d.sys.trans a.1 b.1)
  · have seen := a.2.1
    rw [keep] at seen
    exact seen q lt ⟨y,a.1,b.1⟩ b.2.2

theorem original {K : P → V → Prop}
    (sol : Solution (retained s K) (restrict E K) B k p n T) :
    Solution s E B k p n T := by
  obtain ⟨u,l,r,data,free,upper,lower,L,R,image,inj⟩ := sol
  have eq : induced E u = induced (restrict E K) u := by
    funext q x y
    apply propext
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨a,b,c,(sel.mp (image (q,x) a)).2,(sel.mp (image (q,y) b)).2⟩
    · rintro ⟨a,b,c,_⟩
      exact ⟨a,b,c⟩
  rw [← eq] at data free
  exact ⟨u,l,r,data,free,upper,lower,L,R,fun z hz => (sel.mp (image z hz)).1,inj⟩

/-- Unconditional finite-cutoff cleaning, including the dense regime.
The input may be any positive table. No projection or cycle hypothesis. -/
theorem Data.unorderedSix (d : Data E s ps vs) (pos : 0 < s.length)
    (free : Free E All k) (cut : k ≤ 6) : Solution s E All k ps.length vs.length s.length := by
  by_cases small : k ≤ 3
  · exact d.small pos free small (by unfold Respect; intros; trivial)
  obtain ⟨rank,inj⟩ := ranking ps
  let K := keep E rank
  have half := halfSize d.nd (d.sys.halfKeep free (by omega) rank)
  have slim := d.filtered K
  have lin := d.linear rank inj
  apply original (K := K)
  exact slim.solve pos sub.length_le half (A := All) (by unfold Respect; intros; trivial)
    (fun ref => ref.cutSix slim.sys.orders (free.restrictTo K) lin cut)

/-- Ordered cleaning through three needs no extra hypothesis. -/
theorem Data.orderedThree (d : Data E s ps vs) (pos : 0 < s.length)
    (free : Free E A k) (cut : k ≤ 3) :
    Solution s E (ordered A) k ps.length vs.length s.length :=
  d.small pos free cut (respects A)

/-- Ordered cleaning through five on a source without directed 2-cycles. -/
theorem Data.orderedFive (d : Data E s ps vs) (pos : 0 < s.length)
    (free : Free E A k) (lin : Linear E) (cut : k ≤ 5) :
    Solution s E (ordered A) k ps.length vs.length s.length :=
  d.orderedGap pos free lin lin.gap cut
end Bridge.Clean

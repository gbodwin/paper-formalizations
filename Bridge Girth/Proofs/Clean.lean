import Regular
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {A : P → P → Prop} {B : P × Nat → P × Nat → Prop}
    {s : Rows P V} {ps : List P} {vs : List V} {k T : Nat}

structure Data (E : Edge P V) (s : Rows P V) (ps : List P) (vs : List V) : Prop where
  sys : System E (inc s)
  nd : s.Nodup
  labels : ps.Nodup
  vertices : vs.Nodup
  row : ∀ x ∈ s, x.1 ∈ ps
  col : ∀ x ∈ s, x.2 ∈ vs

/-- The cleaned system lives on finite active sets of tagged paths and nodes.
Its path order at a tagged label is restricted from the original path. -/
def Solution (s : Rows P V) (E : Edge P V) (B : P × Nat → P × Nat → Prop) (k p n T : Nat) : Prop :=
  ∃ (u : Expanded P V) (qs : List (P × Nat)) (ws : List (V × Nat)),
    Data (induced E u) u qs ws ∧ Free (induced E u) B k ∧
    u.length ≤ T ∧ T ≤ 16 * u.length ∧
    Regular u Prod.fst qs p T ∧ Regular u Prod.snd ws n T ∧
    (∀ z ∈ u, (z.1.1,z.2.1) ∈ s) ∧
    (∀ a ∈ u, ∀ b ∈ u, a.1.1 = b.1.1 → a.2.1 = b.2.1 → a = b)

theorem Data.solve (d : Data E s ps vs) (posT : 0 < T) (le : s.length ≤ T)
    (half : T ≤ 2*s.length) (ord : Respect A B)
    (safe : ∀ {F : Edge (P × Nat) (V × Nat)}, Refinement E A F B Prod.fst Prod.fst → Free F B k) :
    Solution s E B k ps.length vs.length T := by
  have pos : 0 < s.length := by omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil s (List.length_pos_iff.mp pos)
  have py := List.length_pos_of_mem (d.row x hx)
  have pz := List.length_pos_of_mem (d.col x hx)
  obtain ⟨rank,inj⟩ := ranking ps
  obtain ⟨t,l,r,ts,frac,L,R⟩ := both d.nd d.labels d.vertices py pz d.row d.col
    (rowSide d.sys) (colSide rank inj d.row) le half
  let f := tag s Prod.fst (along E) (width T ps.length)
  let g := tag s Prod.snd (across rank) (width T vs.length)
  have h : Lifted f g := ⟨fun _ => rfl,fun _ => rfl⟩
  let u := t.map (pair f g)
  have len : u.length = t.length := List.length_map _
  have el : Eligible u Prod.fst l ps.length T := Eligible.map L
  have er : Eligible u Prod.snd r vs.length T := Eligible.map R
  have bound : T ≤ 16*u.length := len.symm ▸ frac
  refine ⟨u,l,r,⟨h.system d.sys ts,mapDistinct (ts.nodup d.nd) (fun a _ b _ => h.inject a b),
    el.nd,er.nd,el.cover,er.cover⟩,?_,?_,bound,el.regular posT bound,er.regular posT bound,?_,?_⟩
  · exact safe (liftRef d.sys ts _ h.col ord)
  · rw [len]; exact Nat.le_trans ts.length_le le
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact ts.subset ha
  · intro a ha b hb eq1 eq2
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact congrArg (pair f g) (Prod.ext eq1 eq2)

/-- Child path order compares parents first, then block indices. -/
def ordered (A : P → P → Prop) (p q : P × Nat) :=
  A p.1 q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

structure Strict (A : P → P → Prop) : Prop where
  irr : ∀ p, ¬ A p p
  trans : ∀ p q r, A p q → A q r → A p r
  total : ∀ p q, p ≠ q → A p q ∨ A q p

theorem Strict.lift (h : Strict A) : Strict (ordered A) := by
  constructor
  · intro p he
    exact he.elim (h.irr _) (fun a => Nat.lt_irrefl _ a.2)
  · intro p q r pq qr
    rcases pq with a|⟨e,b⟩ <;> rcases qr with c|⟨d,f⟩
    · exact .inl (h.trans _ _ _ a c)
    · left; rw [← d]; exact a
    · left; rw [e]; exact c
    · exact .inr ⟨e.trans d,Nat.lt_trans b f⟩
  · intro p q ne
    by_cases e : p.1 = q.1
    · have diff : p.2 ≠ q.2 := fun eq => ne (Prod.ext e eq)
      exact (Nat.lt_or_gt_of_ne diff).imp (fun a => .inr ⟨e,a⟩) (fun a => .inr ⟨e.symm,a⟩)
    · exact (h.total _ _ e).imp Or.inl Or.inl

theorem respects (A : P → P → Prop) : Respect A (ordered A) :=
  fun _ _ h ne => h.resolve_right (fun z => ne z.1)

theorem Data.small (d : Data E s ps vs) (pos : 0 < s.length)
    (free : Free E A k) (cut : k ≤ 3) (ord : Respect A B) :
    Solution s E B k ps.length vs.length s.length :=
  d.solve pos (Nat.le_refl _) (by omega) ord
    (fun ref => ref.cutThree d.sys.orders free cut)

theorem Data.orderedGap (d : Data E s ps vs) (pos : 0 < s.length)
    (free : Free E A k) (lin : Linear E) {c : Nat} (gap : Gap E c) (cut : k ≤ c+3) :
    Solution s E (ordered A) k ps.length vs.length s.length :=
  d.solve pos (Nat.le_refl _) (by omega) (respects A)
    (fun ref => ref.project d.sys.orders free gap (.inr ⟨lin,cut⟩))

theorem Data.unorderedGap (d : Data E s ps vs) (pos : 0 < s.length)
    (free : Free E All k) (lin : Linear E) {c : Nat} (gap : Gap E c) (cut : k ≤ c+4) :
    Solution s E All k ps.length vs.length s.length :=
  d.solve pos (Nat.le_refl _) (by omega) (A := All) (by unfold Respect; intros; trivial)
    (fun ref => ref.projectAll d.sys.orders free gap lin cut)
end Bridge.Clean

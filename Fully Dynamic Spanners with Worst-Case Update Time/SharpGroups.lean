import SharpIncidence
namespace DynamicSpanners.Sharp
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Every edge outside the final residual is covered inside its own group's
part of the output. No center, sampling, or group insertion rule is assumed. -/
def Inside (k : ℕ) (gs : List (Graph V)) (H R : Graph V) :=
  ∀ g ∈ gs, ∀ ⦃u v⦄, Adj g u v → Adj R u v ∨ Within (restrictTo g H) k u v

omit [Fintype V] in
theorem restrict_sub {g h a : Graph V} (i : Sub a g) (j : Sub a h) :
    Sub a (restrictTo g h) := by
  intro u v m
  rcases j m with x | x
  · exact .inl (mem_filter.mpr ⟨x,i m⟩)
  · exact .inr (mem_filter.mpr ⟨x,(i m).rev⟩)

omit [Fintype V] in
theorem different {g h H : Graph V} (clean : Simple (g ∪ h)) (dis : Disjoint g h) :
    Disjoint (restrictTo g H) (restrictTo h H) := by
  apply disjoint_left.mpr
  rintro ⟨u,v⟩ a b
  have x : Adj g u v := (mem_filter.mp a).2
  have y : Adj h u v := (mem_filter.mp b).2
  rcases x with x | x <;> rcases y with y | y
  · exact disjoint_left.mp dis x y
  · exact clean (mem_union.mpr (.inl x)) (mem_union.mpr (.inr y))
  · exact clean (mem_union.mpr (.inl x)) (mem_union.mpr (.inr y))
  · exact disjoint_left.mp dis x y

omit [Fintype V] in
theorem split_size {g h : Graph V} (H : Graph V) (clean : Simple (g ∪ h)) (dis : Disjoint g h) :
    (restrictTo g H).card + (restrictTo h H).card = (restrictTo (g ∪ h) H).card := by
  rw [← card_union_of_disjoint (different clean dis)]
  congr 1
  ext ⟨u,v⟩
  simp only [restrictTo,mem_union,mem_filter]
  simp only [Adj,mem_union]
  tauto

omit [LinearOrder V] [Fintype V] in
theorem inherit_simple {g h : Graph V} (simple : Simple h) (sub : g ⊆ h) : Simple g :=
  fun _ _ x y => simple (sub x) (sub y)

theorem group_bound {k s : ℕ} {gs : List (Graph V)} {H R : Graph V}
    (clean : Simple (combine gs)) (pack : Packed s gs) (inside : Inside k gs H R) :
    (unpaid (combine gs) R).card ≤ 2*s*(restrictTo (combine gs) H).card := by
  induction gs with
  | nil => simp [unpaid,combine]
  | cons g gs ih =>
    obtain ⟨deg,dis,pack⟩ := pack
    rw [combine] at clean ⊢
    have localClean := inherit_simple clean subset_union_left
    have ch := ih (inherit_simple clean subset_union_right) pack
      (fun x m => inside x (List.mem_cons_of_mem _ m))
    have sub : unpaid g R ⊆ exposed g (restrictTo g H) := by
      rintro ⟨u,v⟩ m
      obtain ⟨a,b⟩ := mem_filter.mp m
      have z := inside g (List.mem_cons_self ..) (.inl a)
      exact mem_filter.mpr ⟨a,touches localClean a (z.resolve_left b)⟩
    have oneGroup := (card_le_card sub).trans (exposure _ deg)
    have eq : unpaid (g ∪ combine gs) R = unpaid g R ∪ unpaid (combine gs) R := by
      ext e
      simp only [unpaid,mem_filter,mem_union]
      tauto
    rw [eq,← split_size H clean dis,Nat.mul_add]
    exact (card_union_le ..).trans (Nat.add_le_add oneGroup ch)

theorem capacity {k s D : ℕ} {gs : List (Graph V)} {H R : Graph V}
    (clean : Simple (combine gs)) (pack : Packed s gs)
    (inside : Inside k gs H R) (cap : Degree R D) :
    (combine gs).card ≤ Fintype.card V * D + 2*s*H.card :=
  (residual_charge clean R).trans (Nat.add_le_add (degree_size cap)
    ((group_bound clean pack inside).trans (Nat.mul_le_mul_left _ (card_filter_le ..))))

/-- The hypotheses hold for the actual union of group results, also when
the final output contains additional edges or stores a different orientation. -/
theorem from_partial {k d : ℕ} {gs : List (Graph V)} {H : Graph V}
    (a r : Graph V → Graph V)
    (ok : ∀ g ∈ gs, ∃ z, Partial k d z g (a g) (r g))
    (keep : Sub (combine (gs.map a)) H) :
    Inside k gs H (combine (gs.map r)) ∧ Degree (combine (gs.map r)) (gs.length*d) := by
  have part {g} (m : g ∈ gs) (f : Graph V → Graph V) : Sub (f g) (combine (gs.map f)) := by
    apply Sub.of_subset
    clear keep ok
    induction gs with
    | nil => simp at m
    | cons x xs ih =>
      rw [List.map_cons,combine]
      rcases List.mem_cons.mp m with rfl | n
      · exact subset_union_left
      · exact (ih n).trans subset_union_right
  constructor
  · intro g m u v e
    obtain ⟨_,p⟩ := ok g m
    exact (p.cover e).imp (fun h => part m r h)
      fun h => h.mono (restrict_sub p.left ((part m a).trans keep))
  · clear keep part
    induction gs with
    | nil => simp [combine,Degree,out]
    | cons g gs ih =>
      obtain ⟨_,p⟩ := ok g (List.mem_cons_self ..)
      have rest := ih fun x m => ok x (List.mem_cons_of_mem _ m)
      intro u
      rw [List.map_cons,combine,List.length_cons,Nat.succ_mul,Nat.add_comm]
      have eq : out (r g ∪ combine (gs.map r)) u = out (r g) u ∪ out (combine (gs.map r)) u :=
        by ext; simp [out]
      rw [eq]
      exact (card_union_le ..).trans (Nat.add_le_add (p.degree u) (rest u))

theorem actual {gs : List (Graph V)} (mode : Mode) (S : Finset V) (d : ℕ)
    (hit : ∀ g ∈ gs, Hits g S d) {H : Graph V} (keep : Sub (emitAll mode S gs) H) :
    Inside mode.k gs H (remnant d gs) ∧ Degree (remnant d gs) (gs.length*d) :=
  from_partial (fun g => mode.emit g S) (B d)
    (fun g m => ⟨_,partialAt mode g S d (hit g m)⟩) keep
end DynamicSpanners.Sharp

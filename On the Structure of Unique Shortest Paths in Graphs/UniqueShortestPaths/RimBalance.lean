import UniqueShortestPaths.Bordered

/-! Two local questions from pp. 8 and 29. Unmatched directed occurrences
admit a successor permutation, and a fixed corner gluing cannot be split. -/
noncomputable section
namespace UniqueShortestPaths
open Surface Set Pairing
open scoped Classical
variable {I V W : Type*} {P Q : I → Path V}

theorem Pairing.no_split [Finite I] (b : Pairing P Q) (L : Corner P → W) (R : Corner Q → W)
    (h : ∀ d, L (foot P d) = R (foot Q (b.glue d)) ∧ L (tip P d) = R (tip Q (b.glue d)))
    {x y : AllCorners P Q} (eq : b.vertex x = b.vertex y) :
    Sum.elim L R x = Sum.elim L R y := by
  have step (j : AllCorners P Q) : Sum.elim L R j = Sum.elim L R (b.turn j) := by
    cases j with
    | inl k =>
      change L k = R (b.outMap k)
      simpa [outMap] using (h ((foot P).symm k)).1
    | inr k =>
      have he (p) : L p = R (b.inMap p) := by
        simpa [inMap] using (h ((tip P).symm p)).2
      change R k = L (b.inMap.symm k)
      rw [he,Equiv.apply_symm_apply]
  obtain ⟨n,rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq ((b.link _ _).mp eq)
  clear eq
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact ih.trans (step _)

namespace RimBalance
theorem values (P : I → Path V) (d : Dart P) :
    ends P d = (color P (foot P d),color P (tip P d)) := by
  cases d with
  | inl i => rw [foot_close,tip_close]; simp [ends,color]
  | inr t => rw [foot_ordinary,tip_ordinary]; exact (Path.endpoints _ _).symm

variable [Fintype I]
theorem closed (P : I → Path V) (g : V → ℕ) :
    ∑ d, g (ends P d).1 = ∑ d, g (ends P d).2 := by
  simp only [values]
  exact (Equiv.sum_comp (foot P) (g ∘ color P)).trans (Equiv.sum_comp (tip P) (g ∘ color P)).symm

abbrev Gaps (m : Dart Q ↪ Dart P) := {d : Dart P // d ∉ range m}

theorem cancel (m : Dart Q ↪ Dart P) (h : ∀ d, ends P (m d) = ends Q d) (g : V × V → ℕ) :
    (∑ d, g (ends Q d)) + (∑ d : Gaps m, g (ends P d.val)) =
      ∑ d, g (ends P d) := by
  have e : (∑ d, g (ends Q d)) = ∑ d : range m, g (ends P d.val) :=
    Fintype.sum_equiv (Equiv.ofInjective _ m.injective) _ _
      (fun d => congrArg g (h d).symm)
  rw [e]
  convert Fintype.sum_subtype_add_sum_subtype (fun d => d ∈ range m) (fun d => g (ends P d)) using 2
  congr 2
  exact Subsingleton.elim _ _

/-- Every permutation orbit is a closed directed trail, with no occurrence
reused or omitted. Geometric parallel sides have separate indices. -/
theorem cycles (m : Dart Q ↪ Dart P) (h : ∀ d, ends P (m d) = ends Q d) :
    ∃ f : Equiv.Perm (Gaps m), ∀ d, (ends P d.val).2 = (ends P (f d).val).1 := by
  let t (d : Gaps m) := (ends P d.val).2
  let s (d : Gaps m) := (ends P d.val).1
  have eq (v : V) : Fintype.card {d // t d = v} = Fintype.card {d // s d = v} := by
    let g := fun x : V => if x = v then 1 else 0
    have ht := cancel m h (g ∘ Prod.snd)
    have hs := cancel m h (g ∘ Prod.fst)
    simp only [Function.comp_apply,closed P g,closed Q g] at ht hs
    have he := Nat.add_left_cancel (ht.trans hs.symm)
    simpa [Fintype.card_subtype,t,s,g,Finset.sum_boole] using he
  let e := fun x => Fintype.equivOfCardEq (eq x)
  refine ⟨(Equiv.sigmaFiberEquiv t).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv s)),fun d => ?_⟩
  exact (e (t d) ⟨d,rfl⟩).property.symm

end RimBalance
end UniqueShortestPaths
end

noncomputable section
namespace UniqueShortestPaths.Surface.Bordered
open Set RimBalance Pairing
open scoped Classical
variable {I V E L X : Type*} [TopologicalSpace X] {P Q : I → Path V}

theorem boundary_cycles (d : Bordered I V E L X) (ha : d.Oriented)
    (w : Words d.s d.F (d.k ∘ d.close) (fun _ => false) P)
    (z : Words (d.s.select d.k) d.G d.close (fun _ => true) Q) :
    ∃ m : Dart Q ↪ Dart P,
      (∀ x r, r ∈ innerSeg → (d.s.edge (w.name x) r ∈ d.boundary ↔ x ∉ range m)) ∧
      ∃ f : Equiv.Perm (Gaps m), ∀ x, (ends P x.val).2 = (ends P (f x).val).1 := by
  let _ := d.hausdorff
  let _ := d.finite.1
  let _ := Fintype.ofFinite I
  let a := Equiv.ofBijective w.name (w.bijective d.left)
  let m : Dart Q ↪ Dart P :=
    (Function.Embedding.trans ⟨z.name,(z.bijective d.right).1⟩ d.k).trans a.symm.toEmbedding
  have he (y) : w.name (m y) = d.k (z.name y) := a.apply_symm_apply _
  refine ⟨m,?_,cycles m ?_⟩
  · intro x r hr
    constructor
    · rintro h ⟨y,rfl⟩
      exact ((d.interior _ _ hr).mpr ⟨z.name y,(he y).symm⟩) h
    intro hx
    by_contra hn
    obtain ⟨l,hl⟩ := (d.interior _ _ hr).mp hn
    obtain ⟨y,rfl⟩ := (z.bijective d.right).2 l
    exact hx ⟨y,(w.bijective d.left).1 ((he y).trans hl)⟩
  intro y
  have h := he y
  have e := d.signs ha (w.round _) (z.round _) (w.positions (m y)).2 (z.positions y).2 h
  rw [w.label,z.label,h]
  simp [Round.direction,e,Skeleton.select]

end UniqueShortestPaths.Surface.Bordered
end

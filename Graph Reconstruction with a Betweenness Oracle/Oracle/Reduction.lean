import Oracle.Bridges

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} {G H : SimpleGraph V} {X : Finset V} {r : V}
  {D m C : ℕ} {ε : ℚ}

/-- A common per-call cap C for all the subproblems up to m. For each public
SPG and outside vertex, the same program must work for all consistent inputs.
The solver can be randomized, with error at most ε per call. -/
def BoundarySolver (V : Type) (D m C : ℕ) (ε : ℚ) :=
  ∀ (G : SimpleGraph V) (r s v : V) (X : Finset V), X.card ≤ m →
    Star G r X → Bound G D → Geodetic G → s ∈ X → v ∈ X → ¬Bet G r s v →
    Solves (fun H => (Same G H r X ∧ Bound H D ∧ Geodetic H) ∧ ¬Bet H r s v)
      (fun H y => y = boundary (desc G r X s) v H) C ε

/-- The interface is inhabited by the actual two-stage search in Lemma 33. -/
theorem search_solver (V : Type) (pos : 0 < D) (m : ℕ) :
    BoundarySolver V D m (2+3*D*(Nat.log 2 m+2)) 0 := by
  intro G r s v X sz st bd _ hs hv _
  have q := (lemma33 st bd pos hv hs).weaken (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right sz) _)) _)
  exact (q.restrict (fun _ h => ⟨h.1.1,h.1.2.2,h.2⟩)).solve (fun _ _ => rfl)

def glue (R : Finset V) (f : V → V → Prop) (a : (V → V → Prop) × (V → V → Prop))
    (u v : V) := a.1 u v ∨ a.2 u v ∨ (u ∈ R ∧ f u v) ∨ (v ∈ R ∧ f v u)

theorem glue_correct {L R : Finset V} {f : V → V → Prop}
    (sub : L ⊆ X) (eq : R = X \ L)
    (p : ∀ u ∈ R, f u = boundary L u H) :
    glue R f (induced L H,induced R H) = induced X H := by
  subst R
  funext u v
  refine propext ⟨?_,?_⟩
  · rintro (a|a|⟨hu,h⟩|⟨hv,h⟩)
    · exact ⟨sub a.1,sub a.2.1,a.2.2⟩
    · exact ⟨(mem_sdiff.mp a.1).1,(mem_sdiff.mp a.2.1).1,a.2.2⟩
    · rw [p u hu] at h
      exact ⟨(mem_sdiff.mp hu).1,sub h.1,h.2⟩
    · rw [p v hv] at h
      exact ⟨sub h.1,(mem_sdiff.mp hv).1,h.2.symm⟩
  · rintro ⟨hu,hv,e⟩
    by_cases ul : u ∈ L
    · by_cases vl : v ∈ L
      · exact .inl ⟨ul,vl,e⟩
      · have h := mem_sdiff.mpr ⟨hv,vl⟩
        exact .inr (.inr (.inr ⟨h,by rw [p v h]; exact ⟨ul,e.symm⟩⟩))
    · have h := mem_sdiff.mpr ⟨hu,ul⟩
      by_cases vl : v ∈ L
      · exact .inr (.inr (.inl ⟨h,by rw [p u h]; exact ⟨vl,e⟩⟩))
      · exact .inr (.inl ⟨h,mem_sdiff.mpr ⟨hv,vl⟩,e⟩)

theorem reduce_aux (solver : BoundarySolver V D m C ε) (E : 0 ≤ ε)
    (pos : 0 < D) (geo : Geodetic G) (bd : Bound G D)
    (S : Star G r X) (size : X.card ≤ m)
    (k : ℕ) (fuel : rank (3*D) X.card ≤ k) :
    Solves (fun H => Same G H r X ∧ Bound H D ∧ Geodetic H) (fun H f => f = induced X H)
      (X.card*C*k) (X.card*ε*k) := by
  induction k generalizing X r with
  | zero =>
    have y := card_pos.mpr (show X.Nonempty from ⟨_,S.root⟩)
    have l : 3*D ≤ 3*D * X.card / 2 ^ Nat.log 2 X.card :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ y.ne'))
    unfold rank at fuel
    omega
  | succ k ih =>
    by_cases sm : X.card ≤ 1
    · refine ⟨.ret (fun _ _ => False), fun H _ => ?_⟩
      have a : (fun _ _ => False) = induced X H := funext fun _ => funext fun _ =>
        propext ⟨False.elim,fun h => h.2.2.ne (card_le_one_iff.mp sm h.1 h.2.1)⟩
      rw [Program.E,bit,ite_eq_right (not_not.mpr a)]
      positivity
    obtain ⟨s,hs,lo,hi⟩ := lemma13 S bd pos
    let L := desc G r X s
    let R := X \ L
    have sub : L ⊆ X := filter_subset _ _
    have le := card_le_card sub
    have lp := card_pos.mpr (show L.Nonempty from ⟨_,(claim17 S hs).root⟩)
    change X.card ≤ 3*D*L.card at lo
    change 3*L.card ≤ X.card+2 at hi
    have ne : s ≠ r := by
      intro eq
      have h : X ⊆ L := fun z hz => mem_desc.mpr ⟨hz,eq.symm ▸ endpoint.mpr (S.reach hz)⟩
      have := card_le_card h
      omega
    have add : R.card + L.card = X.card := by
      have : R.card = X.card - L.card := card_sdiff_of_subset sub
      omega
    have dec (n : ℕ) (hn : n < X.card) (cut : 3*D*n + X.card ≤ 3*D*X.card) :
        rank (3*D) n ≤ k := by
      have := dropRank (by omega : 0 < 3*D) (by omega) hn cut
      omega
    have l := ih (claim17 S hs) (le.trans size) (dec L.card (by omega)
      (by nlinarith [Nat.mul_le_mul_left (3*D) (show 2*L.card ≤ X.card by omega)]))
    have b := ih (claim18 S ne) (show R.card ≤ m by omega) (dec R.card (by omega) (by
      have : 3*D*(R.card + L.card) = 3*D*X.card := by rw [add]
      rw [Nat.mul_add] at this
      omega))
    let P := fun H => Same G H r X ∧ Bound H D ∧ Geodetic H
    have inside := l.restrict (Q := P) (fun _ h => ⟨h.1.down hs,h.2⟩)
    have outside := b.restrict (Q := P) (fun _ h => ⟨h.1.upstream hs ne,h.2⟩)
    have both := inside.combine (U := fun H p => p = (induced L H,induced R H))
      outside (by positivity) Prod.mk (by rintro _ _ _ _ rfl rfl; rfl)
    have cross := Solves.batch R (P := P) (k := C) (fun H v f => f = boundary L v H) E (by
      intro v hv
      obtain ⟨hx,out⟩ := mem_sdiff.mp hv
      have miss : ¬Bet G r s v := fun h => out (mem_desc.mpr ⟨hx,h⟩)
      exact (solver G r s v X size S bd geo hs hx miss).restrict
        (fun _ p => ⟨p, fun e => miss ((p.1.anc _ hs _ hx).mpr e)⟩))
    apply Solves.weaken (k := R.card*C*k + L.card*C*k + R.card*C)
      (e := R.card*ε*k + L.card*ε*k + R.card*ε)
    · apply cross.combine both (by positivity) (glue R)
      rintro H _ f _ p rfl
      exact glue_correct sub rfl p
    · rw [← add]; nlinarith
    · rw [← add]; push_cast
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) L.card) E]

/-- Lemma 29 with an explicit work and error composition. The input to
the reduction is a boundary algorithm, not the unknown tree. -/
theorem lemma29 (pos : 0 < D) (i : ℕ) (r : V) (X : Finset V)
    (solver : BoundarySolver V D X.card C ε) (E : 0 ≤ ε) :
    let k := 3*D*(Nat.log 2 X.card + 2)
    Solves (fun G => (Star G r X ∧ Bound G D) ∧ Geodetic G) (fun G f => f = induced X G)
      (X.card*C*k + work i D (depth D X.card) (mass X))
      (X.card*ε*k + risk i (depth D X.card) (mass X)) := by
  intro k
  apply ((lemma16 pos i r X).restrict (fun _ h => h.1)).next (by positivity)
  rintro T ⟨G,⟨⟨S,bd⟩,geo⟩,t⟩
  apply (reduce_aux solver E pos geo bd S le_rfl k
    (rank_upper (n := X.card) (by omega : 0 < 3*D)).le).restrict
  rintro H ⟨⟨⟨R,b⟩,gh⟩,u⟩
  exact ⟨⟨S,R,fun _ _ _ hv => ⟨t.transfer u S R geo hv,u.transfer t R S gh hv⟩⟩,b,gh⟩

/-- No solver assumption remains when the concrete search is plugged in. -/
theorem via_reduction (pos : 0 < D) (i : ℕ) (r : V) (X : Finset V) :
    Solves (fun G => (Star G r X ∧ Bound G D) ∧ Geodetic G) (fun G f => f = induced X G)
      (completion D X.card + work i D (depth D X.card) (mass X))
      (risk i (depth D X.card) (mass X)) := by
  simpa only [mul_zero,zero_mul,zero_add,completion] using
    lemma29 pos i r X (search_solver V pos X.card) le_rfl

end
end Oracle

import Oracle.Probes

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} [Fintype V] {D s l : ℕ} {A B : Finset V} {G : SimpleGraph V}

omit [Fintype V] in
theorem mix_probes {Z : Type} [Nonempty Z] {P : SimpleGraph V → Prop}
    {R : SimpleGraph V → Z → Prop} {k : ℕ} (h : A.Nonempty) (n : ℕ)
    (f : SimpleGraph V → List V → ℚ)
    (q : ∀ Y : List V, Y.length = n → Flex P R k (fun G => f G Y)) :
    Flex P R k (fun G => (probes h n).E G (f G)) := by
  have each (Y : List V) : ∃ t : Program V Z k, ∀ G, P G → Y.length = n →
      t.E G (fun a => bit (¬R G a)) ≤ f G Y := by
    by_cases c : Y.length = n
    · obtain ⟨t,ht⟩ := q Y c
      exact ⟨t,fun G p _ => ht G p⟩
    · exact ⟨.ret (Classical.arbitrary Z),fun _ _ z => (c z).elim⟩
  choose t ht using each
  refine ⟨(probes h n).bind t,fun G p => ?_⟩
  rw [Program.E_bind]
  exact probes_mono h n fun Y c => ht Y G p c

def penalty (G : SimpleGraph V) (s k l : ℕ) (A B : Finset V) (W : List V) :=
  bit (¬Safe G s A (live G A B W l)) + δ k * (live G A B W l).card

theorem penalty_mean (ok : Safe G s A B) (h : (univ : Finset V).Nonempty) (b : B.Nonempty)
    (pl : 0 < l) (k : ℕ) :
    (probes h (4*s*l)).E G (fun W => (draws b (8*s)).E G
      (fun Y => penalty G s k l (A ∪ Y) B W)) ≤
      (Fintype.card V:ℚ)*δ l + δ (k+1)*B.card := by
  unfold penalty
  simp_rw [Program.addE]
  apply add_le_add
  · rw [Program.swap _ _ (fun W Y => bit (¬Safe G s (A ∪ Y) (live G (A ∪ Y) B W l)))]
    exact (Program.mono _ (g := fun _ => (Fintype.card V:ℚ)*δ l)
      (fun Y => safe_many h ok Y l)).trans (Program.const _ _).le
  · simp_rw [Program.scale]
    apply le_trans (b := δ k * (B.card / 2 : ℚ))
    · apply mul_le_mul_of_nonneg_left _ (δpos k).le
      apply le_trans _ (Program.const (probes h (4*s*l)) (G := G) (B.card/2:ℚ)).le
      exact probes_mono h _ fun W c => live_small b G A W pl c
    · unfold δ
      rw [pow_succ]
      exact le_of_eq (by ring)

theorem sharp_aux (hd : 0 < D) (s i l L k : ℕ) (pl : 0 < l) (A B : Finset V)
    (ha : A.Nonempty) (room : A.card + k*(8*s) ≤ L) :
    Solves (fun G => Model D G ∧ Safe G s A B) (target s L)
      (overhead i D (Fintype.card V) (L+4*s*l) k)
      (k * toll i D (Fintype.card V) l (L+4*s*l) + δ k * B.card) := by
  let n := Fintype.card V
  let p := 4*s*l
  let t := toll i D n l (L+4*s*l)
  have tp : 0 ≤ t := by
    have := failure_pos i D n
    have := δpos l
    unfold t toll; positivity
  have all : (univ : Finset V).Nonempty := ⟨ha.choose,mem_univ _⟩
  induction k generalizing A B with
  | zero =>
    by_cases b : B.Nonempty
    · refine ⟨.ret A,fun _ _ => (bit₁ _).trans ?_⟩
      have pos : (1:ℚ) ≤ B.card := by exact_mod_cast card_pos.mpr b
      simpa [δ] using pos
    · rw [not_nonempty_iff_eq_empty.mp b] at *
      refine ⟨.ret A,fun G h => ?_⟩
      have e : target s L G A := ⟨ha,by omega,h.2⟩
      simp [Program.E,bit,e]
  | succ k ih =>
    by_cases b : B.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp b] at *
      refine ⟨.ret A,fun G h => ?_⟩
      have e : target s L G A := ⟨ha,by omega,h.2⟩
      rw [Program.E,bit,ite_eq_right (not_not.mpr e)]
      simp only [card_empty,Nat.cast_zero,mul_zero,add_zero]
      exact mul_nonneg (by positivity) tp
    let r := ((L+4*s*l:ℕ):ℚ) * failure i D n
    let cost := overhead i D n (L+4*s*l) k
    let payoff (G : SimpleGraph V) (W : List V) (Y : Finset V) :=
      k*t + penalty G s k l (A ∪ Y) B W + r
    have next (W : List V) (Y : Finset V) (w : W.length = p) (y : Y.card ≤ 8*s) :
        Flex (fun G => Model D G ∧ Safe G s A B) (target s L)
          (cost + (L+4*s*l)*cost16 i D n) (fun G => payoff G W Y) := by
      have sz := card_union_le A Y
      have sz' := card_union_le (A ∪ Y) W.toFinset
      have wc := List.toFinset_card_le W
      rw [Nat.succ_mul] at room
      have q := rows hd i ((A ∪ Y) ∪ W.toFinset) (show ((A ∪ Y) ∪ W.toFinset).card ≤ L+4*s*l by unfold p at w; omega)
      apply adaptive (e := fun G => k*t + penalty G s k l (A ∪ Y) B W)
        (q.restrict (fun _ h => h.1))
      · intro G _
        simp only [penalty]
        exact add_nonneg (by positivity) (add_nonneg (bit₀ _) (mul_nonneg (δpos k).le (by positivity)))
      rintro f ⟨J,_,fj⟩
      let Z := live J (A ∪ Y) B W l
      obtain ⟨u,hu⟩ := ih (A ∪ Y) Z (ha.mono subset_union_left) (by omega)
      refine ⟨u,fun G h => ?_⟩
      have e : live G (A ∪ Y) B W l = Z :=
        live_eq fun a m => (h.2 a m).symm.trans (fj a m)
      simp only [penalty]
      rw [e]
      by_cases safe : Safe G s (A ∪ Y) Z
      · rw [bit,ite_eq_right (not_not.mpr safe),zero_add]
        exact hu G ⟨h.1.1,safe⟩
      · rw [bit,ite_eq_left safe]
        apply le_trans (b := u.E G (fun _ => 1)) (u.mono fun _ => bit₁ _)
        rw [Program.const]
        have := δpos k
        exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_right (by positivity))
    have mixture := mix_probes all p (fun G W => (draws b (8*s)).E G (payoff G W))
      (fun W w => mix b (8*s) (fun G Y => payoff G W Y) (fun Y y => next W Y w y))
    obtain ⟨u,hu⟩ := mixture
    rw [overhead,Nat.succ_mul]
    refine ⟨u,fun G h => (hu G h).trans ?_⟩
    simp only [payoff,Program.addE,Program.const]
    have risk := penalty_mean h.2 all b pl k
    unfold p t r toll n
    push_cast
    linarith


/-- The s log n size target of Lemma 23, using a threshold on repeated probes. -/
theorem lemma23 (hd : 0 < D) (r : V) (s i j : ℕ) (pj : 0 < j) :
    let L := 1+j*(8*s)
    let Q := L+4*s*j
    Solves (Model D : SimpleGraph V → Prop) (target s L)
      (overhead i D (Fintype.card V) Q j)
      (j*toll i D (Fintype.card V) j Q + δ j * Fintype.card V) := by
  have q := sharp_aux hd s i j (1+j*(8*s)) j pj {r} univ (singleton_nonempty r)
    (by simp)
  rw [card_univ] at q
  exact q.restrict fun _ h => ⟨h,fun w n => (n (mem_univ w)).elim⟩

end
end Oracle

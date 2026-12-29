import VeryFaulty.Round
namespace VeryFaulty.Source
open Finset

theorem next_size (n s k x u : ℕ) (hx : 2 ≤ x) (hs : s*(x*x) ≤ 8*n*k)
    (hu : u ≤ s*(x/2)+(n/(x/2)+1)*k) (hn : x ≤ n) :
    u*x ≤ 8*n*k := by
  have h₁ : 2*(s*(x/2)*x) ≤ 8*n*k := by
    calc
      _ = s*(2*(x/2))*x := by ring
      _ ≤ s*x*x := Nat.mul_le_mul_right x (Nat.mul_le_mul_left s (by omega))
      _ ≤ _ := by rw [Nat.mul_assoc]; exact hs
  have h₂ : (n/(x/2)+1)*k*x ≤ 4*n*k := by
    have h : n/(x/2)*x ≤ 3*n := by
      calc
        _ ≤ n/(x/2)*(3*(x/2)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3*(n/(x/2)*(x/2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    calc
      _ = (n/(x/2)*x+x)*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have h₃ := Nat.mul_le_mul_right x hu
  rw [Nat.add_mul] at h₃
  rw [Nat.mul_assoc 4] at h₂
  rw [Nat.mul_assoc 8] at h₁ ⊢
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {k L : ℕ}

/-- Target construction. L is an integer approximation to (n/|S|)^(1/2^f).
A factor of two in the next threshold absorbs the geometric sum over rounds. -/
theorem target (R : Rel V) (sym : Bool) (S : Finset V) (t : V) (f : ℕ)
    (hk : logBudget (Fintype.card V) f ≤ k) (hl : 2 ≤ L)
    (hn : L^(2^f) ≤ Fintype.card V)
    (hs : S.card * L^(2^f) ≤ 8*Fintype.card V*k) :
    ∃ E : Finset V, E.card*L*L^(2^f) + 8*Fintype.card V*k*L ≤ 16*Fintype.card V*k*L^(2^f) ∧ Covers R sym S t E f := by
  let n := Fintype.card V
  induction f generalizing R S with
  | zero =>
    obtain ⟨T,pl⟩ := plan R S t
    refine ⟨Near R t 1 T,?_,?_⟩
    · have := pl.2.1 1
      simp only [Nat.pow_zero,pow_one] at hs
      have he := (Nat.mul_le_mul_right L (show (Near R t 1 T).card ≤ S.card by omega)).trans hs
      simp only [Nat.pow_zero,pow_one]
      exact (Nat.add_le_add_right (Nat.mul_le_mul_right L he) _).trans (by apply le_of_eq; ring)
    intro s hm F hc a p
    apply unaffected pl hm p
    have he : F = ∅ := card_eq_zero.mp (by omega)
    simp [he]
  | succ f ih =>
    obtain ⟨T,pl⟩ := plan R S t
    let x := L^(2^f)
    have hx : L ≤ x := Nat.le_self_pow (by positivity) L
    have hn' : x ≤ n := le_trans (Nat.pow_le_pow_right (by omega : 0 < L)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _))) hn
    have hs' : S.card*(x*x) ≤ 8*n*k := by
      unfold x n; rwa [pow_succ, pow_mul,pow_two] at hs
    obtain ⟨U,hu,run⟩ := round pl sym (by omega : 0 < x/2)
      ((scenarios V (f+1)).trans_le (Nat.pow_le_pow_right (by decide) hk))
    have hk' : logBudget n f ≤ k := (Nat.mul_le_mul_left _ (by omega :
      2*f+1 ≤ 2*(f+1)+1)).trans hk
    obtain ⟨J,hj,hj'⟩ := ih (prune R t T (Near R t 1 T)) U hk' hn'
      (next_size n S.card k x U.card (by omega) hs' hu hn')
    refine ⟨_,?_,run J hj'⟩
    let B := 8*n*k
    have h₁ : (Near R t 1 T).card * (x*x) ≤ B := by
      have he : (Near R t 1 T).card ≤ S.card := by simpa using pl.2.1 1
      exact (Nat.mul_le_mul_right _ he).trans hs'
    rw [pow_succ,pow_mul,pow_two]
    change J.card*L*x + B*L ≤ 16*n*k*x at hj
    change _ + B*L ≤ 16*n*k*(x*x)
    let E := Near R t 1 T
    calc
      _ ≤ (E.card+J.card)*L*(x*x) + B*L :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_union_le _ _))) _
      _ = J.card*L*x*x + (E.card*(x*x)*L+B*L) := by ring
      _ ≤ J.card*L*x*x + (B*L+B*L) :=
        Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ h₁) _) _
      _ = J.card*L*x*x + B*L*2 := by ring
      _ ≤ J.card*L*x*x + B*L*x := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = (J.card*L*x+B*L)*x := by ring
      _ ≤ _ := (Nat.mul_le_mul_right x hj).trans (by apply le_of_eq; ring)

def arcs (sym : Bool) (H : Edges V) : Rel V :=
  fun x y => (x,y) ∈ H ∨ (sym = true ∧ (y,x) ∈ H)

def Valid (sym : Bool) (R : Rel V) := sym = true → ∀ ⦃x y⦄, R x y → R y x

def Sourcewise (R : Rel V) (sym : Bool) (S : Finset V) (f : ℕ) (H : Edges V) : Prop :=
  (∀ ⦃x y⦄, arcs sym H x y → R x y) ∧
  ∀ ⦃s⦄, s ∈ S → ∀ F : Edges V, F.card ≤ f → ∀ ⦃t d⦄, Best (alive R sym F) s t d →
    Path (alive (arcs sym H) sym F) s t d

theorem last_edges {R : Rel V} {sym : Bool} {S : Finset V} {f : ℕ} {H : Edges V}
    (sub : ∀ ⦃x y⦄, arcs sym H x y → R x y)
    (endings : ∀ t, Covers R sym S t (univ.filter (fun x => (x,t) ∈ H)) f) :
    Sourcewise R sym S f H := by
  refine ⟨sub,?_⟩
  intro s hs F hf t d p
  induction d generalizing t with
  | zero => cases p.1; exact .nil _
  | succ d ih =>
    obtain ⟨z,hz,q,e⟩ := endings t hs F hf p
    exact (ih ⟨q,fun _ r => Nat.le_of_succ_le_succ (p.2 (r.append e))⟩).append
      ⟨.inl (mem_filter.mp hz).2,e.2⟩

theorem assemble (R : Rel V) (sym : Bool) (S : Finset V) (f : ℕ) (valid : Valid sym R)
    (E : V → Finset V) (cov : ∀ t, Covers R sym S t (E t) f) (b : ℕ)
    (hc : ∀ t, (E t).card ≤ b) :
    ∃ H, Sourcewise R sym S f H ∧ H.card ≤ Fintype.card V * b := by
  classical
  let columns := fun t => (E t).image fun x => (x,t)
  let H := (univ.biUnion columns).filter fun z => R z.1 z.2
  refine ⟨H,last_edges ?_ ?_,?_⟩
  · rintro x y (he|⟨h,he⟩)
    · exact (mem_filter.mp he).2
    · exact valid h (mem_filter.mp he).2
  · intro t s hs F hf a p
    obtain ⟨x,hx,r,e⟩ := cov t hs F hf p
    have hh : (x,t) ∈ H := mem_filter.mpr ⟨mem_biUnion.mpr ⟨t,mem_univ _,
      mem_image.mpr ⟨x,hx,rfl⟩⟩,e.1⟩
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hh⟩,r,e⟩
  · have h := card_biUnion_le_card_mul univ columns b (fun t _ => card_image_le.trans (hc t))
    exact (card_filter_le _ _).trans (by simpa using h)

theorem scaled (R : Rel V) (sym : Bool) (S : Finset V) (f : ℕ) (valid : Valid sym R)
    (hl : 0 < L) (hn : L^(2^f) ≤ Fintype.card V)
    (hs : S.card*L^(2^f) ≤ 8*Fintype.card V*k) (hk : logBudget (Fintype.card V) f ≤ k) :
    ∃ H, Sourcewise R sym S f H ∧ H.card*L ≤ 16*Fintype.card V^2*k := by
  let n := Fintype.card V
  let b := 16*n*k/L
  have aux (t : V) : ∃ E, Covers R sym S t E f ∧ E.card ≤ b := by
    by_cases h : 2 ≤ L
    · obtain ⟨E,he,hc⟩ := target R sym S t f hk h hn hs
      exact ⟨E,hc,(Nat.le_div_iff_mul_le hl).mpr
        ((Nat.mul_le_mul_right_iff (Nat.pow_pos hl : 0 < L^(2^f))).mp
          ((Nat.le_add_right _ _).trans he))⟩
    have hk' : 0 < k := lt_of_lt_of_le (by unfold logBudget; positivity) hk
    refine ⟨univ,?_,?_⟩
    · intro s _ F _ a p
      have last {x d} (q : Path (alive R sym F) x t (d+1)) :
          Last (alive R sym F) x t univ d := by
        induction d generalizing x with
        | zero => cases q with
          | step e r => cases r; exact ⟨_,mem_univ _,.nil _,e⟩
        | succ d ih =>
          cases q with
          | step e r =>
            obtain ⟨z,hz,l,he⟩ := ih r
            exact ⟨z,hz,.step e l,he⟩
      exact last p.1
    rw [card_univ]
    exact (Nat.le_div_iff_mul_le hl).mpr ((Nat.mul_le_mul (Nat.le_mul_of_pos_left n
      (by decide : 0 < 16)) (by omega : L ≤ k)))
  choose E he hc using aux
  obtain ⟨H,hH,hh⟩ := assemble R sym S f valid E he b hc
  refine ⟨H,hH,?_⟩
  calc
    _ ≤ n*b*L := Nat.mul_le_mul_right _ hh
    _ ≤ n*(16*n*k) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := by unfold n; ring

theorem scale_parameter {s n q : ℕ} (hs : 0 < s) (hn : s ≤ n) (hq : 0 < q) :
    ∃ L : ℕ, 0 < L ∧ s*L^q ≤ n ∧ n ≤ s*(2*L)^q := by
  let P := fun l : ℕ => s*l^q ≤ n
  have hp : P 1 := by simpa [P]
  let L := Nat.findGreatest P n
  have hl : 1 ≤ L := Nat.le_findGreatest (P := P) (by omega) hp
  have hcap : s*L^q ≤ n := Nat.findGreatest_spec (P := P) (by omega) hp
  refine ⟨L,hl,hcap,?_⟩
  by_cases h : L+1 ≤ n
  · have hu : ¬P (L+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self L) h
    exact (Nat.le_of_not_ge hu).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  exact (show n ≤ 2*L by omega).trans
    ((Nat.le_pow hq).trans (Nat.le_mul_of_pos_left _ hs))

/-- Theorem 2.1, size and correctness. The integer power q is 2^f.
The bound is 32 k n^(2-1/q) |S|^(1/q), k=(floor(log₂ n)+1)(2f+1).
The selectors are noncomputable. No time bound is asserted. -/
theorem theorem21 (R : Rel V) (sym : Bool) (S : Finset V) (f : ℕ) (valid : Valid sym R) :
    ∃ H, Sourcewise R sym S f H ∧ H.card^(2^f) ≤
      S.card * (32*Fintype.card V*logBudget (Fintype.card V) f)^(2^f) *
      Fintype.card V^(2^f-1) := by
  by_cases hem : S = ∅
  · subst S
    refine ⟨∅,⟨?_,?_⟩,?_⟩
    · simp [arcs]
    · simp
    · simp [zero_pow (by positivity : 2^f ≠ 0)]
  have hS := card_pos.mpr (nonempty_iff_ne_empty.mpr hem)
  let n := Fintype.card V
  let k := logBudget n f
  let q := 2^f
  have hn : 0 < n := hS.trans_le (card_le_univ _)
  have hq : 0 < q := by unfold q; positivity
  have hk : 0 < k := by unfold k logBudget; positivity
  obtain ⟨L,hl,hs,hu⟩ := scale_parameter hS (card_le_univ _) hq
  have hlq : L^q ≤ n := (Nat.le_mul_of_pos_left _ hS).trans hs
  have hs' : S.card*L^q ≤ 8*n*k := hs.trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans (Nat.le_mul_of_pos_right _ hk))
  obtain ⟨H,hH,hc⟩ := scaled R sym S f valid hl hlq hs' le_rfl
  refine ⟨H,hH,(Nat.mul_le_mul_right_iff hn).mp ?_⟩
  change H.card^q*n ≤ S.card*(32*n*k)^q*n^(q-1)*n
  calc
    _ ≤ H.card^q*(S.card*(2*L)^q) := Nat.mul_le_mul_left _ hu
    _ = S.card*(2*(H.card*L))^q := by rw [show 2*(H.card*L)=H.card*(2*L) by ring,mul_pow]; ring
    _ ≤ S.card*((32*n*k)*n)^q := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      exact (Nat.mul_le_mul_left 2 hc).trans (by apply le_of_eq; unfold k n; ring)
    _ = _ := by rw [mul_pow,Nat.mul_assoc _ (n^(q-1)),← pow_succ,Nat.sub_add_cancel hq,Nat.mul_assoc]; ring
end VeryFaulty.Source

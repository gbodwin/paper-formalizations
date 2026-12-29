import Oracle.Mixture

namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V : Type} [Fintype V] {D s i l k L : ℕ} {A B : Finset V} {G H : SimpleGraph V}

def Model (D : ℕ) (G : SimpleGraph V) := G.Connected ∧ Bound G D
def Rows (A : Finset V) (G : SimpleGraph V) (f : V → V → ℕ) := ∀ a ∈ A, f a = G.dist a

theorem failure_pos (i D n) : 0 ≤ failure i D n := by
  have := err_pos i
  unfold failure risk; positivity

theorem rows (hd : 0 < D) (i : ℕ) (A : Finset V) (cap : A.card ≤ L) :
    Solves (Model D) (Rows A) (L*cost16 i D (Fintype.card V)) (L*failure i D (Fintype.card V)) := by
  have f := failure_pos i D (Fintype.card V)
  exact (Solves.batch A (fun G a w => w = G.dist a) f
    (fun a _ => distances hd i a)).weaken (Nat.mul_le_mul_right _ cap)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) f)

def target (s L : ℕ) (G : SimpleGraph V) (A : Finset V) :=
  A.Nonempty ∧ A.card ≤ L ∧ Safe G s A ∅

def toll (i D n l L : ℕ) : ℚ := n * δ l + L * failure i D n

def loss (G : SimpleGraph V) (s k : ℕ) (A B W : Finset V) :=
  bit (¬Safe G s A (active G A B W)) + δ k * (active G A B W).card

theorem loss_mean (ok : Safe G s A B) (h : (univ : Finset V).Nonempty) (b : B.Nonempty)
    (l k : ℕ) :
    (draws h (s*l)).E G (fun W => (draws b (2*(s*l))).E G
      (fun Y => loss G s k (A ∪ Y) B W)) ≤
      (Fintype.card V:ℚ)*δ l + δ (k+1)*B.card := by
  unfold loss
  simp_rw [Program.addE]
  apply add_le_add
  · rw [Program.swap _ _ (fun W Y => bit (¬Safe G s (A ∪ Y) (active G (A ∪ Y) B W)))]
    exact (Program.mono _ (g := fun _ => (Fintype.card V:ℚ)*δ l)
      (fun Y => safe_risk h ok Y l)).trans (Program.const _ _).le
  · simp_rw [Program.scale]
    apply le_trans (b := δ k * (B.card / 2 : ℚ))
    · apply mul_le_mul_of_nonneg_left _ (δpos k).le
      apply le_trans _ (Program.const (draws h (s*l)) (G := G) (B.card/2:ℚ)).le
      exact draws_mono h _ fun W c => shrink b G A W c
    · unfold δ
      rw [pow_succ]
      exact le_of_eq (by ring)

omit [Fintype V] in
theorem active_eq {W : Finset V} (h : ∀ a ∈ A ∪ W, G.dist a = H.dist a) :
    active G A B W = active H A B W := by
  apply biUnion_congr rfl
  intro z hz
  apply filter_congr
  intro w _
  have e (x : V) : G.dist x z = H.dist x z := by
    rw [dist_comm,h z (mem_union_right _ hz),dist_comm]
  exact forall_congr' fun a => forall_congr' fun _ => by rw [e w,e a]

def overhead (i D n L k : ℕ) := k * (L * cost16 i D n)

theorem center_aux (hd : 0 < D) (s i l L k : ℕ) (A B : Finset V)
    (ha : A.Nonempty) (room : A.card + k*(3*(s*l)) ≤ L) :
    Solves (fun G => Model D G ∧ Safe G s A B) (target s L)
      (overhead i D (Fintype.card V) L k)
      (k * toll i D (Fintype.card V) l L + δ k * B.card) := by
  let n := Fintype.card V
  let p := s*l
  let t := toll i D n l L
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
    let r := (L:ℚ) * failure i D n
    let cost := overhead i D n L k
    let payoff (G : SimpleGraph V) (W Y : Finset V) :=
      k*t + loss G s k (A ∪ Y) B W + r
    have next (W Y : Finset V) (w : W.card ≤ p) (y : Y.card ≤ 2*p) :
        Flex (fun G => Model D G ∧ Safe G s A B) (target s L)
          (cost + L*cost16 i D n) (fun G => payoff G W Y) := by
      have sz := card_union_le A Y
      have sz' := card_union_le (A ∪ Y) W
      rw [Nat.succ_mul] at room
      change A.card + (k*(3*p) + 3*p) ≤ L at room
      have q := rows hd i ((A ∪ Y) ∪ W) (show ((A ∪ Y) ∪ W).card ≤ L by omega)
      apply adaptive (e := fun G => k*t + loss G s k (A ∪ Y) B W)
        (q.restrict (fun _ h => h.1))
      · intro G _
        simp only [loss]
        exact add_nonneg (by positivity) (add_nonneg (bit₀ _) (mul_nonneg (δpos k).le (by positivity)))
      rintro f ⟨J,_,fj⟩
      let Z := active J (A ∪ Y) B W
      obtain ⟨u,hu⟩ := ih (A ∪ Y) Z (ha.mono subset_union_left) (by change (A ∪ Y).card + k*(3*p) ≤ L; omega)
      refine ⟨u,fun G h => ?_⟩
      have e : active G (A ∪ Y) B W = Z :=
        active_eq fun a m => (h.2 a m).symm.trans (fj a m)
      simp only [loss]
      rw [e]
      by_cases safe : Safe G s (A ∪ Y) Z
      · rw [bit,ite_eq_right (not_not.mpr safe),zero_add]
        exact hu G ⟨h.1.1,safe⟩
      · rw [bit,ite_eq_left safe]
        apply le_trans (b := u.E G (fun _ => 1)) (u.mono fun _ => bit₁ _)
        rw [Program.const]
        have := δpos k
        exact le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_right (by positivity))
    have mixture := mix all p (fun G W => (draws b (2*p)).E G (payoff G W))
      (fun W w => mix b (2*p) (fun G Y => payoff G W Y) (fun Y y => next W Y w y))
    obtain ⟨u,hu⟩ := mixture
    rw [overhead,Nat.succ_mul]
    refine ⟨u,fun G h => (hu G h).trans ?_⟩
    simp only [payoff,Program.addE,Program.const]
    have risk := loss_mean h.2 all b l k
    unfold p t r toll n
    push_cast
    linarith


def limit (s j : ℕ) := 1 + j * (3 * (s*j))
def loss23 (i D n s j : ℕ) := j * toll i D n j (limit s j) + δ j * n

/-- Betweenness instance of the center reduction with an extra logarithm in the
size bound. We use j probes per unit of s, in each of j phases. -/
theorem centers (hd : 0 < D) (r : V) (s i j : ℕ) :
    Solves (Model D : SimpleGraph V → Prop) (target s (limit s j))
      (overhead i D (Fintype.card V) (limit s j) j)
      (loss23 i D (Fintype.card V) s j) := by
  have q := center_aux hd s i j (limit s j) j {r} univ (singleton_nonempty r)
    (by simp [limit])
  rw [card_univ] at q
  exact q.restrict fun _ h => ⟨h,fun w n => (n (mem_univ w)).elim⟩

def cellBound (n D s : ℕ) := 1 + D + D*(D*(n/s))
def cost21 (i D n s j : ℕ) :=
  let L := limit s j
  L * (3*cellBound n D s ^ 2) + L*cost16 i D n + overhead i D n L j
def loss21 (i D n s j : ℕ) := (limit s j:ℚ)*failure i D n + loss23 i D n s j

theorem via_centers (V : Type) [Fintype V] (hd : 0 < D) (hs : 0 < s) (i j : ℕ) :
    Solves (Model D : SimpleGraph V → Prop) (fun G H => H = G)
      (cost21 i D (Fintype.card V) s j) (loss21 i D (Fintype.card V) s j) := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    exact ⟨.ret ⊥,fun _ p => (h.false (Classical.choice p.1.nonempty)).elim⟩
  | inr h =>
    have := failure_pos i D (Fintype.card V)
    unfold cost21 loss21
    apply (centers hd (Classical.choice h) s i j).next (by positivity)
    rintro A ⟨G,_,c⟩
    rw [← zero_add ((limit s j : ℚ)*_)]
    apply ((rows hd i A c.2.1).restrict (fun _ p => p.1)).next le_rfl
    rintro f ⟨H,⟨p,t⟩,hf⟩
    have small (w) : (cluster H A w).card ≤ Fintype.card V / s :=
      (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; exact t.2.2 w (notMem_empty _))
    have cap (a) (_ : a ∈ A) : (cell H A a).card ≤ cellBound (Fintype.card V) D s :=
      claim26 p.1 p.2 small a
    have q := (local_reconstruction H A t.1 cap).weaken (Nat.mul_le_mul_right _ t.2.1)
    exact (q.restrict fun K k => ⟨k.1.1.1,fun a ha => (k.2 a ha).symm.trans (hf a ha)⟩).solve
      (fun _ _ => rfl)

/-- Theorem 21, using s = floor(sqrt n)+1. -/
theorem theorem21 (V : Type) [Fintype V] (hd : 0 < D) (i j : ℕ) :
    let n := Fintype.card V
    let s := Nat.sqrt n + 1
    Solves (Model D : SimpleGraph V → Prop) (fun G H => H = G)
      (cost21 i D n s j) (loss21 i D n s j) :=
  via_centers V hd (Nat.succ_pos _) i j

end
end Oracle

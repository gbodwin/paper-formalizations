import Oracle.Sharp

namespace Oracle.Generic
open SimpleGraph Finset Classical
noncomputable section
variable {V Q R : Type} {k f L : ℕ}

/-- A deterministic row procedure with arbitrary query and answer types. -/
inductive Read (V Q R : Type) : ℕ → Type
  | stop {k : ℕ} (a : V → ℕ) : Read V Q R k
  | ask {k : ℕ} (q : Q) (next : R → Read V Q R k) : Read V Q R (k+1)

def Read.run (o : Q → R) : {k : ℕ} → Read V Q R k → V → ℕ
  | _, .stop x => x
  | _, .ask q t => (t (o q)).run o

/-- The cost index counts individual calls to the underlying oracle.
A batch issues the given adaptive row routines on exactly Y and returns
zeros elsewhere. Free random draws use only known finite label sets. -/
inductive Plan (V Q R : Type) : ℕ → Type
  | ret {k : ℕ} (A : Finset V) : Plan V Q R k
  | batch {k f L : ℕ} (read : V → Read V Q R f) (Y : Finset V) (sz : Y.card ≤ L)
      (next : (V → V → ℕ) → Plan V Q R k) : Plan V Q R (k+L*f)
  | many {k : ℕ} {B : Finset V} (h : B.Nonempty) (n : ℕ)
      (next : List V → Plan V Q R k) : Plan V Q R k
  | few {k : ℕ} {B : Finset V} (h : B.Nonempty) (n : ℕ)
      (next : Finset V → Plan V Q R k) : Plan V Q R k

def readRows (read : V → Read V Q R f) (o : Q → R) (Y : Finset V) (v : V) :=
  if v ∈ Y then (read v).run o else fun _ => 0

def Plan.pay (o : Q → R) (g : Finset V → ℚ) : {k : ℕ} → Plan V Q R k → ℚ
  | _, .ret a => g a
  | _, .batch read Y _ t => (t (readRows read o Y)).pay o g
  | _, .many h n t => (probes h n).E ⊥ (fun w => (t w).pay o g)
  | _, .few h n t => (draws h n).E ⊥ (fun y => (t y).pay o g)

variable {o : Q → R} {g : Finset V → ℚ}

theorem pay_le (t : Plan V Q R k) (p : ∀ a, g a ≤ 1) : t.pay o g ≤ 1 := by
  induction t with
  | ret a => exact p a
  | batch read Y _ _ ih => exact ih (readRows read o Y)
  | many h n _ ih =>
    exact ((probes h n).mono (G := ⊥) (g := fun _ => 1) ih).trans (Program.const _ _).le
  | few h n _ ih =>
    exact ((draws h n).mono (G := ⊥) (g := fun _ => 1) ih).trans (Program.const _ _).le

theorem freeE {Z : Type} (p : Program V Z 0) (G : SimpleGraph V) (g : Z → ℚ) :
    p.E ⊥ g = p.E G g := by
  generalize hz : 0 = n at p
  induction p with
  | ret => rfl
  | ask => omega
  | draw s _ _ ih => simp only [Program.E,fun a => ih a hz]

variable [Fintype V] {D : ℕ}

/-- Uniform exact row implementations for any fixed query and answer interface. -/
def ExactRows (oracle : SimpleGraph V → Q → R) (D : ℕ) (read : V → Read V Q R f) :=
  ∀ G, Model D G → ∀ v, (read v).run (oracle G) = G.dist v

def test (G : SimpleGraph V) (s L : ℕ) (A : Finset V) := bit (¬target s L G A)

theorem select_aux {oracle : SimpleGraph V → Q → R} {read : V → Read V Q R f}
    (exactRows : ExactRows oracle D read)
    (s l L k : ℕ) (pl : 0 < l) (A B : Finset V)
    (ha : A.Nonempty) (room : A.card + k*(8*s) ≤ L) :
    ∃ u : Plan V Q R (k*((L+4*s*l)*f)), ∀ G, Model D G → Safe G s A B →
      u.pay (oracle G) (test G s L) ≤ k*((Fintype.card V:ℚ)*δ l)+δ k*B.card := by
  let n := Fintype.card V
  let p := 4*s*l
  let t := (n:ℚ)*δ l
  have tp : 0 ≤ t := mul_nonneg (by positivity) (δpos _).le
  have all : (univ : Finset V).Nonempty := ⟨ha.choose,mem_univ _⟩
  induction k generalizing A B with
  | zero =>
    refine ⟨.ret A,fun G _ ok => ?_⟩
    by_cases b : B.Nonempty
    · have pos : (1:ℚ) ≤ B.card := by exact_mod_cast card_pos.mpr b
      exact (bit₁ _).trans (by simpa [δ] using pos)
    · rw [not_nonempty_iff_eq_empty.mp b] at ok ⊢
      have e : target s L G A := ⟨ha,by omega,ok⟩
      simp [Plan.pay,test,bit,e]
  | succ k ih =>
    by_cases b : B.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp b] at *
      refine ⟨.ret A,fun G _ ok => ?_⟩
      have e : target s L G A := ⟨ha,by omega,ok⟩
      rw [Plan.pay,test,bit,ite_eq_right (not_not.mpr e)]
      simp only [card_empty,Nat.cast_zero,mul_zero,add_zero]
      exact mul_nonneg (by positivity) tp
    let cost := k*((L+4*s*l)*f)
    have phase (W : List V) (Y : Finset V) :
        ∃ u : Plan V Q R (cost+(L+4*s*l)*f),
          ∀ G, Model D G → W.length = p → Y.card ≤ 8*s →
            u.pay (oracle G) (test G s L) ≤ k*t+penalty G s k l (A ∪ Y) B W := by
      by_cases fits : W.length = p ∧ Y.card ≤ 8*s
      case neg => exact ⟨.ret A,fun _ _ x y => (fits ⟨x,y⟩).elim⟩
      obtain ⟨w,y⟩ := fits
      have sz := card_union_le A Y
      have sz' := card_union_le (A ∪ Y) W.toFinset
      have wc := List.toFinset_card_le W
      rw [Nat.succ_mul] at room
      let Z := (A ∪ Y) ∪ W.toFinset
      have cap : Z.card ≤ L+4*s*l := by unfold p at w; unfold Z; omega
      choose u hu using fun T => ih (A ∪ Y) T (ha.mono subset_union_left) (by omega)
      let rep (a : V → V → ℕ) := if h : ∃ J, Rows Z J a then h.choose else ⊥
      let step (a : V → V → ℕ) := live (rep a) (A ∪ Y) B W l
      refine ⟨.batch read Z cap (fun a => u (step a)),fun G mg _ _ => ?_⟩
      let a := readRows read (oracle G) Z
      have known : Rows Z G a := fun v hv => by
        simp only [a,readRows,ite_eq_left hv,exactRows G mg v]
      have existsJ : ∃ J, Rows Z J a := ⟨G,known⟩
      have equal : Rows Z (rep a) a := by
        simp only [rep,dite_eq_left existsJ]; exact existsJ.choose_spec
      have e : live G (A ∪ Y) B W l = step a :=
        live_eq fun v hv => (known v hv).symm.trans (equal v hv)
      change (u (step a)).pay (oracle G) _ ≤ _
      unfold penalty
      rw [e]
      by_cases safe : Safe G s (A ∪ Y) (step a)
      · rw [bit,ite_eq_right (not_not.mpr safe),zero_add]
        exact hu (step a) G mg safe
      · rw [bit,ite_eq_left safe]
        apply (pay_le _ (fun _ => bit₁ _)).trans
        exact le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) tp) (le_add_of_nonneg_right (mul_nonneg (δpos k).le (Nat.cast_nonneg _)))
    choose u hu using phase
    rw [Nat.succ_mul]
    refine ⟨.many all p (fun W => .few b (8*s) (u W)),fun G mg ok => ?_⟩
    simp only [Plan.pay]
    rw [freeE _ G]
    simp_rw [freeE (draws b (8*s)) G]
    apply le_trans (b := (probes all p).E G (fun W => (draws b (8*s)).E G
      (fun Y => k*t+penalty G s k l (A ∪ Y) B W)))
    · exact probes_mono all p fun W w => draws_mono b (8*s) fun Y y => hu W Y G mg w y
    simp only [Program.addE,Program.const]
    have risk := penalty_mean ok all b pl k
    unfold p t n
    push_cast
    linarith

/-- Lemma 23. A row oracle implemented in f arbitrary queries yields a center
selection strategy with no knowledge of the hidden graph beyond the replies. -/
theorem lemma23_generic {oracle : SimpleGraph V → Q → R} {read : V → Read V Q R f}
    (exactRows : ExactRows oracle D read) (r : V) (s j : ℕ) (pj : 0 < j) :
    ∃ u : Plan V Q R (j*((1+j*(8*s)+4*s*j)*f)),
      ∀ G, Model D G → u.pay (oracle G) (test G s (1+j*(8*s))) ≤
        ((j:ℚ)+1)*Fintype.card V*δ j := by
  obtain ⟨u,hu⟩ := select_aux exactRows s j (1+j*(8*s)) j pj {r} univ (singleton_nonempty r)
    (by simp)
  refine ⟨u,fun G mg => ?_⟩
  have h := hu G mg (fun w n => (n (mem_univ w)).elim)
  rw [card_univ] at h
  exact h.trans (le_of_eq (by ring))

end
end Oracle.Generic

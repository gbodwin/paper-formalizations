import ReachabilityPreservers.ShortRoot

namespace ReachabilityPreservers.Short
variable {I J : Type} [Fintype I] [Fintype J]

/-- Request an exact solution to homogeneous integer equations with nonnegative
coordinates and a prescribed pivot coordinate equal to one. -/
abbrev Oracle := ∀ (I J : Type) [Fintype I] [Fintype J], (J → I → ℤ) → I → (I → ℚ)

def Correct (f : Oracle) :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (A : J → I → ℤ) (d : I),
    (∃ x, Norm A d x) → Norm A d (f I J A d)

def test (A : J → I → ℤ) (d : I) (x : I → ℚ) : Bool :=
  decide (x d = 1 ∧ (∀ i, 0 ≤ x i) ∧ ∀ j, val (A j) x = 0)

namespace LP
variable [DecidableEq J] {L : LP I J}

def ask (L : LP I J) (f : Oracle) := f (Col I J) (Eqn I J) L.system none

theorem valid {y : Col I J → ℚ} (h : test L.system none y = true) :
    L.verify (primal y) (dual y) (y (some none)) = true := by
  obtain ⟨e,n,w⟩ := of_decide_eq_true h
  obtain ⟨a,b,c,d⟩ := (identities y e).mp w
  exact check.mpr ⟨fun j => (c j).symm ▸ (show 0 ≤ extra y j from n _),
    fun _ => n _,d,a,b⟩

theorem good {f : Oracle} (g : Correct f) (yes : ∃ x, L.feasible x)
    (nn : ∀ x, L.feasible x → 0 ≤ val L.c x) :
    test L.system none (ask L f) = true :=
  decide_eq_true (g _ _ _ _ (exists_norm yes nn))

end LP
end ReachabilityPreservers.Short

namespace ReachabilityPreservers.MDGC.Sparse
open ReachabilityPreservers.Short
variable {V : Type} [LinearOrder V] [Fintype V]
variable {T : Tree V} {Q : Graph V} {f : Oracle}

def candidate (f : Oracle) (T : Tree V) (Q : Graph V) :=
  fill (unpack (LP.primal ((matrix T Q).ask f))).gate [] T

def passes (f : Oracle) (T : Tree V) (Q : Graph V) :=
  test (matrix T Q).system none ((matrix T Q).ask f)

theorem correct (fixed : shape T = T) (a : passes f T Q = true) :
    Optimal T (candidate f T Q) Q := by
  obtain ⟨h,e,w⟩ := LP.sound (LP.valid (L := matrix T Q) a)
  have b := unpacked (LP.primal ((matrix T Q).ask f))
  refine ⟨⟨(fill_shape _ _ _).trans fixed,project ((equivalence b).mp h)⟩,?_⟩
  rintro y ⟨u,v,m⟩
  obtain ⟨g,rfl⟩ := realized u
  have d := packed (actual T g) (supportSet T Q)
  have r := w _ ((equivalence d).mpr ((lift_iff _ _ _).mpr ⟨v,m⟩))
  exact (amount_eq b).symm.le.trans (e.le.trans (r.trans (amount_eq d).le))

def optimize (f : Oracle) (T : Tree V) (Q : Graph V) :=
  if funds T Q < 1 then T else
    let y := (matrix T Q).ask f
    if test (matrix T Q).system none y then fill (unpack (LP.primal y)).gate [] T
    else (Sep.produce T Q).1

theorem direct (fixed : shape T = T) (g : Correct f) (u : 1 ≤ funds T Q) :
    passes f T Q = true ∧ optimize f T Q = candidate f T Q := by
  have e := LP.good g ((feasible_iff T Q fixed).mpr u) nonnegative
  exact ⟨e,by simp only [optimize,ite_eq_right (not_lt.mpr u),e,↓reduceIte];rfl⟩

def service (f : Oracle) (G : Graph V) (h : ℕ) : Solutions V :=
  fun Q r => optimize f (pattern G r h) Q

theorem solves (f : Oracle) (G P : Graph V) (h : ℕ) : Solver G P h (service f G h) := by
  intro Q _ _ r
  let T := pattern G r h
  have eq : shape T = T := by unfold T;rw [pattern,shape,fixed,fixed]
  change shape (optimize f T Q) = T ∧ nested 1 (optimize f T Q) ∧
    ((∃ y, Feasible T y Q) → Optimal T (optimize f T Q) Q)
  unfold optimize
  split
  next e =>
    exact ⟨eq,by simpa only [eq] using (full T).2,fun y => (e.not_ge ((can_tree eq).mp y)).elim⟩
  dsimp only
  split
  next a =>
    have k := correct (f := f) (Q := Q) eq a
    exact ⟨k.1.1,k.1.2.1,fun _ => k⟩
  exact tree_sound (Sep.passes T Q eq)

end ReachabilityPreservers.MDGC.Sparse

namespace ReachabilityPreservers.MDGC.Sparse
open ReachabilityPreservers.Short

theorem ratio {V : Type} [LinearOrder V] [Fintype V] [Nonempty V]
    (f : Oracle) {G P H : Graph V} {b : ℕ}
    (hn : 2 ≤ Fintype.card V) (hb : 0 < b) (c : ℕ) (opt : SteinerOptimal G P H) :
    let n := Fintype.card V
    let X := service f G (3*b)
    let Y := (Cert.build G (3*b)).flows
    let Z := Joint.law G P c (Rounding.smallLaw G P Y (family X (3*b)) c)
    0 < Z.card ∧ (∀ A ∈ Z, Preserves G A P) ∧
    n^c * (Z.filter fun A =>
      coefficient b (Joint.excess (MDGC.constant (3*b) c b (overhead (3*b))) b c) *
        n^(4*b+7) * H.card^(7*b) < A.card^(7*b)).card ≤ Z.card :=
  MDGC.approximation hn hb c (solves f G P _) (Cert.services (Cert.audit_iff.mp
    (Cert.built G P _))).1 opt
end ReachabilityPreservers.MDGC.Sparse

import Mathlib.Tactic.Linarith
import Spanning.Lower
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A finite weighted model for the aside on PDF p. 25. Values are
positive natural weights in the applications. Edge keys are canonical.
The stretch test compares with every walk, thus also shortest paths. -/
namespace Spanning.Review89.Weighted
open Finset
abbrev Pair (n : ℕ) := Vertex n × Vertex n
abbrev Net (n : ℕ) := Graph (Vertex n)
abbrev Cost (n : ℕ) := Pair n → ℕ
variable {n : ℕ} {u v w : Vertex n} {H G : Net n} {c : Cost n} {k i j : ℕ}

def full (n : ℕ) : Net n := univ.filter fun e => e.1 < e.2

theorem simple (n : ℕ) : Simple (full n) := fun _ h => (mem_filter.mp h).2

theorem link (x y : Vertex n) : key x y ∈ full n ↔ x ≠ y := by
  rcases lt_trichotomy x y with h|h|h
  · simp [full,key,min_eq_left h.le,max_eq_right h.le,h,h.ne]
  · subst y; simp [full,key]
  · simp [full,key,min_eq_right h.le,max_eq_left h.le,h,h.ne.symm]

inductive Route (H : Net n) (c : Cost n) : Vertex n → Vertex n → ℕ → Prop
| nil (x : Vertex n) : Route H c x x 0
| edge {x y : Vertex n} (e : key x y ∈ H) : Route H c x y (c (key x y))
| join {x y z : Vertex n} {a b : ℕ} :
    Route H c x y a → Route H c y z b → Route H c x z (a+b)

theorem Route.rev (h : Route H c u v i) : Route H c v u i := by
  induction h with
  | nil x => exact .nil x
  | @edge x y e => rw [key_swap]; exact .edge (by rwa [key_swap])
  | join _ _ a b => rw [add_comm]; exact .join b a

def Within (H : Net n) (c : Cost n) (u v : Vertex n) (b : ℕ) :=
  ∃ i ≤ b, Route H c u v i

def Stretches (G H : Net n) (c : Cost n) (k : ℕ) :=
  H ⊆ G ∧ ∀ x y d, Route G c x y d → Within H c x y (k*d)

theorem extend (sub : H ⊆ G)
    (localBound : ∀ x y, key x y ∈ G → Within H c x y (k*c (key x y))) :
    Stretches G H c k := by
  refine ⟨sub,?_⟩
  intro x y d a
  induction a with
  | nil x => exact ⟨0,Nat.zero_le _,.nil x⟩
  | edge e => exact localBound _ _ e
  | join _ _ a b =>
    obtain ⟨d,g,h⟩ := a
    obtain ⟨e,r,s⟩ := b
    exact ⟨d+e,by rw [mul_add]; exact Nat.add_le_add g r,.join h s⟩

theorem floor_cost (h : ∀ e ∈ H, k < c e) (a : Route H c u v i) : u = v ∨ k < i := by
  induction a with
  | nil _ => exact .inl rfl
  | edge m => exact .inr (h _ m)
  | join _ _ a b =>
    rcases a with e|t
    · rcases b with f|l
      · exact .inl (e.trans f)
      · exact .inr (by omega)
    · exact .inr (by omega)

/-- Hvy is the set of designated heavy edges. In the lower bound it
will be a perfect matching. -/
def baseline (Hvy : Net n) (M : ℕ) : Cost n := fun e => if e ∈ Hvy then M*M else M

def rare (Hvy : Net n) (M : ℕ) (e : Pair n) : Cost n :=
  fun f => if f = e then 1 else baseline Hvy M f

theorem necessary {Hvy : Net n} {M : ℕ} {e : Pair n}
    (gap : k < M) (he : e ∈ full n) (ok : Stretches (full n) H (rare Hvy M e) k) :
    e ∈ H := by
  have eq := canonical (simple n) he
  have edge : Route (full n) (rare Hvy M e) e.1 e.2 1 := by
    have a := Route.edge (c:=rare Hvy M e) (show key e.1 e.2 ∈ full n by rwa [eq])
    simpa [eq,rare] using a
  obtain ⟨j,b,r⟩ := ok.2 _ _ _ edge
  by_contra bad
  have lb (f) (m : f ∈ H) : k < rare Hvy M e f := by
    have ne : f ≠ e := fun a => bad (a ▸ m)
    simp only [rare,ite_eq_right ne,baseline]
    split
    · exact gap.trans_le (Nat.le_mul_of_pos_right _ (by omega))
    · exact gap
  exact (floor_cost lb r).elim (simple n e he).ne (by omega)

def Matching (Hvy : Net n) :=
  Hvy ⊆ full n ∧ ∀ x : Vertex n, ∃! y, key x y ∈ Hvy

def OneHeavy (c : Cost n) (M : ℕ) :=
  (∀ e ∈ full n, 0 < c e) ∧ ∀ x : Vertex n,
    ∃! y, key x y ∈ full n ∧ M < c (key x y)

theorem promise {Hvy : Net n} (matchH : Matching Hvy) {M : ℕ} (big : 2 ≤ M)
    {e : Pair n} (outside : e ∉ Hvy) :
    OneHeavy (rare Hvy M e) M ∧ OneHeavy (baseline Hvy M) M := by
  have sq : M < M*M := by nlinarith
  have b (f) : M < baseline Hvy M f ↔ f ∈ Hvy := by
    unfold baseline
    split
    · exact iff_of_true sq (by assumption)
    · exact iff_of_false (lt_irrefl _) (by assumption)
  have a (f) : M < rare Hvy M e f ↔ f ∈ Hvy := by
    by_cases q : f = e
    · subst f; simp [rare,outside,show ¬M < 1 by omega]
    · simpa [rare,q] using b f
  have u (d : Cost n) (h : ∀ f, M < d f ↔ f ∈ Hvy) (pos : ∀ f, 0 < d f) :
      OneHeavy d M := by
    refine ⟨fun f _ => pos f,?_⟩
    intro x
    obtain ⟨y,w,yu⟩ := matchH.2 x
    exact ⟨y,⟨matchH.1 w,(h _).mpr w⟩,fun z hz => yu z ((h _).mp hz.2)⟩
  have positive (f) : 0 < baseline Hvy M f := by unfold baseline; split <;> omega
  exact ⟨u _ a (by intro f;unfold rare;split;exact Nat.one_pos;exact positive f),u _ b positive⟩

end Spanning.Review89.Weighted

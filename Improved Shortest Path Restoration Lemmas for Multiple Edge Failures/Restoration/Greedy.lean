import Restoration.Witness

/-! Greedy interval generation in §§4.1 and 5. Skip = 0 retains the next
edge for the following piece, skip = 1 consumes it as an exception. -/

namespace Restoration

open Finset

/-- m is the number of *nonfinal* accepted pieces. Each nonfinal piece
is the longest accepted prefix. No condition is imposed beyond n. -/
structure Greedy (accept : ℕ → ℕ → Prop) (n skip start : ℕ) where
  m : ℕ
  cut : ℕ → ℕ
  first : cut 0 = start
  mono : Monotone cut
  finish : cut (m+1) = n
  strict : ∀ i < m, cut i < cut (i+1)
  before : ∀ i < m, cut i ≤ cut (i+1) - skip
  room : ∀ i < m, cut (i+1) - skip < n
  pass : ∀ i < m, accept (cut i) (cut (i+1) - skip)
  maximal : ∀ i < m, ∀ z, cut (i+1) - skip < z → z ≤ n → ¬ accept (cut i) z
  final : accept (cut m) n

namespace Greedy

variable {accept : ℕ → ℕ → Prop} {n skip x : ℕ}

def last (h : x ≤ n) (ok : accept x n) : Greedy accept n skip x where
  m := 0
  cut i := if i = 0 then x else n
  first := rfl
  mono := by
    intro i j le
    dsimp only
    split <;> split <;> omega
  finish := rfl
  strict := by simp
  before := by simp
  room := by simp
  pass := by simp
  maximal := by simp
  final := ok

def prepend {y : ℕ} (g : Greedy accept n skip (y + skip)) (le : x ≤ y)
    (advance : x < y + skip) (lt : y < n) (ok : accept x y)
    (maximal : ∀ z, y < z → z ≤ n → ¬ accept x z) : Greedy accept n skip x where
  m := g.m + 1
  cut i := Nat.casesOn i x g.cut
  first := rfl
  mono := by
    intro i j h
    cases i with
    | zero =>
      cases j with
      | zero => exact le_rfl
      | succ j =>
        have lo := g.mono (Nat.zero_le j)
        rw [g.first] at lo
        exact advance.le.trans lo
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact g.mono (Nat.le_of_succ_le_succ h)
  finish := g.finish
  strict := by
    rintro (_ | i) hi
    · simpa [g.first] using advance
    · exact g.strict i (Nat.lt_of_succ_lt_succ hi)
  before := by
    rintro (_ | i) hi
    · simpa [g.first] using le
    · exact g.before i (Nat.lt_of_succ_lt_succ hi)
  room := by
    rintro (_ | i) hi
    · simpa [g.first] using lt
    · exact g.room i (Nat.lt_of_succ_lt_succ hi)
  pass := by
    rintro (_ | i) hi
    · simpa [g.first] using ok
    · exact g.pass i (Nat.lt_of_succ_lt_succ hi)
  maximal := by
    rintro (_ | i) hi
    · simpa [g.first] using maximal
    · exact g.maximal i (Nat.lt_of_succ_lt_succ hi)
  final := g.final

/-- Existence by the actual finite furthest-endpoint rule. -/
theorem exists_of (hs : skip ≤ 1)
    (empty : ∀ a ≤ n, accept a a)
    (single : skip = 0 → ∀ a < n, accept a (a+1))
    (hx : x ≤ n) : Nonempty (Greedy accept n skip x) := by
  classical
  suffices ∀ fuel : ℕ, ∀ a ≤ n, n-a ≤ fuel → Nonempty (Greedy accept n skip a) from
    this (n-x) x hx le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro a ha l
    have eq : a = n := by omega
    subst a
    exact ⟨last le_rfl (empty _ le_rfl)⟩
  | succ fuel ih =>
    intro a ha l
    let S := (range (n+1)).filter (fun y => a ≤ y ∧ accept a y)
    have mem : ∀ z, z ∈ S ↔ z ≤ n ∧ a ≤ z ∧ accept a z := by
      intro z
      simp only [S, mem_filter, mem_range, Nat.lt_succ_iff]
    have hn : S.Nonempty := ⟨a, (mem a).mpr ⟨ha, le_rfl, empty a ha⟩⟩
    let y := S.max' hn
    obtain ⟨yn, ay, ok⟩ := (mem y).mp (max'_mem _ hn)
    by_cases h : y = n
    · exact ⟨last ha (h ▸ ok)⟩
    have mx : ∀ z, y < z → z ≤ n → ¬ accept a z := by
      intro z yz zn az
      exact yz.not_ge (le_max' _ z ((mem z).mpr ⟨zn, ay.trans yz.le, az⟩))
    have adv : a < y + skip := by
      by_cases hz : skip = 0
      · have ne : a ≠ y := fun eq =>
          mx (a+1) (by omega) (by omega) (single hz a (by omega))
        omega
      · omega
    obtain ⟨g⟩ := ih (y + skip) (by omega) (by omega)
    exact ⟨prepend g ay adv (by omega) ok mx⟩

variable {V E : Type} [DecidableEq E] {G : Graph V E}
variable {p : Path G} {F : Finset E} {r : ℕ}

theorem exact_exists (v : p.Valid F 0 p.n) (r : ℕ) (hs : skip ≤ 1)
    (unit : skip = 0 → UnitWeights G) :
    Nonempty (Greedy (p.Replacement r) p.n skip 0) := by
  apply exists_of hs _ _ (Nat.zero_le _)
  · exact fun i _ => ⟨∅, by simp, p.empty_valid i _⟩
  · exact fun hz i hi => ⟨∅, by simp, p.unit_valid (unit hz) v hi⟩

def overlap (skip : ℕ) : ℝ := if skip = 0 then 1 else 0

def intervals (p : Path G) (g : Greedy accept p.n skip x) (hs : skip ≤ 1)
    (unit : skip = 0 → UnitWeights G) : Rows p (overlap skip) where
  m := g.m
  l := g.cut
  r i := g.cut (i+1) - skip + 1
  ord i hi := (g.before i hi).trans (Nat.le_succ _)
  top i hi := g.room i hi
  ml _ _ h _ := g.mono h
  mr _ _ h _ := Nat.succ_le_succ (Nat.sub_le_sub_right (g.mono (Nat.succ_le_succ h)) _)
  join i hi := by
    have lt : i < g.m := by omega
    by_cases hz : skip = 0
    · subst skip
      simpa [overlap] using p.unit_step (unit rfl) (g.room i lt)
    · have a := g.strict i lt
      have eq : g.cut (i+1) - skip + 1 = g.cut (i+1) := by omega
      rw [eq]
      simp [overlap, hz]

theorem rejected (g : Greedy accept n skip x) {i : ℕ} (hi : i < g.m) :
    ¬ accept (g.cut i) (g.cut (i+1) - skip + 1) :=
  g.maximal i hi _ (Nat.lt_succ_self _) (g.room i hi)

theorem exact_charge (g : Greedy (p.Replacement r) p.n skip 0)
    (v : p.Valid F 0 p.n) (hs : skip ≤ 1) (unit : skip = 0 → UnitWeights G)
    (s : Side) {i : ℕ} (hi : i < g.m)
    (light : (intervals p g hs unit).Light s i) :
    r < ((intervals p g hs unit).charges s F i).card :=
  (intervals p g hs unit).rejected_count s v hi light (g.rejected hi)

theorem partition (g : Greedy (p.Replacement r) p.n 0 0) :
    p.Partition (g.m+1) r 0 p.n := by
  refine ⟨g.cut, g.first, g.finish, fun i hi => ⟨g.mono (Nat.le_succ _), ?_⟩⟩
  by_cases lt : i < g.m
  · simpa using g.pass i lt
  · have eq : i = g.m := by omega
    rw [eq, g.finish]
    exact g.final

omit [DecidableEq E] in
theorem skip_lb (unit : skip = 0 → UnitWeights G) (e : E) : overlap skip ≤ G.w e := by
  unfold overlap
  split
  · next hz => exact (unit hz e).ge
  · exact G.nn e

theorem charge_cap (g : Greedy accept p.n skip x)
    (v : p.Valid F 0 p.n) (hs : skip ≤ 1) (unit : skip = 0 → UnitWeights G) (s : Side) :
    (∑ i ∈ range g.m, ((intervals p g hs unit).charges s F i).card) ≤ 4 * F.card :=
  (intervals p g hs unit).corollary22 s v (skip_lb unit)

end Greedy
end Restoration

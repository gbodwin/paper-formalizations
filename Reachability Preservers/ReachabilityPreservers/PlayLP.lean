import ReachabilityPreservers.CombinedLP
namespace ReachabilityPreservers.Rounding
open Finset Density
variable {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V]

structure Tape (V : Type*) where
  tickets : ℕ → Graph V → ℕ → Thin.Ticket V
  roots : ℕ → Graph V → V → Graph V

structure Report (V : Type*) where
  graph : Graph V
  calls : ℕ
  samples : ℕ
  proposed : ℕ

def line (G : Graph V) (X : Tables V) (c : ℕ) (t : Tape V) (f : ℕ) (Q : Graph V) :
    Fin (draws G (X Q) (Search.tuning (Fintype.card V)) (c+3)) → Thin.Ticket V :=
  fun i => t.tickets f Q i.val

def menu (G : Graph V) (X : Tables V) (c : ℕ) (t : Tape V) (f : ℕ) (Q : Graph V) :=
  let n := Fintype.card V
  options (execute G Q (X Q) (depth n) (Search.tuning n) (c+3) (line G X c t f Q)) (t.roots f Q)

def play (G : Graph V) (X : Tables V) (c : ℕ) (t : Tape V) : ℕ → Graph V → Report V
  | 0, _ => ⟨∅,0,0,0⟩
  | f+1, Q =>
    if Q = ∅ then ⟨∅,0,0,0⟩ else
    let L := menu G X c t f Q
    let B := best G Q L
    let w := play G X c t f (Q \ served Q B)
    ⟨B ∪ w.graph, w.calls+1, w.samples + draws G (X Q) (Search.tuning (Fintype.card V)) (c+3),
      w.proposed + L.length⟩

def legal (G : Graph V) (X : Tables V) (T : Trees V) (c : ℕ) (t : Tape V) :=
  ∀ f Q, line G X c t f Q ∈ space G (X Q) (Search.tuning (Fintype.card V)) (c+3) ∧
    t.roots f Q ∈ T Q

theorem enters {G : Graph V} {X : Tables V} {T : Trees V} {c : ℕ} {t : Tape V}
    (h : legal G X T c t) (f : ℕ) (Q : Graph V) :
    best G Q (menu G X c t f Q) ∈ offers G X T c Q := by
  let n := Fintype.card V
  have row : execute G Q (X Q) (depth n) (Search.tuning n) (c+3) (line G X c t f Q) ∈
      law G Q (X Q) (depth n) (Search.tuning n) (c+3) :=
    Multiset.mem_map.mpr ⟨_,(h f Q).1,rfl⟩
  exact Multiset.mem_bind.mpr ⟨_,row,Multiset.mem_map.mpr ⟨_,(h f Q).2,rfl⟩⟩

theorem realized {G : Graph V} {X : Tables V} {T : Trees V} {c : ℕ} {t : Tape V}
    (h : legal G X T c t) (f : ℕ) (Q : Graph V) :
    (play G X c t f Q).graph ∈ run (offers G X T c) f Q := by
  let L := offers G X T c
  have n (Q) : 0 < (L Q).card := by
    apply Multiset.card_pos.mpr
    intro e
    have z : best G Q (menu G X c t 0 Q) ∈ L Q := enters h 0 Q
    simp [e] at z
  induction f generalizing Q with
  | zero => exact Multiset.mem_singleton_self _
  | succ f ih =>
    rw [play,run]
    split
    · exact Multiset.mem_replicate.mpr ⟨(pow_pos (common_pos n) _).ne',rfl⟩
    let B := best G Q (menu G X c t f Q)
    have b : B ∈ flat L Q := by
      have pos : 0 < other L Q := prod_pos fun R _ => n R
      exact Multiset.mem_bind.mpr ⟨B,enters h f Q,Multiset.mem_replicate.mpr ⟨pos.ne',rfl⟩⟩
    exact Multiset.mem_bind.mpr ⟨B,b,Multiset.mem_map.mpr ⟨_,ih _,rfl⟩⟩

def ceiling (n c : ℕ) := (4*n^2+2)*(n+(c+5)*n)

omit [LinearOrder V] in
theorem per_round (G : Graph V) (x : LP V) (c : ℕ) :
    let n := Fintype.card V
    draws G x (Search.tuning n) (c+3) ≤ ceiling n c := by
  let n := Fintype.card V
  have p : 0 < n := Fintype.card_pos
  have a : Search.tuning n ∈ (range (n+1)).filter (fun i => n^4 ≤ i^7) := min'_mem _ _
  have u := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp a).1)
  have l : bits n ≤ n := (show bits n ≤ 2^Nat.log 2 n from Nat.lt_two_pow_self).trans
    (Nat.pow_log_le_self 2 p.ne')
  exact (resources G x (Search.tuning n) (c+3)).2.2.2.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add u (Nat.mul_le_mul_left _ l)))

theorem counted (G : Graph V) (X : Tables V) (c : ℕ) (t : Tape V) (f : ℕ) (Q : Graph V) :
    let n := Fintype.card V
    let w := play G X c t f Q
    w.calls ≤ f ∧ w.samples ≤ w.calls*ceiling n c ∧ w.proposed = w.calls*(n+1) := by
  induction f generalizing Q with
  | zero => simp [play]
  | succ f ih =>
    by_cases e : Q = ∅
    · simp [play,e]
    let B := best G Q (menu G X c t f Q)
    obtain ⟨m,l,b⟩ := ih (Q \ served Q B)
    simp only [play,e,↓reduceIte,Nat.succ_mul]
    refine ⟨Nat.succ_le_succ m,Nat.add_le_add l (per_round G (X Q) c),?_⟩
    exact congrArg₂ Nat.add b (option_count _ _)

theorem costs (G P : Graph V) (X : Tables V) (c : ℕ) (t : Tape V) :
    let n := Fintype.card V
    let w := play G X c t P.card (Density.active G P)
    w.calls ≤ n^2 ∧ w.samples ≤ n^2*ceiling n c ∧ w.proposed ≤ n^2*(n+1) := by
  obtain ⟨m,l,b⟩ := counted G X c t P.card (Density.active G P)
  have u := m.trans (Thin.cap P)
  exact ⟨u,l.trans (Nat.mul_le_mul_right _ u),b.le.trans (Nat.mul_le_mul_right _ u)⟩
end ReachabilityPreservers.Rounding

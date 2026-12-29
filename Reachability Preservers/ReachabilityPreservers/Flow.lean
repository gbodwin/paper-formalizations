import ReachabilityPreservers.Junction

namespace ReachabilityPreservers.Density
open Finset
variable {V : Type*} [LinearOrder V] {G H Q : Graph V} {d k F : ℕ}

/-- Edge sets of walks padded with waits. Each non-wait step spends a fresh edge. -/
inductive Route (s : V) : V → ℕ → Graph V → Prop where
  | start : Route s s 0 ∅
  | wait {t i A} : Route s t i A → Route s t (i+1) A
  | hop {u v i A} : Route s u i A → (u,v) ∉ A → Route s v (i+1) (insert (u,v) A)

theorem witness {s t : V} (r : t ∈ layer H s d) :
    ∃ A ⊆ H, Route s t d A ∧ ∀ e ∈ A, e.2 ∈ layer H s d := by
  induction d generalizing t with
  | zero =>
    rw [layer] at r
    rw [mem_singleton.mp r]
    exact ⟨∅,empty_subset _,.start,by simp⟩
  | succ i ih =>
    by_cases h : t ∈ layer H s i
    · obtain ⟨A,a,p,u⟩ := ih h
      exact ⟨A,a,.wait p,fun e he => layer_mono _ _ _ (u e he)⟩
    obtain ⟨⟨u,v⟩,m,rfl⟩ := mem_image.mp ((mem_union.mp r).resolve_left h)
    obtain ⟨A,a,p,b⟩ := ih (mem_filter.mp m).2
    refine ⟨insert (u,v) A,insert_subset (mem_filter.mp m).1 a,
      .hop p (fun z => h (b _ z)),?_⟩
    intro e he
    rcases mem_insert.mp he with rfl|l
    · exact r
    exact layer_mono _ _ _ (b e l)

/-- Path-flow form with a common denominator. Multiplicity records the numerator. -/
structure Pack (V : Type*) where
  scale : ℕ
  capacity : V × V → ℕ
  routes : V × V → Multiset (Graph V)

def Pack.cost (x : Pack V) (G : Graph V) := ∑ e ∈ G, x.capacity e

def Pack.feasible (x : Pack V) (G Q : Graph V) (d : ℕ) :=
  0 < x.scale ∧
  Q.card*x.scale ≤ 2*(∑ p ∈ Q, (x.routes p).card) ∧
  ∀ p ∈ Q, (x.routes p).card ≤ x.scale ∧
    (∀ A ∈ x.routes p, A ⊆ G ∧ Route p.1 p.2 d A) ∧
    ∀ e ∈ G, ((x.routes p).filter (fun A => e ∈ A)).card ≤ x.capacity e

def Pack.optimal (x : Pack V) (G Q : Graph V) (d : ℕ) :=
  x.feasible G Q d ∧ ∀ y : Pack V, y.feasible G Q d →
    x.cost G*y.scale ≤ y.cost G*x.scale

def Pack.heavy (x : Pack V) (Q : Graph V) :=
  Q.filter fun p => x.scale ≤ 4*(x.routes p).card

theorem integral (sub : H ⊆ G) (h : Q.card ≤ 2*(closePairs H Q d).card) :
    ∃ y : Pack V, y.feasible G Q d ∧ y.scale = 1 ∧ y.cost G = H.card := by
  classical
  let hit := fun p : V × V => p.2 ∈ layer H p.1 d
  let routes := fun p : V × V => if z : hit p then
    ({(witness z).choose} : Multiset (Graph V)) else 0
  let y : Pack V := ⟨1,fun e => if e ∈ H then 1 else 0,routes⟩
  have used : (∑ p ∈ Q, (routes p).card) = (closePairs H Q d).card := by
    rw [closePairs,card_filter]
    apply sum_congr rfl
    intro p _
    by_cases z : hit p <;> simp [routes,z,← show hit p ↔ p.2 ∈ layer H p.1 d from Iff.rfl]
  refine ⟨y,⟨by exact Nat.one_pos,?_,?_⟩,rfl,?_⟩
  · change Q.card*1 ≤ 2*(∑ p ∈ Q, (routes p).card)
    rwa [used,mul_one]
  · intro p _
    by_cases z : hit p
    · obtain ⟨a,b,_⟩ := (witness z).choose_spec
      have e : y.routes p = {(witness z).choose} := by simp [y,routes,z]
      rw [e]
      refine ⟨le_rfl,by simpa using And.intro (a.trans sub) b,?_⟩
      intro f _
      by_cases j : f ∈ (witness z).choose
      · rw [Multiset.filter_eq_self.mpr (by simpa using j)]
        simp [y,a j]
      rw [Multiset.filter_eq_nil.mpr (by simpa using j)]
      simp
    · have e : y.routes p = 0 := by simp [y,routes,z]
      simp [e]
  · change (∑ e ∈ G, if e ∈ H then 1 else 0) = H.card
    rw [← card_filter,show G.filter (fun e => e ∈ H) = H from by ext e; simp; exact fun t => sub t]

theorem quarter {x : Pack V} (ok : x.feasible G Q d) :
    Q.card ≤ 4*(x.heavy Q).card := by
  have b : 4*(∑ p ∈ Q, (x.routes p).card) ≤
      Q.card*x.scale + 3*(x.heavy Q).card*x.scale := by
    rw [Pack.heavy,card_filter,mul_sum,mul_sum,sum_mul]
    rw [show Q.card*x.scale = ∑ _p ∈ Q, x.scale by simp]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have u := (ok.2.2 p hp).1
    split <;> omega
  have u := ok.2.1
  apply Nat.le_of_mul_le_mul_right _ ok.1
  rw [mul_assoc 4]
  rw [mul_assoc 3] at b
  omega

variable [Fintype V] {P B : Graph V}

/-- Separate obligations of a compact LP solver and its rounding service.
The cost allows a contribution proportional to the number of terminals. -/
def rounded (G Q : Graph V) (d k F : ℕ) (B : Graph V) :=
  (∃ y : Pack V, y.feasible G Q d) →
    ∃ x : Pack V, x.optimal G Q d ∧ B ⊆ G ∧ x.heavy Q ⊆ served Q B ∧
      B.card*x.scale ≤ F*k*max (x.cost G)
        (max (Q.image Prod.fst).card (Q.image Prod.snd).card*x.scale)

theorem flow_case (sub : Q ⊆ active G P) (ok : Preserves G H P)
    (lp : rounded G Q d k F B) : cheap G H Q d k F B := by
  intro h
  obtain ⟨y,hy,s,u⟩ := integral ok.1 h
  obtain ⟨x,⟨hx,c⟩,a,b,l⟩ := lp ⟨y,hy⟩
  have le := c y hy
  rw [s,mul_one,u] at le
  have t := terminals ok Q (sub.trans ((filter_subset _ _).trans (filter_subset _ _))) (by
    intro p hp
    obtain ⟨m,z⟩ := mem_filter.mp (sub hp)
    exact ⟨z,(Search.from_spec _ _ _).mp (mem_filter.mp m).2⟩)
  refine ⟨a,(quarter hx).trans (Nat.mul_le_mul_left _ (card_le_card b)),
    Nat.le_of_mul_le_mul_right (l.trans ?_) hx.1⟩
  rw [mul_assoc (F*k)]
  exact Nat.mul_le_mul_left _ (max_le le (Nat.mul_le_mul_right _ (max_le t.1 t.2)))

/-- Common-root density relative to each competing subgraph. The factor can
include the cost of copying the two sides into disjoint layers. -/
def rooted (G Q : Graph V) (F : ℕ) (J : V → Graph V) :=
  ∀ v, ∀ A ⊆ G, 0 < (fans A Q v).card → valid G Q (J v) ∧
    (J v).card*(fans A Q v).card ≤ F*A.card*(served Q (J v)).card

def depth (n : ℕ) := Search.tuning n^2 / n + 1

theorem tradeoff {n o : ℕ} (hn : 0 < n) (small : o^7 ≤ n^5) :
    n*depth n ≤ 2*Search.tuning n^2 ∧ o ≤ depth n * Search.tuning n := by
  let t := Search.tuning n
  have a : n^4 ≤ t^7 := (Search.tune hn).2.1
  have b : n ≤ t^2 := by
    by_contra! bad
    apply (Nat.pow_lt_pow_left bad (by decide : 7 ≠ 0)).not_ge
    rw [← pow_mul]
    have q := Nat.pow_le_pow_left a 2
    rw [← pow_mul,← pow_mul,mul_comm 7] at q
    exact (Nat.pow_le_pow_right hn (by decide : 7 ≤ 4*2)).trans q
  constructor
  · rw [depth,Nat.mul_succ]
    have c := Nat.mul_div_le (t^2) n
    change n*(t^2/n)+n ≤ 2*t^2
    omega
  · have z : o*n ≤ t^3 := by
      by_contra! bad
      apply (Nat.pow_lt_pow_left bad (by decide : 7 ≠ 0)).not_ge
      rw [mul_pow,← pow_mul,mul_comm 3,pow_mul]
      apply (Nat.mul_le_mul_right _ small).trans
      rw [← pow_add]
      apply le_trans _ (Nat.pow_le_pow_left a 3)
      rw [← pow_mul]
    have u : t^2 ≤ depth n*n := by
      rw [depth,Nat.succ_mul]
      exact (Nat.lt_div_mul_add hn).le
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [mul_right_comm]
    exact z.trans ((pow_succ t 2).le.trans (Nat.mul_le_mul_right _ u))

theorem tree_case (sub : H ⊆ G) (low : H.card ≤ d*k)
    {J : V → Graph V} (trees : rooted G Q F J) : dense G H Q d k F J := by
  intro v h
  obtain ⟨valid,b⟩ := trees v H sub h
  refine ⟨valid,b.trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [mul_assoc (2*F)]
  exact Nat.mul_le_mul (by omega) low
end ReachabilityPreservers.Density

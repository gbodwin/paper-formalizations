import ShortcutComm.Graph
import ShortcutComm.Protocol

/-!
Lemma 13. The ball S of the preceding completed level is frozen.
In a round each side offers one edge from S to a vertex still undiscovered,
or a stop symbol. Accept one offer. Two stops complete the current level.
Starting a new level requires at least one discovery in the preceding one.
-/

namespace ShortcutComm
namespace BFS

open Protocol
noncomputable section

variable {V : Type} {G A B : Graph V} {r : V}

structure Tree (V : Type) where
  vs : Finset V
  edges : Graph V

def start (r : V) : Tree V := ⟨{r}, ⊥⟩

def Eligible (S : Finset V) (T : Tree V) (G : Graph V) (e : V × V) : Prop :=
  e.1 ∈ S ∧ e.2 ∉ T.vs ∧ G e.1 e.2

open Classical in
def offer (S : Finset V) (T : Tree V) (G : Graph V) : Option (V × V) :=
  if h : ∃ e, Eligible S T G e then some h.choose else none

theorem offer_yes {S : Finset V} {T : Tree V} {e : V × V}
    (h : offer S T G = some e) : Eligible S T G e := by
  unfold offer at h
  split at h
  · rename_i hex
    cases Option.some.inj h
    exact hex.choose_spec
  · contradiction

theorem offer_no {S : Finset V} {T : Tree V} (h : offer S T G = none) :
    ∀ e, ¬ Eligible S T G e := by
  unfold offer at h
  split at h
  · contradiction
  · rename_i hn
    exact fun e he => hn ⟨e, he⟩

variable [Fintype V]

def query (S : Finset V) (T : Tree V) :
    Protocol (Graph V) (Graph V) (Option (V × V)) :=
  (exchange (offer S T) (offer S T)).map (fun p => p.1.or p.2)

def roundBits (V : Type) [Fintype V] := 2 * width (Option (V × V))

@[simp] theorem cost_query (S : Finset V) (T : Tree V) (A B : Graph V) :
    (query S T).cost A B = roundBits V := by simp [query, roundBits]

theorem query_yes {S : Finset V} {T : Tree V} {e : V × V}
    (h : (query S T).out A B = some e) : Eligible S T (A ⊔ B) e := by
  simp only [query, out_map, out_exchange] at h
  cases ha : offer S T A with
  | some f =>
    rw [ha] at h
    change some f = some e at h
    cases Option.some.inj h
    obtain ⟨h1, h2, h3⟩ := offer_yes ha
    exact ⟨h1, h2, Or.inl h3⟩
  | none =>
    rw [ha] at h
    change offer S T B = some e at h
    obtain ⟨h1, h2, h3⟩ := offer_yes h
    exact ⟨h1, h2, Or.inr h3⟩

theorem query_no {S : Finset V} {T : Tree V} (h : (query S T).out A B = none) :
    ∀ u ∈ S, ∀ v, (A ⊔ B : Graph V) u v → v ∈ T.vs := by
  simp only [query, out_map, out_exchange] at h
  cases ha : offer S T A with
  | some f => rw [ha] at h; contradiction
  | none =>
    rw [ha] at h
    change offer S T B = none at h
    intro u hu v he
    by_contra hv
    rcases he with e | e
    · exact offer_no ha (u, v) ⟨hu, hv, e⟩
    · exact offer_no h (u, v) ⟨hu, hv, e⟩

variable [DecidableEq V]

def grow (T : Tree V) (e : V × V) : Tree V :=
  ⟨insert e.2 T.vs, fun x y => T.edges x y ∨ (x, y) = e⟩

def search : ℕ → Finset V → Tree V → Protocol (Graph V) (Graph V) (Tree V)
  | 0, _, T => done T
  | fuel + 1, S, T =>
    (query S T).bind fun
      | some e => search fuel S (grow T e)
      | none => if S = T.vs then done T else search fuel T.vs T

def bfsOut (r : V) := search (2 * Fintype.card V + 1) {r} (start r)

structure Inv (G : Graph V) (r : V) (d : ℕ) (S : Finset V) (T : Tree V) : Prop where
  sub : T.edges ≤ G
  incl : S ⊆ T.vs
  ball : ∀ x, x ∈ S ↔ Within G d r x
  seen : ∀ x ∈ T.vs, Within T.edges (d + 1) r x
  short : ∀ k ≤ d, ∀ x, Walk G r x k → Within T.edges k r x

structure Correct (G : Graph V) (r : V) (T : Tree V) : Prop where
  sub : T.edges ≤ G
  vertices : ∀ x, x ∈ T.vs ↔ Reach G r x
  preserve : ∀ k x, Walk G r x k → Within T.edges k r x

omit [Fintype V] [DecidableEq V] in
theorem initial (G : Graph V) (r : V) : Inv G r 0 {r} (start r) where
  sub := bot_le
  incl := Finset.Subset.refl _
  ball x := by
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨0, le_rfl, .nil _⟩
    · rintro ⟨k, hk, w⟩
      have hk' : k = 0 := by omega
      subst k
      exact w.zero_eq.symm
  seen x hx := by
    change x ∈ ({r} : Finset V) at hx
    cases Finset.mem_singleton.mp hx
    exact ⟨0, by decide, .nil _⟩
  short k hk x w := by
    have : k = 0 := by omega
    subst k
    cases w.zero_eq
    exact ⟨0, le_rfl, .nil _⟩

variable {S : Finset V} {T : Tree V} {d : ℕ}

omit [Fintype V] in
theorem Inv.discover (h : Inv G r d S T) {e : V × V} (he : Eligible S T G e) :
    Inv G r d S (grow T e) := by
  have inc : T.edges ≤ (grow T e).edges := fun _ _ a => Or.inl a
  refine ⟨?_, ?_, h.ball, ?_, ?_⟩
  · rintro u v (a | hpair)
    · exact h.sub _ _ a
    · subst e
      exact he.2.2
  · exact fun _ hm => Finset.mem_insert_of_mem (h.incl hm)
  · intro x hx
    rcases Finset.mem_insert.mp hx with hxe | hx
    · subst x
      obtain ⟨k, hk, w⟩ := (h.ball e.1).mp he.1
      obtain ⟨j, hj, w'⟩ := h.short k hk _ w
      exact ⟨j + 1, by omega, (w'.mono inc).snoc (Or.inr (Prod.eta e))⟩
    · exact (h.seen x hx).mono inc
  · exact fun k hk x w => (h.short k hk x w).mono inc

omit [Fintype V] [DecidableEq V] in
theorem Inv.advance (h : Inv G r d S T)
    (closed : ∀ u ∈ S, ∀ v, G u v → v ∈ T.vs) : Inv G r (d+1) T.vs T := by
  have full : ∀ x, Within G (d+1) r x → x ∈ T.vs := by
    rintro x ⟨k, hk, w⟩
    cases k with
    | zero =>
      exact h.incl ((h.ball x).mpr ⟨0, Nat.zero_le _, w⟩)
    | succ k =>
      obtain ⟨u, wu, e⟩ := w.last
      exact closed u ((h.ball u).mpr (wu.within (by omega))) x e
  refine ⟨h.sub, Finset.Subset.refl _, fun x => ⟨fun hx => (h.seen x hx).mono h.sub, full x⟩,
    fun x hx => (h.seen x hx).weaken (by omega), ?_⟩
  intro k hk x w
  by_cases hd : k ≤ d
  · exact h.short k hd x w
  · have e : k = d+1 := by omega
    subst k
    exact h.seen x (full x (w.within le_rfl))

omit [Fintype V] [DecidableEq V] in
theorem Inv.finish (h : Inv G r d S T)
    (closed : ∀ u ∈ S, ∀ v, G u v → v ∈ T.vs) (eq : S = T.vs) : Correct G r T := by
  have all : ∀ k x, Walk G r x k → x ∈ T.vs := by
    intro k
    induction k with
    | zero =>
      intro x w
      exact h.incl ((h.ball x).mpr (w.within (Nat.zero_le _)))
    | succ k ih =>
      intro x w
      obtain ⟨u, wu, e⟩ := w.last
      exact closed u (eq.symm ▸ ih u wu) x e
  refine ⟨h.sub, ?_, ?_⟩
  · intro x
    exact ⟨fun hx => ((h.seen x hx).mono h.sub).reach, fun ⟨k, w⟩ => all k x w⟩
  · intro k x w
    by_cases hk : k ≤ d
    · exact h.short k hk x w
    · exact (h.seen x (all k x w)).weaken (by omega)


/-- Each nonterminal round increases |S| + |T.vs|. Its final value is
twice the number of visited vertices. The extra round covers the last two stops. -/
theorem search_spec (A B : Graph V) (fuel : ℕ) (h : Inv (A ⊔ B) r d S T)
    (hf : 2 * Fintype.card V + 1 ≤ fuel + S.card + T.vs.card) :
    Correct (A ⊔ B) r ((search fuel S T).out A B) ∧
    (search fuel S T).cost A B + (S.card + T.vs.card) * roundBits V ≤
      (2 * ((search fuel S T).out A B).vs.card + 1) * roundBits V := by
  induction fuel generalizing d S T with
  | zero =>
    have := S.card_le_univ
    have := T.vs.card_le_univ
    omega
  | succ fuel ih =>
    rw [search, out_bind, cost_bind, cost_query]
    cases hq : (query S T).out A B with
    | some e =>
      simp only
      have he := query_yes hq
      have hg : (grow T e).vs.card = T.vs.card + 1 :=
        Finset.card_insert_of_notMem he.2.1
      obtain ⟨hc, hb⟩ := ih (h.discover he) (by omega)
      refine ⟨hc, ?_⟩
      rw [hg, ← Nat.add_assoc, Nat.succ_mul] at hb
      exact le_trans (by omega) hb
    | none =>
      have closed := query_no hq
      by_cases he : S = T.vs
      · simp only [he, ↓reduceIte, out_done, cost_done]
        refine ⟨h.finish closed he, ?_⟩
        rw [Nat.two_mul, Nat.add_mul _ 1, Nat.one_mul]
        omega
      · simp only [he, ↓reduceIte]
        have hs : S.card < T.vs.card := Finset.card_lt_card ⟨h.incl,
          fun hh => he (Finset.Subset.antisymm h.incl hh)⟩
        obtain ⟨hc, hb⟩ := ih (h.advance closed) (by omega)
        refine ⟨hc, le_trans ?_ hb⟩
        have hmul := Nat.mul_le_mul_right (roundBits V)
          (show S.card + T.vs.card + 1 ≤ T.vs.card + T.vs.card by omega)
        rw [Nat.succ_mul] at hmul
        omega

theorem bfsOut_spec (A B : Graph V) (r : V) :
    Correct (A ⊔ B) r ((bfsOut r).out A B) ∧
    (bfsOut r).cost A B ≤ ((bfsOut r).out A B).vs.card * (2 * roundBits V) := by
  unfold bfsOut
  obtain ⟨hc, hb⟩ := search_spec A B (2 * Fintype.card V + 1)
    (initial (A ⊔ B) r) (by omega)
  refine ⟨hc, ?_⟩
  have norm (n w : ℕ) : (2 * n + 1) * w = n * (2 * w) + w := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 n, Nat.mul_assoc]
  rw [norm] at hb
  have hs : 1 ≤ (({r} : Finset V).card + (start r).vs.card) := by
    rw [Finset.card_singleton]; omega
  have hm := Nat.mul_le_mul_right (roundBits V) hs
  rw [Nat.one_mul] at hm
  omega

omit [DecidableEq V] [Fintype V] in
theorem Correct.within_iff (h : Correct G r T) (x : V) (k : ℕ) :
    Within T.edges k r x ↔ Within G k r x := by
  refine ⟨fun a => a.mono h.sub, ?_⟩
  rintro ⟨j, hj, w⟩
  exact (h.preserve j x w).weaken hj

omit [DecidableEq V] [Fintype V] in
theorem Correct.reach_iff (h : Correct G r T) (x : V) :
    Reach T.edges r x ↔ Reach G r x := by
  refine ⟨fun a => a.mono h.sub, ?_⟩
  rintro ⟨k, w⟩
  exact (h.preserve k x w).reach

def bfsIn (r : V) : Protocol (Graph V) (Graph V) (Tree V) :=
  ((bfsOut r).localize rev rev).map fun t => ⟨t.vs, rev t.edges⟩

theorem bfsIn_spec (A B : Graph V) (r : V) :
    ((bfsIn r).out A B).edges ≤ A ⊔ B ∧
    (∀ x, x ∈ ((bfsIn r).out A B).vs ↔ Reach (A ⊔ B) x r) ∧
    (∀ k x, Walk (A ⊔ B) x r k → Within ((bfsIn r).out A B).edges k x r) ∧
    (bfsIn r).cost A B ≤ ((bfsIn r).out A B).vs.card * (2 * roundBits V) := by
  obtain ⟨hc, hb⟩ := bfsOut_spec (rev A) (rev B) r
  simp only [bfsIn, out_map, out_localize, cost_map, cost_localize]
  refine ⟨rev_mono hc.sub, ?_, ?_, hb⟩
  · intro x
    rw [hc.vertices]
    exact ⟨fun hw => hw.reverse, fun hw => hw.reverse⟩
  · intro k x w
    obtain ⟨j, hj, w'⟩ := hc.preserve k x w.reverse
    exact ⟨j, hj, w'.reverse⟩

end
end BFS
end ShortcutComm

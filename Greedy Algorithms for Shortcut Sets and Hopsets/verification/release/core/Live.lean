import Routes
import Terminal
namespace ShortcutRAM.Cache
open Cmd E
variable {c : Config} {m : Mem} {i j k : Nat}

def Important (c : Config) (m : Mem) (i j : Nat) := word c (rd m 19 (i*c.n+j)) ≠ 0

theorem demand_test (h : Room c) (m : Mem) (hi : i < c.n) (hj : j < c.n) :
    (need (lit i) (lit j)).eval c (act c tabulate m) = word c (rd m 19 (i*c.n+j)) := by
  have a : ∀ t : Mem, (lit i).eval c t = i := fun _ => h.fits (by omega)
  have b : ∀ t : Mem, (lit j).eval c t = j := fun _ => h.fits (by omega)
  unfold need
  rw [E.eval,eval_index h hi hj (a _) (b _),frame _ _ _ (by decide +kernel)]

theorem observed_eq (h : Room c) (m : Mem) (hi : i < c.n) (hj : j < c.n) :
    observed c (act c tabulate m) i j =
      if word c (rd m 19 (i*c.n+j)) = 0 then 0 else read c (act c tabulate m) i i j := by
  have a : ∀ t : Mem, (lit i).eval c t = i := fun _ => h.fits (by omega)
  have b : ∀ t : Mem, (lit j).eval c t = j := fun _ => h.fits (by omega)
  unfold observed price
  rw [demand_test h m hi hj,E.eval,evalLoc h hi hi hj (a _) (a _) (b _)]
  rfl

/-- Invariants on *pre-sweep* data. In particular these hypotheses have
no reference to bank 20, no prices, no tie choice, and no output state. -/
structure InputRows (c : Config) (m : Mem) (rank : Nat → Nat) : Prop where
  topo : ∀ i < c.n, Indexing c m i rank
  paths : ∀ i < c.n, ∀ j < c.n, Important c m i j → ∃ z, Route c m i i j z
  reaches : ∀ i < c.n, ∀ j < c.n, Important c m i j → word c (rd m 2 (i*c.n+j)) ≠ 0
  positive : 0 < word c (register m 2)

theorem bounded_rows (h : Room c) {rank : Nat → Nat} (H : InputRows c m rank) :
    Bounded c (act c tabulate m) := by
  intro i hi j hj
  rw [observed_eq h m hi hj]
  split
  · omega
  rename_i he
  obtain ⟨z,hz⟩ := H.paths i hi j hj he
  have ho := H.topo i hi
  have le := (exact_price h ho hi hi hj).1 _ hz
  have := (cheapest h ho hi hz).2
  have := ho.bound j hj
  omega

theorem large_entry (c : Config) (s : Mem) (k : Nat) (hk : k ≤ c.n*c.n)
    (hl : 1 < peak c s k) :
    ∃ i < c.n, ∃ j < c.n, 1 < observed c s i j := by
  induction k with
  | zero => rw [peak] at hl; omega
  | succ k ih =>
    rw [peak] at hl
    by_cases ht : 1 < peak c s k
    · exact ih (by omega) ht
    have hp : 0 < c.n := by
      by_cases hz : c.n = 0
      · simp [hz] at hk
      · omega
    exact ⟨k/c.n,(Nat.div_lt_iff_lt_mul hp).mpr hk,k%c.n,Nat.mod_lt k hp,by omega⟩

/-- A loop preserves an individual register when neither a counter nor
any explicit assignment in its body can write to it. -/
def clear (r : Nat) : Cmd → Bool
 | .store b a _ => b%256 != 0 || match a with
    | .lit n => decide (n ≤ 64) && n != r
    | _ => false
 | .seq p q => clear r p && clear r q
 | .guard _ p => clear r p
 | .loop i _ _ p => decide (i ≤ 64) && i != r && clear r p

theorem reg_fixed (h : Room c) (p : Cmd) (m : Mem) (hi : clear i p = true) :
    register (act c p m) i = register m i := by
  induction p generalizing m with
  | store b a x =>
    rw [store_act]
    by_cases hb : b%256 = 0
    · cases a <;> simp [clear,hb] at hi
      rename_i n
      unfold register
      rw [read_write,E.eval,ww,h.fits (by have := hi.1; omega : n ≤ _+4*c.n*c.n*c.n),
        ite_eq_right (fun e => hi.2 e.2)]
    exact read_other hb
  | seq p q hp hq =>
    simp only [clear,Bool.and_eq_true] at hi
    rw [seq_act,hq _ hi.2,hp _ hi.1]
  | guard e p ih =>
    rw [guard_act]; split
    · rfl
    · exact ih _ hi
  | loop j f e p ih =>
    simp [clear] at hi
    simp only [act,Cmd.run]
    generalize min (f*(c.n+1)) (e.eval c m) = n
    induction n with
    | zero => rfl
    | succ n H =>
      simp only [times]
      exact (ih _ hi.2).trans ((get_other h hi.1.1 hi.1.2).trans H)

theorem rows_safe (h : Room c) {rank : Nat → Nat} (H : InputRows c (before c k) rank) :
    SafeRows c k := by
  have hb := bounded_rows h H
  refine ⟨hb,?_⟩
  intro hl
  have hm : register (snapshot c k) 2 = register (before c k) 2 :=
    reg_fixed h tabulate _ (by decide +kernel)
  unfold live at hl
  rw [hm] at hl
  obtain ⟨i,hi,j,hj,high⟩ := large_entry _ _ _ (Nat.le_refl _) (Nat.lt_of_le_of_lt H.positive hl)
  unfold snapshot at high
  rw [observed_eq h _ hi hj] at high
  split at high
  · omega
  rename_i hn
  refine ⟨i,hi,j,hj,?_,?_⟩
  · intro he
    subst j
    have le := (exact_price h (H.topo i hi) hi hi hi).1 _ .atStart
    have := start_le h (before c k) i
    omega
  unfold tested snapshot
  rw [frame _ _ _ (by decide +kernel),frame _ _ _ (by decide +kernel)]
  exact H.reaches _ hi _ hj hn

theorem verified_round (h : Room c) {rank : Nat → Nat} (H : InputRows c (before c k) rank)
    (hr : ready c k) :
    (live c (snapshot c k) → ∃ u v, RecordsChoice c k u v) ∧
    (k < passes c → ¬ live c (snapshot c k) →
      Encodes c (states c k).1 (run c.n c.input).1) :=
  ⟨(one_round h _ hr (rows_safe h H)).1,fun hk => output_from_stop _ h _ hk hr (bounded_rows h H)⟩

end ShortcutRAM.Cache

import RestorableShortestPaths.CorePulse

/-!
# Earliest acceptance and geometric cost

The local stop operator tests the next round only after all earlier
tests failed. The fuel bound depends only on the public address space.
-/

namespace RestorableShortestPaths.Distributed.Discovery

open Local

variable {n i D k : Nat} {G : Graph (Fin n)} {P : Neighbors n} {o : Fin n}

def watch (p : Nat → Bool) : Nat → Option Nat
  | 0 => if p 0 then some 0 else none
  | k+1 => match watch p k with
    | some j => some j
    | none => if p (k+1) then some (k+1) else none

theorem watch_wait (p : Nat → Bool) (h : ∀ j ≤ k, p j ≠ true) : watch p k = none := by
  induction k with
  | zero => simp [watch,h 0 (by omega)]
  | succ k ih => simp [watch,ih (fun j hj => h j (by omega)),h (k+1) (by omega)]

theorem watch_first (p : Nat → Bool) (hi : i ≤ k) (hp : p i = true)
    (he : ∀ j < i, p j ≠ true) : watch p k = some i := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [watch,hp]
  | succ k ih =>
    by_cases h : i ≤ k
    · simp [watch,ih h]
    have : i = k+1 := by omega
    subst i
    simp [watch,watch_wait p (k := k) (fun j hj => he j (by omega)),hp]

def probe (P : Neighbors n) (o x : Fin n) : Option Nat :=
  watch (fun j => accept P o (2^j) x) (n.log2 + 1)

def expense : Nat → Nat
  | 0 => 3*2^0+1
  | j+1 => expense j + (3*2^(j+1)+1)

theorem expense_le (i : Nat) : expense i + 4 ≤ 8*2^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h : 0 < 2^i := by positivity
    rw [expense,Nat.pow_succ]
    omega

structure Bounds (G : Graph (Fin n)) (P : Neighbors n) (o : Fin n) (D i : Nat) : Prop where
  accepted : ∀ x, probe P o x = some i
  bound : Diameter G (2*2^i)
  size : 2*2^i ≤ 4*(D+1)
  rounds : expense i ≤ 16*(D+1)

theorem discover (h : Input G P) (hc : Connected G) (hd : Diameter G D)
    (o : Fin n) : ∃ i, Bounds G P o D i := by
  classical
  have hn : Within G o (2^(n.log2+1)) := by
    intro y
    obtain ⟨p,hp⟩ := (hc y o).shortest
    have hl := List.Nodup.length_le_card hp.simple
    simp only [vertices,List.length_append,List.length_map,List.length_cons,List.length_nil,
      Fintype.card_fin] at hl
    exact ⟨_,hp.walk,(show p.length ≤ n by omega).trans Nat.lt_log2_self.le⟩
  have hD : Within G o (2^((D+1).log2+1)) := by
    intro y
    obtain ⟨p,hp,hl⟩ := hd y o (hc y o)
    exact ⟨_,hp,hl.trans ((Nat.le_succ D).trans Nat.lt_log2_self.le)⟩
  have hex : ∃ j, Within G o (2^j) := ⟨_,hn⟩
  let i := Nat.find hex
  have hi : Within G o (2^i) := Nat.find_spec hex
  have h₁ : i ≤ n.log2+1 := Nat.find_min' hex hn
  have h₂ : i ≤ (D+1).log2+1 := Nat.find_min' hex hD
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) h₂
  rw [Nat.pow_succ] at h₃
  have h₄ : 2^(D+1).log2 ≤ D+1 := Nat.log2_self_le (Nat.succ_ne_zero D)
  have he := expense_le i
  refine ⟨i,?_,hi.diameter,by omega,by omega⟩
  intro x
  apply watch_first _ h₁ ((accept_iff h hc _).mpr hi)
  intro j hj he
  exact Nat.find_min hex hj ((accept_iff h hc _).mp he)

end RestorableShortestPaths.Distributed.Discovery

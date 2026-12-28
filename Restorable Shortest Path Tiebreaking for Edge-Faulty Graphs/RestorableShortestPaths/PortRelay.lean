import RestorableShortestPaths.PortMarks

/-! Relay one tagged ancestor per active job and phase. A parent outside
the active set has already sent its base record on the incident port. -/
namespace RestorableShortestPaths.Distributed.Truncated.PortRelay
open Binary Local Blocks PortMarks

variable {n m H B bits c σ q : Nat} {G : Graph (Fin n)} {P : Neighbors n}
    {A : State n} {a : Shift (addresses₁ n) q} {U : Memory n (addresses₁ n)}

abbrev Tables (n : Nat) := Fin n → Data n

def tagArc (cap : Nat) (f : Fin m → Option (Arc (Fin n))) : PacketList :=
  (batch cap f).map fun z => tag z.1 (arcWord z.2)

def decode (n m : Nat) (b : Bits) : Option (Fin m × Arc (Fin n)) := do
  let (i,u) ← untag m b
  return (i,← readArc n u)

theorem decode_tag (i : Fin m) (e : Arc (Fin n)) :
    decode n m (tag i (arcWord e)) = some (i,e) := by
  simp [decode,untag_tag,arc_decode]

theorem unpack (cap : Nat) (f : Fin m → Option (Arc (Fin n))) :
    (tagArc cap f).filterMap (decode n m) = batch cap f := by
  simp [tagArc,List.filterMap_map,decode_tag]

theorem limits (h : WireLimit n c bits q) (hm : m ≤ n^5) (cap : Nat)
    (f : Fin m → Option (Arc (Fin n))) : bounded n c cap (tagArc cap f) := by
  refine ⟨by rw [tagArc,List.length_map];exact batch_bound ..,?_⟩
  intro b hb
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
  exact h.arc hm _ _

def active (R : Tables n) (H B : Nat) (s : Fin n) (e : Arc (Fin n)) (x : Fin n) :=
  (offset (one e) (R s) H B x).isSome

def old (R : Tables n) (H : Nat) (s x : Fin n) :=
  (R s x []).map (shrink H)

def fallback (R : Tables n) (H : Nat) (s x : Fin n) :=
  ((old R H s x).map Record.trail).getD []

def parent (R : Tables n) (U : Memory n (addresses₁ n)) (H B : Nat)
    (s : Fin n) (e : Arc (Fin n)) (x : Fin n) :=
  if active R H B s e x then (U (id₁ n (s,e)) x).bind Label.parent else none

def sparseAt {α : Type} (R : Tables n) (H B : Nat) (x : Fin n)
    (F : Fin n → Arc (Fin n) → Option α) (i : Fin (addresses₁ n)) :=
  let z := (id₁ n).symm i
  if active R H B z.1 z.2 x then F z.1 z.2 else none

def receive (R : Tables n) (H B j : Nat) (s : Fin n) (e : Arc (Fin n)) (y : Fin n)
    (words : PacketList) : Option (Arc (Fin n)) :=
  if active R H B s e y then
    (words.filterMap (decode n (addresses₁ n))).lookup (id₁ n (s,e))
  else (fallback R H s y).reverse[j]?

def send (P : Neighbors n) (R : Tables n) (U : Memory n (addresses₁ n)) (H B σ : Nat) :
    Nat → Fin n → Fin n → Arc (Fin n) → Option (Arc (Fin n))
  | 0,x,s,e => match parent R U H B s e x with
    | none => (fallback R H s x).reverse[0]?
    | some y => some (y,x)
  | j+1,x,s,e => match parent R U H B s e x with
    | none => (fallback R H s x).reverse[j+1]?
    | some y => if y ∈ P x then
        receive R H B j s e y (tagArc (capacity₁ σ H B)
          (sparseAt R H B y (send P R U H B σ j y)))
      else none

def original (A : State n) (H B : Nat) : Tables n :=
  fun s => data₀ (row A s) H B

theorem old_eq (A : State n) (H B : Nat) (s x : Fin n) :
    old (original A H B) H s x = gather (row A s) H x :=
  base_shrink A x s (show H ≤ stored H B by unfold stored width;omega)

theorem fallback_eq (A : State n) (H B : Nat) (s x : Fin n) :
    fallback (original A H B) H s x = (basePlan (row A s)).collect H x := by
  rw [fallback,old_eq,gather]
  cases eq : row A s x with
  | some => rfl
  | none =>
    have hn : (basePlan (row A s)).parent x=none := by simp [basePlan,eq]
    have emp (j : Nat) : (basePlan (row A s)).send j x = none := by
      rw [plan_nil hn]
      simp [basePlan]
    simp [Plan.collect,emp]

structure Links (G : Graph (Fin n)) (A : State n) (U : Memory n (addresses₁ n)) (H B σ : Nat) : Prop where
  port : ∀ s e x y, (plan₁ A U s e H B H).parent x = some y → G.adj y x
  load : ∀ x j, j < H → (present (relay A U H B H j x)).card ≤ capacity₁ σ H B

theorem send_eq (hp : Input G P) (h : Links G A U H B σ) (j : Nat) (hj : j<H)
    (x s : Fin n) (e : Arc (Fin n)) :
    send P (original A H B) U H B σ j x s e = (plan₁ A U s e H B H).send j x := by
  have par (x s : Fin n) (e : Arc (Fin n)) :
      parent (original A H B) U H B s e x = (plan₁ A U s e H B H).parent x := rfl
  induction j generalizing x s e with
  | zero =>
    rw [send,Plan.send,par,fallback_eq]
    rfl
  | succ j ih =>
    rw [send,Plan.send,par,fallback_eq]
    cases eq : (plan₁ A U s e H B H).parent x with
    | none => rfl
    | some y =>
      have hy := (hp x y).mpr (G.symm (h.port s e x y eq))
      have oldsend : sparseAt (original A H B) H B y
          (send P (original A H B) U H B σ j y) = relay A U H B H j y := by
        funext i
        simp only [sparseAt,ih (by omega),relay,sparse,active,original]
      simp only [hy,ite_true,receive,oldsend,unpack,fallback_eq,active,original]
      rw [batch_lookup (h.load y j (by omega))]
      simp only [relay,sparse,Equiv.symm_apply_apply]
      split
      · rfl
      · rename_i hn
        exact (plan_nil (P:=plan₁ A U s e H B H) (by simp [plan₁,hn])).symm

end RestorableShortestPaths.Distributed.Truncated.PortRelay

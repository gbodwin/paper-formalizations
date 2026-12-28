import RestorableShortestPaths.ClusterFlood
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Basic

/-! # A black-box simulation with one packet per directed port per slot

Each job is a synchronous local program. At its next launch phase a vertex
replays its own transition function on the previously received tagged
messages. Local recomputation is free in CONGEST. In particular the
scheduler does not inspect the communication pattern of an unexecuted job.
-/

namespace RestorableShortestPaths.Schedule.BlackBox

open Padding.Flood (Ports)

structure Program (n m : Nat) (S P : Type*) where
  start : Fin m → Fin n → S
  send : Fin m → Nat → Fin n → Fin n → S → Option P
  update : Fin m → Nat → Fin n → S → (Fin n → Option P) → S

variable {n m d : Nat} {S P : Type*}

abbrev Inbox (n m : Nat) (P : Type*) := Fin n → Fin n → Fin m → Nat → Option P

def localState (B : Program n m S P) (N : Ports n) (H : Inbox n m P) (j : Fin m) (v : Fin n) :
    Nat → S
  | 0 => B.start j v
  | r+1 => B.update j r v (localState B N H j v r) (fun u =>
      if u ∈ N v then H v u j r else none)

def alone (B : Program n m S P) (N : Ports n) (j : Fin m) : Nat → Fin n → S
  | 0 => B.start j
  | r+1 => fun v => B.update j r v (alone B N j r v) (fun u =>
      if u ∈ N v then B.send j r u v (alone B N j r u) else none)

abbrev Times (n m : Nat) := Fin m → Fin n → Nat → Nat
abbrev Key (m d : Nat) := Fin (m*d)

def decode (z : Key m d) : Fin m × Fin d := finProdFinEquiv.symm z

def offer (B : Program n m S P) (N : Ports n) (T : Times n m) (H : Inbox n m P)
    (t : Nat) (u v : Fin n) (z : Key m d) : Option P :=
  let (i,r) := decode z
  if T i u r.val = t then B.send i r.val u v (localState B N H i u r.val) else none

def idealOffer (B : Program n m S P) (N : Ports n) (T : Times n m)
    (t : Nat) (u v : Fin n) (z : Key m d) : Option P :=
  let (i,r) := decode z
  if T i u r.val = t then B.send i r.val u v (alone B N i r.val u) else none

def active {K : Nat} (f : Fin K → Option P) := Finset.univ.filter (fun z => (f z).isSome)

def batch {K : Nat} (cap : Nat) (f : Fin K → Option P) : List (Fin K × Option P) :=
  (((active f).sort).take cap).map (fun z => (z,f z))

theorem batch_length {K : Nat} (cap : Nat) (f : Fin K → Option P) :
    (batch cap f).length ≤ cap := by simp [batch]

theorem receive {K : Nat} (cap : Nat) (f : Fin K → Option P) (hc : (active f).card ≤ cap)
    (z : Fin K) : ((batch cap f).lookup z).join = f z := by
  unfold batch
  rw [List.take_of_length_le (by simpa using hc : ((active f).sort (· ≤ ·)).length ≤ cap)]
  by_cases hz : z ∈ active f
  · rw [List.lookup_graph f ((Finset.mem_sort ..).mpr hz)]
    rfl
  · have he : f z = none := by cases h : f z <;> simp_all [active]
    have hn : z ∉ (active f).sort := fun h => hz ((Finset.mem_sort ..).mp h)
    have no : (((active f).sort (· ≤ ·)).map (fun z => (z,f z))).lookup z = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p hp
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      have hz' : z ≠ u := fun h => hn (h ▸ hu)
      simpa using hz'
    rw [no,he]
    rfl

/-- One block transmits the indexed elements of each sender's bounded list
in physical slot order. Only the receiving port reads that list. -/
def run (B : Program n m S P) (N : Ports n) (T : Times n m) (d cap : Nat) : Nat → Inbox n m P
  | 0 => fun _ _ _ _ => none
  | t+1 =>
    let H := run B N T d cap t
    fun v u i r =>
      if hr : r < d then
        if u ∈ N v then
          let f := offer (d := d) B N T H t u v
          let z := finProdFinEquiv (i,(⟨r,hr⟩ : Fin d))
          (((batch cap f).lookup z).join).or (H v u i r)
        else none
      else none

def Causal (N : Ports n) (T : Times n m) (d : Nat) :=
  ∀ i u v r s, u ∈ N v → r < s → s ≤ d → T i u r < T i v s

def Fits (B : Program n m S P) (N : Ports n) (T : Times n m) (d cap : Nat) :=
  ∀ t u v, u ∈ N v → (active (idealOffer (d := d) B N T t u v)).card ≤ cap

def CorrectBefore (B : Program n m S P) (N : Ports n) (T : Times n m) (H : Inbox n m P)
    (d t : Nat) :=
  ∀ v u i r, u ∈ N v → r < d → H v u i r =
    if T i u r < t then B.send i r u v (alone B N i r u) else none

theorem state_eq (B : Program n m S P) (N : Ports n) (T : Times n m)
    {H : Inbox n m P} {t : Nat} (hH : CorrectBefore B N T H d t) {i : Fin m} {v : Fin n}
    {r : Nat} (hr : r ≤ d) (hT : ∀ u ∈ N v, ∀ s < r, T i u s < t) :
    localState B N H i v r = alone B N i r v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [localState,alone]
    apply congrArg₂ (B.update i r v)
    · exact ih (by omega) (fun u hu s hs => hT _ hu _ (by omega))
    · funext u
      by_cases hu : u ∈ N v
      · simp only [ite_eq_left hu]
        rw [hH v u i r hu (by omega),ite_eq_left (hT u hu r (by omega))]
      · simp [hu]

theorem run_correct (B : Program n m S P) (N : Ports n) (T : Times n m) (cap : Nat)
    (hT : Causal N T d) (hc : Fits B N T d cap) (t : Nat) :
    CorrectBefore B N T (run B N T d cap t) d t := by
  induction t with
  | zero => intro v u i r _ _; simp [run]
  | succ t ih =>
    intro v u i r hu hr
    let H := run B N T d cap t
    have hf : offer (d := d) B N T H t u v = idealOffer B N T t u v := by
      funext z
      simp only [offer,idealOffer]
      split
      next he =>
        rw [state_eq B N T ih (by omega) (fun w hw s hs => he ▸ hT _ _ _ _ _ hw hs (by omega))]
      · rfl
    dsimp only [H] at hf
    simp only [run,dite_eq_left hr,ite_eq_left hu,hf,receive cap _ (hc t u v hu),idealOffer,
      decode,Equiv.symm_apply_apply,ih v u i r hu hr]
    by_cases he : T i u r = t
    · simp [he]
    · by_cases ht : T i u r < t <;> simp [he,ht,show (T i u r < t+1) ↔ T i u r < t by omega]

/-- A node obtains its own output by replaying its local program on the
buffer at its final scheduled phase. -/
theorem output (B : Program n m S P) (N : Ports n) (T : Times n m) (cap : Nat)
    (ht : Causal N T d) (hc : Fits B N T d cap) (i : Fin m) (v : Fin n) :
    localState B N (run B N T d cap (T i v d)) i v d = alone B N i d v :=
  state_eq B N T (run_correct B N T cap ht hc _) le_rfl
    (fun u hu s hs => ht i u v s d hu hs le_rfl)

end RestorableShortestPaths.Schedule.BlackBox

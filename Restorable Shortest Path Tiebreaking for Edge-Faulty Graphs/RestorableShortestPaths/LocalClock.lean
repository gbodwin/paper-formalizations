import RestorableShortestPaths.ScheduledRun

/-! # Local implementation of the launch clock

Each word used at a vertex is a received field coefficient in a layer
where its radius test succeeded. The sender that chose the coefficient
was the physical center of that cluster. The simulation uses no oracle
for a remote coefficient. Sources and receivers have the same public IDs.
-/

namespace RestorableShortestPaths.Schedule.Private

open Padding (Flood.Ports)
open Padding.Flood
open Padding.Local (copies)
variable {n L q N k h m : Nat} [NeZero n] [NeZero h] [Fact N.Prime]

def roots (A : Ports n) (b : Nat) (a : Fin L → Delays n q) (i : Fin L) (v : Fin n) :=
  (formed A b (a i)).root v

def stored (A : Ports n) (b : Nat) (a : Fin L → Delays n q) (seed : Tape (L*n) k N)
    (v : Fin n) (z : Fin (L*n)) (j : Fin k) : ZMod N :=
  let i := (finProdFinEquiv.symm z).1
  let f := formed A b (a i)
  let localWord := fun x : Fin n => seed (finProdFinEquiv (i,x))
  (signal f localWord (f.depth v+j.val) v).getD 0

theorem stored_at {A : Ports n} {G : Graph (Fin n)} (hA : ∀ v u, u ∈ A v ↔ G.adj v u)
    (b : Nat) (a : Fin L → Delays n q) (seed : Tape (L*n) k N) (v : Fin n) (r : Nat)
    (z : Fin (L*n)) (hz : z ∈ copies A (roots A b a) v r) :
    stored A b a seed v z = seed z := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  funext j
  simp only [stored,Equiv.symm_apply_apply]
  rw [arrives (formed_valid hA b (a i))]
  rfl

def localTime (A : Ports n) (b : Nat) (a : Fin L → Delays n q) (seed : Tape (L*n) k N)
    (Q : Nat) (id : Fin m → Fin N) : BlackBox.Times n m :=
  fun i v r => r + earliest (h := h) Q (copies A (roots A b a) v r)
    (words (stored A b a seed v) id i)

theorem clock_exact {A : Ports n} {G : Graph (Fin n)} (hA : ∀ v u, u ∈ A v ↔ G.adj v u)
    (b : Nat) (a : Fin L → Delays n q) (seed : Tape (L*n) k N) (Q : Nat) (id : Fin m → Fin N) :
    localTime (h := h) A b a seed Q id = time (h := h) A (roots A b a) Q id seed := by
  funext i v r
  unfold localTime time
  congr 1
  unfold earliest
  split
  next hh =>
    have he : (copies A (roots A b a) v r).image (words (stored A b a seed v) id i) =
        (copies A (roots A b a) v r).image (words seed id i) := by
      apply Finset.image_congr
      intro z hz
      unfold words
      rw [stored_at hA b a seed v r z hz]
    congr 1
    have aux {s t : Finset (Fin N)} (hs : s.Nonempty) (ht : t.Nonempty) (e : s=t) : s.min' hs=t.min' ht := by
      subst t
      rfl
    exact aux _ _ he
  · rfl

theorem dense_of_padded {A : Ports n} {G : Graph (Fin n)} (hA : ∀ v u, u ∈ A v ↔ G.adj v u)
    {b D pads : Nat} {a : Fin (16*pads) → Delays n q} (hc : Padding.Execution.Agree G A b D a) :
    Dense A (roots A b a) (2*pads) D := by
  have hb (v : Fin n) : ∃ good : Finset (Fin (16*pads)), 2*pads ≤ good.card ∧
      ∀ i ∈ good, Padding.Local.Ball G (roots A b a i) v D := by
    obtain ⟨good,hl,hh⟩ := hc v
    exact ⟨good,hl,fun i hi u p hp hd => Fin.ext (hh i hi u p hp hd)⟩
  intro v r hr
  obtain ⟨hl,hu⟩ := Padding.Local.coverage hA _ hb v r hr
  exact ⟨hl,by omega⟩

end RestorableShortestPaths.Schedule.Private

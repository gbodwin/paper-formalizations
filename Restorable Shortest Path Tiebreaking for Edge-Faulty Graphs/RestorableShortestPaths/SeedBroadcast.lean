import RestorableShortestPaths.ClusterTree

/-! # Pipelining the seed on locally selected parent ports

A center holds k words. In its jth slot, each nonroot forwards the packet
received on its parent port in the preceding physical round. The numerical
depth of each child is exactly one greater than its parent's depth. At most
one field element traverses a directed port per round, with silence as a
separate case.
-/

namespace RestorableShortestPaths.Schedule.Padding.Flood

variable {n k R : Nat} {W : Type*}

structure Forest (n : Nat) where
  parent : Fin n → Option (Fin n)
  root : Fin n → Fin n
  depth : Fin n → Nat

def ValidForest (f : Forest n) (N : Ports n) := ∀ v, match f.parent v with
  | none => f.root v = v
  | some u => u ∈ N v ∧ f.depth v = f.depth u+1 ∧ f.root v=f.root u

def formed [NeZero n] (N : Ports n) {q : Nat} (b : Nat) (a : Delays n q) : Forest n :=
  let x := labels N b a
  ⟨parent N x,fun v => identifier (x v),fun v => x v / n⟩

theorem formed_valid [NeZero n] {G : Graph (Fin n)} {N : Ports n}
    (hN : ∀ v u, u ∈ N v ↔ G.adj v u) {q : Nat} (b : Nat) (a : Delays n q) :
    ValidForest (formed N b a) N := parent_spec hN b a

def speak (f : Forest n) (localWord : Fin n → Fin k → W)
    (prev : Fin n → Option W) (t : Nat) (v : Fin n) : Option W :=
  if f.depth v ≤ t then
    if h : t-f.depth v < k then
      match f.parent v with
      | none => some (localWord v ⟨_,h⟩)
      | some u => prev u
    else none
  else none

def signal (f : Forest n) (localWord : Fin n → Fin k → W) : Nat → Fin n → Option W
  | 0 => speak f localWord (fun _ => none) 0
  | t+1 => speak f localWord (signal f localWord t) (t+1)

theorem arrives {f : Forest n} {N : Ports n} (hf : ValidForest f N)
    (localWord : Fin n → Fin k → W) (v : Fin n) (j : Fin k) :
    signal f localWord (f.depth v+j.val) v = some (localWord (f.root v) j) := by
  generalize ht : f.depth v + j.val = t
  induction t generalizing v with
  | zero =>
    have hd : f.depth v = 0 := by omega
    have hh : j.val = 0 := by omega
    have hv := hf v
    cases hp : f.parent v with
    | none =>
      rw [hp] at hv
      change f.root v = v at hv
      simp [signal,speak,hd,hp,hv,← hh,j.isLt]
    | some u =>
      rw [hp] at hv
      exact False.elim (by have h := hv.2.1; omega)
  | succ t ih =>
    have hv := hf v
    have hd : f.depth v ≤ t+1 := by omega
    have hdiff : t+1-f.depth v = j.val := by omega
    cases hp : f.parent v with
    | none =>
      rw [hp] at hv
      change f.root v = v at hv
      simp [signal,speak,hp,hv,hd,hdiff,j.isLt]
    | some u =>
      rw [hp] at hv
      obtain ⟨_,hdepth,hroot⟩ := hv
      simp only [signal,speak,ite_eq_left hd,hdiff,dite_eq_left j.isLt,hp,hroot]
      exact ih u (by omega)

theorem deadline {f : Forest n} (bound : ∀ v, f.depth v ≤ R) (v : Fin n) (i : Fin k) :
    f.depth v+i.val < R+k := Nat.add_lt_add_of_le_of_lt (bound v) i.isLt

end RestorableShortestPaths.Schedule.Padding.Flood

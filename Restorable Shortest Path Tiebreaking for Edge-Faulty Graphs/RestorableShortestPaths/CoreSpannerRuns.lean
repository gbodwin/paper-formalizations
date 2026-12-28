import RestorableShortestPaths.CoreJoint

/-!
# The three private-tape spanner constructions

The experiment uses separate center and preserver tapes. Its second
tape range depends only on public parameters, independently of the actual
number of centers. It is valid even when no vertex is selected.
-/

namespace RestorableShortestPaths.Distributed.Additive

open Truncated Sample Local

variable {n m c D : Nat} {G : Graph (Fin n)} {edge : Fin m → Arc (Fin n)}
  {P : Neighbors n}

abbrev Random₁ (n m c : Nat) := Draws n m (c+2)
abbrev Random₂ (n m c : Nat) := Tape₂ n m (c+2) (quota n 2 c)
abbrev Random₃ (n m c : Nat) := Tape₃ n m (c+2) (quota n 8 c)

def state₁ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (D c : Nat)
    (z : Coin n 1 × Random₁ n m c) : State n :=
  let net := setup P (distribute (ordered edge) z.2)
  live net (distanceSize n (c+2)) (centers z.1) (D + quota n 1 c)

def OneRun (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D c : Nat) : Prop :=
  Joint (α := Random₁ n m c) G P 1 c 1 1
    (fun z => selected (state₁ P edge D c z))
    (fun z => baseNote (state₁ P edge D c z))
    (fun z => Outcome G P D (distribute (ordered edge) z.2))

def TwoRun (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D c : Nat) : Prop :=
  let j := pipeline n (quota n 2 c) D 2
  Joint (α := Random₂ n m c) G P 2 c 2 edge₂
    (fun z => test₂ P edge j (centers z.1) z.2)
    (fun z => final₂ P edge j (centers z.1) z.2)
    (fun z => Certified₂ G P edge j (centers z.1) z.2)

def ThreeRun (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D c : Nat) : Prop :=
  let j := pipeline n (quota n 8 c) D 8
  Joint (α := Random₃ n m c) G P 8 c 3 edge₃
    (fun z => test₃ P edge j (centers z.1) z.2)
    (fun z => final₃ P edge j (centers z.1) z.2)
    (fun z => Certified₃ G P edge j (centers z.1) z.2)

theorem success₁ (h : Presentation G (List.ofFn edge)) (hp : Input G P) (hn : 2 ≤ n)
    (hd : Diameter G D) (c : Nat) : OneRun G P edge D c := by
  classical
  have ht : Usually n (c+2) (fun z : Random₁ n m c =>
      Outcome G P D (distribute (ordered edge) z)) := by
    unfold Usually
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact (lemma36 h hp hn hd (c+2)).2
  unfold OneRun
  apply joint hn hp (by decide) (by decide)
  intro a ha
  apply ht.mono
  intro z hz
  obtain ⟨hc,he,_⟩ := (hz (centers a)).2 (D + quota n 1 c) (Nat.add_le_add_left ha _)
  refine ⟨hz,⟨he,?_⟩,(baseNote_reports _).known hp he.1⟩
  rw [Nat.pow_one,show 2*1-1 = 1 by decide,Nat.pow_one]
  apply (graphOf_count _).trans
  apply (hc.trans (Nat.mul_le_mul_right n ha)).trans
  rw [Nat.mul_comm (quota n 1 c)]
  norm_num
  nlinarith [Nat.zero_le (n*quota n 1 c)]

theorem success₂ (h : Presentation G (List.ofFn edge)) (hp : Input G P) (hn : 2 ≤ n)
    (hd : Diameter G D) (c : Nat) : TwoRun G P edge D c := by
  obtain ⟨hq,hle,_⟩ := quota_bound hn 2 c
  unfold TwoRun
  apply joint hn hp (by decide) (by decide)
  intro a ha
  apply (certified₂ h hp hn hd hq hle ha (Nat.le_refl _) (c+2)).mono
  exact fun _ hz => ⟨hz,hz.2,hz.known hp⟩

theorem success₃ (h : Presentation G (List.ofFn edge)) (hp : Input G P) (hn : 2 ≤ n)
    (hd : Diameter G D) (c : Nat) : ThreeRun G P edge D c := by
  obtain ⟨hq,hle,_⟩ := quota_bound hn 8 c
  unfold ThreeRun
  apply joint hn hp (by decide) (by decide)
  intro a ha
  apply (certified₃ h hp hn hd hq hle ha (Nat.le_refl _) (c+2)).mono
  exact fun _ hz => ⟨hz,hz.2.2,hz.known hp⟩

end RestorableShortestPaths.Distributed.Additive

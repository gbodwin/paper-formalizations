import RestorableShortestPaths.CoreElection

/-!
# Weight setup, discovery and the higher-fault runs on a common tape

The same private weight draw drives both source discovery and all later
searches. On successful draws every processor learns S (hence σ), so it
can use the correct ranges for each of its subsequent private words.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Local Discovery

variable {n m c σ D j : Nat} {G : Graph (Fin n)} {edge : Fin m → Arc (Fin n)}
  {P : Neighbors n} {S : Finset (Fin n)}

def Started (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (D : Nat)
    (S : Finset (Fin n)) (a : Draws n m c) : Prop :=
  Counted (setup P (distribute (ordered edge) a)) (distanceSize n c) D S

def final₂ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (j : Nat)
    (S : Finset (Fin n)) (z : Tape₂ n m c σ) : Notices n :=
  let net := setup P (distribute (ordered edge) z.1)
  notice₂ net (distanceSize n (c+5)) j S (roots z.2.1)
    (target n c (root n σ 2)) (3*roundsLog n c) z.2.2

def final₃ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (j : Nat)
    (S : Finset (Fin n)) (z : Tape₃ n m c σ) : Notices n :=
  let net := setup P (distribute (ordered edge) z.1)
  let r := root n σ 8
  notice₃ net (distanceSize n (c+5)) j σ S (roots z.2.1) (roots z.2.2.1)
    (target n c r) (target n c (r^2)) (3*roundsLog n c) z.2.2.2

theorem Certified₂.known (hp : Input G P) {z : Tape₂ n m c σ}
    (h : Certified₂ G P edge j S z) :
    Known P (final₂ P edge j S z) (test₂ P edge j S z) :=
  (reports₂ z.2.2).known hp h.2.1.1

theorem Certified₃.known (hp : Input G P) {z : Tape₃ n m c σ}
    (h : Certified₃ G P edge j S z) :
    Known P (final₃ P edge j S z) (test₃ P edge j S z) :=
  (reports₃ z.2.2.2).known hp h.2.2.1.1

def Success₂ (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D : Nat) (S : Finset (Fin n)) (z : Tape₂ n m c S.card) : Prop :=
  let j := pipeline n S.card D 2
  Started P edge D S z.1 ∧ Certified₂ G P edge j S z ∧
    Known P (final₂ P edge j S z) (test₂ P edge j S z)

def Success₃ (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (D : Nat) (S : Finset (Fin n)) (z : Tape₃ n m c S.card) : Prop :=
  let j := pipeline n S.card D 8
  Started P edge D S z.1 ∧ Certified₃ G P edge j S z ∧
    Known P (final₃ P edge j S z) (test₃ P edge j S z)

theorem launch₂ (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hc : Connected G) (hd : Diameter G D) (hs : 0 < S.card) (c : Nat) :
    Usually n c (fun z : Tape₂ n m c S.card => Success₂ G P edge D S z) := by
  obtain ⟨he,ho⟩ := order_presentation h
  apply Usually.product hn (weights_often he hn (c+1))
  intro a ha
  obtain ⟨ρ,hg,hr,hw⟩ := GoodWeights.scheme ha (edge_cap he)
  have hnet := incoming he ho hp a
  have hh := root_spec hs (show S.card ≤ n by simpa using S.card_le_univ) (by decide : 0 < 2)
  let j := pipeline n S.card D 2
  have hj : D+3*units S.card 2 (root n S.card 2) ≤ j := by unfold j pipeline;omega
  have hl := hh.source_units
  have h₀ := hg [] (by simp [Valid]) (Nat.zero_le _)
  have hw₀ : Fits G (weight (ordered edge) a) (ρ []) (distanceSize n (c+5)) := hw [] (by simp [Valid]) (Nat.zero_le _)
  have hstart : Started P edge D S a := counted_all h₀ hnet hw₀ hc hd S
  have hbase := exact_rows hg hnet hw hd (j := j) (S := S) (by omega)
  apply (outcome₂ hg hnet hw hd hr hn hh (Nat.le_refl S.card) hj c).mono
  intro z hz
  have ht : Certified₂ (c := c) (σ := S.card) G P edge j S (a,z) :=
    ⟨hbase.delayed hg hw (Nat.le_refl S.card) hz.1.2,hz.2⟩
  exact ⟨hstart,ht,ht.known hp⟩

theorem launch₃ (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hc : Connected G) (hd : Diameter G D) (hs : 0 < S.card) (c : Nat) :
    Usually n c (fun z : Tape₃ n m c S.card => Success₃ G P edge D S z) := by
  obtain ⟨he,ho⟩ := order_presentation h
  apply Usually.product hn (weights_often he hn (c+1))
  intro a ha
  obtain ⟨ρ,hg,hr,hw⟩ := GoodWeights.scheme ha (edge_cap he)
  have hnet := incoming he ho hp a
  have hh := root_spec hs (show S.card ≤ n by simpa using S.card_le_univ) (by decide : 0 < 8)
  let j := pipeline n S.card D 8
  have h₀ := hg [] (by simp [Valid]) (Nat.zero_le _)
  have hw₀ : Fits G (weight (ordered edge) a) (ρ []) (distanceSize n (c+5)) := hw [] (by simp [Valid]) (Nat.zero_le _)
  have hstart : Started P edge D S a := counted_all h₀ hnet hw₀ hc hd S
  apply (outcome₃ hg hnet hw hd hr hn hh (Nat.le_refl S.card) (Nat.le_refl j) c).mono
  intro z hz
  obtain ⟨_,_,hu,hm⟩ := hh.middle_bound (Nat.le_refl S.card) hz.1.1
  have hmul := Nat.le_mul_of_pos_right (middle n S.card (root n S.card 8)) hh.pos
  have hle : D+(S ∪ roots z.1).card ≤ j := by unfold j pipeline;omega
  have hb := exact_rows hg hnet hw hd hle
  have hbase := ExactRows.enlarge (S := S) Finset.subset_union_left hg hnet hw hd hle
  have ht : Certified₃ (c := c) (σ := S.card) G P edge j S (a,z) :=
    ⟨hb.delayed hg hw hu hz.2.1.2,hbase.serial hg hnet hw (Nat.le_refl _) _,hz.2.2⟩
  exact ⟨hstart,ht,ht.known hp⟩

end RestorableShortestPaths.Distributed.Truncated

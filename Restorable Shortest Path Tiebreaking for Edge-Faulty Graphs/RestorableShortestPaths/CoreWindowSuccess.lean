import RestorableShortestPaths.CoreWindowCertificate

/-!
# Simultaneous accuracy, size and communication events

For a fixed tape the same edge weights, source sets, base rows, local
delays and queue memories enter both the protocol and the certificate.
In particular the congruence of auxiliary lookups and the final edge
decisions hold on the very same successful runs.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Local

variable {n m c σ D j : Nat} {G : Graph (Fin n)} {edge : Fin m → Arc (Fin n)}
  {P : Neighbors n} {S : Finset (Fin n)}

def Certified₂ (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (j : Nat) (S : Finset (Fin n)) (z : Tape₂ n m c σ) : Prop :=
  let L := target n c (root n σ 2)
  let net := setup P (distribute (ordered edge) z.1)
  let bits := distanceSize n (c+5)
  Delayed G (live net bits S j) net bits σ L (3*roundsLog n c) z.2.2 ∧
    Result G S 2 σ 2 edge₂ (test₂ P edge j S z)

def Certified₃ (G : Graph (Fin n)) (P : Neighbors n) (edge : Fin m → Arc (Fin n))
    (j : Nat) (S : Finset (Fin n)) (z : Tape₃ n m c σ) : Prop :=
  let r := root n σ 8
  let net := setup P (distribute (ordered edge) z.1)
  let bits := distanceSize n (c+5)
  Delayed G (live net bits (S ∪ roots z.2.1) j) net bits (middle n σ r)
    (target n c r) (3*roundsLog n c) z.2.2.2 ∧
    Serial G (live net bits S j) net bits σ (target n c (r^2)) ∧
    Result G S 3 σ 8 edge₃ (test₃ P edge j S z)

theorem certified₂ (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hd : Diameter G D) (hs : 0 < σ) (hσ : σ ≤ n) (hS : S.card ≤ σ)
    (hj : pipeline n σ D 2 ≤ j) (c : Nat) :
    Usually n c (fun z : Tape₂ n m c σ => Certified₂ G P edge j S z) := by
  obtain ⟨he,ho⟩ := order_presentation h
  apply Usually.product hn (weights_often he hn (c+1))
  intro a ha
  obtain ⟨ρ,hg,hr,hw⟩ := GoodWeights.scheme ha (edge_cap he)
  have hnet := incoming he ho hp a
  have hh := root_spec hs hσ (show 0 < 2 by decide)
  have hj' : D+3*units σ 2 (root n σ 2) ≤ j := by unfold pipeline at hj;omega
  have hl := hS.trans hh.source_units
  have ha' := exact_rows hg hnet hw hd (j := j) (S := S) (by omega)
  apply (outcome₂ hg hnet hw hd hr hn hh hS hj' c).mono
  intro z hz
  exact ⟨ha'.delayed hg hw hS hz.1.2,hz.2⟩

theorem certified₃ (h : Presentation G (List.ofFn edge)) (hp : Input G P)
    (hn : 2 ≤ n) (hd : Diameter G D) (hs : 0 < σ) (hσ : σ ≤ n) (hS : S.card ≤ σ)
    (hj : pipeline n σ D 8 ≤ j) (c : Nat) :
    Usually n c (fun z : Tape₃ n m c σ => Certified₃ G P edge j S z) := by
  obtain ⟨he,ho⟩ := order_presentation h
  apply Usually.product hn (weights_often he hn (c+1))
  intro a ha
  obtain ⟨ρ,hg,hr,hw⟩ := GoodWeights.scheme ha (edge_cap he)
  have hnet := incoming he ho hp a
  have hh := root_spec hs hσ (show 0 < 8 by decide)
  apply (outcome₃ hg hnet hw hd hr hn hh hS hj c).mono
  intro z hz
  obtain ⟨_,_,hu,hm⟩ := hh.middle_bound hS hz.1.1
  have hmul := Nat.le_mul_of_pos_right (middle n σ (root n σ 8)) hh.pos
  unfold pipeline at hj
  have hle : D+(S ∪ roots z.1).card ≤ j := by omega
  have hb := exact_rows hg hnet hw hd hle
  have hbase := ExactRows.enlarge (S := S) Finset.subset_union_left hg hnet hw hd hle
  exact ⟨hb.delayed hg hw hu hz.2.1.2,hbase.serial hg hnet hw hS _,hz.2.2⟩

def Time (n σ D c a b K rounds : Nat) : Prop :=
  ∃ z, rounds ≤ 3*D+z ∧ z^a ≤ (K*(roundsLog n c)^b*2^a)^a*n^(a-1)*σ

theorem time₂ (hn : 0 < σ) (hσ : σ ≤ n) (D c : Nat) :
    Time n σ D c 2 3 160 (total₂ n σ D c) := by
  have h := root_spec hn hσ (by decide : 0 < 2)
  refine ⟨_,(total₂_bound hn hσ D c).trans (Nat.add_le_add_right (by omega : 2*D ≤ 3*D) _),
    h.powered ?_⟩
  exact le_of_eq (by ring)

theorem time₃ (hn : 0 < σ) (hσ : σ ≤ n) (D c : Nat) :
    Time n σ D c 8 6 25000 (total₃ n σ D c) := by
  have h := root_spec hn hσ (by decide : 0 < 8)
  exact ⟨_,total₃_bound hn hσ D c,h.powered (le_of_eq (by ring))⟩

theorem allowance_setup (hn : 2 ≤ n) (c : Nat) :
    Bandwidth n (c+5) ∧ (27+2*(c+5))*n.log2 ≤ allowance n c :=
  ⟨bandwidth hn _,Nat.mul_le_mul_right _ (by omega)⟩

end RestorableShortestPaths.Distributed.Truncated

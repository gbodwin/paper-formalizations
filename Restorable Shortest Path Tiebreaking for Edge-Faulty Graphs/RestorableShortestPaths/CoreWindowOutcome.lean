import RestorableShortestPaths.CoreWindowProcess

/-!
# Joint success of the sample and queue stages

The secondary sample and the independent delays have ranges fixed by
the public source bound, not the number of roots selected by prior draws.
Every conditional success event tolerates an arbitrary fixed earlier
weight selection satisfying generation and restoration.
-/

namespace RestorableShortestPaths.Distributed.Truncated

open Sample

variable {n σ bits D j c r : Nat} {G : Graph (Fin n)}
  {w : Arc (Fin n) → Int} {ρ : Family (Fin n)}
  {net : Inputs n} {S R : Finset (Fin n)}

def middle (n σ r : Nat) := min n (3*σ*r^6)
def target (n c r : Nat) := window n r (roundsLog n c)

abbrev RootDraw (n c r : Nat) := Sample.Mask n (denom r (roundsLog n c))
abbrev Delays (n c σ r : Nat) := Shift (addresses₁ n) (delaySize σ (target n c r))
abbrev Draw₂ (n c σ r : Nat) := RootDraw n c r × Delays n c σ r
abbrev Draw₃ (n c σ r : Nat) := RootDraw n c (r^2) × Draw₂ n c (middle n σ r) r

def build₂ (net : Inputs n) (bits j : Nat) (S : Finset (Fin n))
    (t : Draw₂ n c σ r) :=
  physical₂ net bits j S (roots t.1) (target n c r) (3*roundsLog n c) t.2

def build₃ (net : Inputs n) (bits j : Nat) (S : Finset (Fin n))
    (t : Draw₃ n c σ r) :=
  physical₃ net bits j σ S (roots t.1) (roots t.2.1)
    (target n c r) (target n c (r^2)) (3*roundsLog n c) t.2.2

def Ready (G : Graph (Fin n)) (ρ : Family (Fin n)) (net : Inputs n)
    (bits j : Nat) (S : Finset (Fin n)) (t : Draw₂ n c σ r) : Prop :=
  Suitable G ρ 0 r (roundsLog n c) t.1 ∧
    Unblocked net bits j S (target n c r) (3*roundsLog n c) t.2

theorem Usually.product {α β : Type} [Fintype α] [Fintype β]
    {P : α → Prop} {Q : α × β → Prop} (hn : 2 ≤ n) (hp : Usually n (c+1) P)
    (hq : ∀ a, P a → Usually n (c+1) (fun b => Q (a,b))) :
    Usually n c Q :=
  Usually.conditional (Q := fun a b => Q (a,b)) hn hp hq

theorem ready_often (hg : Generates G 3 w ρ) (hn : Incoming G w net)
    (hw : FamilyFits G ρ w 3 bits) (hd : Diameter G D)
    (hN : 2 ≤ n) (hs : 0 < σ) (hσ : σ ≤ n) (hS : S.card ≤ σ) (hr : 0 < r)
    (hj : D+S.card ≤ j) (c : Nat) :
    Usually n (c+2) (fun t : Draw₂ n c σ r => Ready G ρ net bits j S t) := by
  have h₀ : Generated G w (ρ []) := hg [] (by simp [Valid]) (Nat.zero_le _)
  have ha := exact_rows hg hn hw hd hj
  have h₁ := (suitable_often G ρ 0 (c+8) hN hr).weaken (c' := c+3) (by omega) (by omega)
  apply Usually.product hN h₁
  intro a h
  have hL := (window_bound n hr (roundsLog_pos n c)).2.2
  exact (single_often (net := net) (bits := bits) ha h₀ hN hs hσ hS hL c).mono
    (fun _ hh => ⟨h,hh⟩)

theorem Scale.source_units {a : Nat} (h : Scale n σ a r) : σ ≤ units σ a r :=
  h.source_le _

theorem outcome₂ (hg : Generates G 3 w ρ) (hn : Incoming G w net)
    (hw : FamilyFits G ρ w 3 bits) (hd : Diameter G D) (hr : Restorable G 3 ρ)
    (hN : 2 ≤ n) (h : Scale n σ 2 r) (hS : S.card ≤ σ)
    (hj : D+3*units σ 2 r ≤ j) (c : Nat) :
    Usually n (c+1) (fun t : Draw₂ n c σ r =>
      Ready G ρ net bits j S t ∧ Result G S 2 σ 2 edge₂ (build₂ net bits j S t)) := by
  have hs := hS.trans h.source_units
  have ho := ready_often hg hn hw hd hN h.source h.subset hS h.pos (j := j) (by omega) c
  apply (ho.weaken (by omega) (by omega : c+1 ≤ c+2)).mono
  intro t ht
  exact ⟨ht,hold₂ hg hn hw hd hr h hS ht.1.1 hj ht.1.hits ht.2⟩

theorem Scale.middle_bound (h : Scale n σ 8 r)
    (hS : S.card ≤ σ) (hr : R.card*r^2 ≤ 2*n) :
    0 < middle n σ r ∧ middle n σ r ≤ n ∧ (S ∪ R).card ≤ middle n σ r ∧
      middle n σ r*r ≤ 3*units σ 8 r := by
  have hs := h.source
  have hn := h.subset
  have hh := h.pos
  obtain ⟨S',hp,rfl⟩ := h.pad hS
  refine ⟨lt_min (by omega) (by positivity),min_le_left _ _,le_min
    (by simpa using (S ∪ R).card_le_univ)
    ((Finset.card_le_card (Finset.union_subset_union_left hp)).trans (h.stage₃ hr)),?_⟩
  apply (Nat.mul_le_mul_right r (min_le_right n (3*S'.card*r^6))).trans
  change _ ≤ 3*(S'.card*r^7)
  exact le_of_eq (by ring)

theorem outcome₃ (hg : Generates G 3 w ρ) (hn : Incoming G w net)
    (hw : FamilyFits G ρ w 3 bits) (hd : Diameter G D) (hr : Restorable G 3 ρ)
    (hN : 2 ≤ n) (h : Scale n σ 8 r) (hS : S.card ≤ σ)
    (hj : D+5*units σ 8 r ≤ j) (c : Nat) :
    Usually n (c+1) (fun t : Draw₃ n c σ r =>
      Suitable G ρ 1 (r^2) (roundsLog n c) t.1 ∧
      Ready G ρ net bits j (S ∪ roots t.1) t.2 ∧
      Result G S 3 σ 8 edge₃ (build₃ net bits j S t)) := by
  have hs := (suitable_often G ρ 1 (c+8) hN (Nat.pow_pos (n := 2) h.pos)).weaken
    (c' := c+2) (by omega) (by omega)
  apply Usually.product hN hs
  intro a ha
  obtain ⟨hp,hn',hu,hm⟩ := h.middle_bound hS ha.1
  have hmul := Nat.le_mul_of_pos_right (middle n σ r) h.pos
  have ho := ready_often hg hn hw hd hN hp hn' hu h.pos (j := j) (by omega) c
  apply ho.mono
  intro t ht
  exact ⟨ha,ht,hold₃ hg hn hw hd hr h hS ha.1 ht.1.1 hj ha.hits ht.1.hits ht.2⟩

end RestorableShortestPaths.Distributed.Truncated

import BudgetConsumer
namespace DeliveryBudget
open RestorableShortestPaths Binary Distributed Truncated Blocks Local Discovery

variable {n m c σ : Nat}

def introSlot (t : Tape n (c+5)) (x y : Fin n) : Block := [send x y (t x)]

theorem intro_ok (hn : 2 ≤ n) (t : Tape n (c+5)) (x y : Fin n) :
    valid n c 1 (introSlot t x y) := by
  refine ⟨rfl,?_⟩
  intro b hb
  rw [introSlot,List.mem_singleton] at hb
  rw [setup_length hb.symm]
  have hl : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
  unfold drawSize allowance
  nlinarith

def lastSlot (v : Notices n) (x y : Fin n) : Block := [some [v x y]]

theorem last_ok (hn : 2 ≤ n) (c : Nat) (v : Notices n) (x y : Fin n) :
    valid n c 1 (lastSlot v x y) := by
  refine ⟨rfl,?_⟩
  intro b hb
  simp only [lastSlot,List.mem_singleton,Option.some.injEq] at hb
  rw [hb,List.length_singleton]
  have hl : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by simpa using hn)
  exact Nat.mul_pos (by omega) hl

def baseSlots (net : Inputs n) (c j : Nat) (S : Finset (Fin n)) (x : Fin n) : Block :=
  let bits := distanceSize n (c+5)
  (List.range j).map fun k => broadcast bits k (live net bits S k x)

theorem base_ok (hn : 2 ≤ n) (net : Inputs n) (c j : Nat) (S : Finset (Fin n)) (x : Fin n) :
    valid n c j (baseSlots net c j S x) := by
  refine ⟨by simp [baseSlots],?_⟩
  intro b hb
  obtain ⟨k,_,he⟩ := List.mem_map.mp hb
  simp only [broadcast,Option.map_eq_some_iff] at he
  obtain ⟨p,_,rfl⟩ := he
  exact (wire_short hn (Local.small hn (c+5)) p).trans (Nat.mul_le_mul_right _ (by omega))

def all₂ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (D : Nat)
    (S : Finset (Fin n)) (z : Tape₂ n m c σ) (x y : Fin n) :=
  let t := distribute (ordered edge) z.1
  let net := setup P t
  let bits := distanceSize n (c+5)
  let j := pipeline n σ D 2
  let L := target n c (root n σ 2)
  introSlot t x y ++ (baseSlots net c j S x ++ baseSlots net c j (S ∪ roots z.2.1) x) ++
    delayed P (live net bits S j) net bits σ L (roundsLog n c) z.2.2 x y ++
    lastSlot (PortExecution.outputs₂ P edge c j S z) x y

theorem all₂_ok (hn : 2 ≤ n) (hs : 0 < σ) (hsn : σ ≤ n)
    (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (D : Nat)
    (S : Finset (Fin n)) (z : Tape₂ n m c σ) (x y : Fin n) :
    valid n c (total₂ n σ D c) (all₂ P edge D S z x y) := by
  have hw := wire_limit hn (delay_small hn hs hsn
    (show target n c (root n σ 2) ≤ n+1 from min_le_right ..)) c
  unfold total₂ all₂
  dsimp only
  rw [two_mul]
  exact join (join (join (intro_ok hn ..) (join (base_ok hn ..) (base_ok hn ..)))
    (delayed_ok hn hw ..)) (last_ok hn ..)

def all₃ (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (D : Nat)
    (S : Finset (Fin n)) (z : Tape₃ n m c σ) (x y : Fin n) :=
  let t := distribute (ordered edge) z.1
  let net := setup P t
  let bits := distanceSize n (c+5)
  let j := pipeline n σ D 8
  let r := root n σ 8
  let L := target n c r
  let T := target n c (r^2)
  let U := S ∪ roots z.2.1
  introSlot t x y ++
    (baseSlots net c j S x ++ baseSlots net c j U x ++ baseSlots net c j (U ∪ roots z.2.2.1) x) ++
    delayed P (live net bits U j) net bits (middle n σ r) L (roundsLog n c) z.2.2.2 x y ++
    serial P (live net bits S j) net bits σ T x y ++
    lastSlot (PortExecution.outputs₃ P edge c j S z) x y

theorem all₃_ok (hn : 2 ≤ n) (hs : 0 < σ) (hsn : σ ≤ n)
    (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (D : Nat)
    (S : Finset (Fin n)) (z : Tape₃ n m c σ) (x y : Fin n) :
    valid n c (total₃ n σ D c) (all₃ P edge D S z x y) := by
  have h := root_spec hs hsn (show 0 < 8 by decide)
  have hm : 0 < middle n σ (root n σ 8) := lt_min (hs.trans_le hsn)
    (Nat.mul_pos (Nat.mul_pos (by decide) hs) (Nat.pow_pos h.pos))
  have hw := wire_limit hn (delay_small hn hm (min_le_left ..)
    (show target n c (root n σ 8) ≤ n+1 from min_le_right ..)) c
  have h₁ := wire_limit hn (show 1 ≤ 20*n*n from Nat.mul_pos (by omega) (by omega)) c
  unfold total₃ all₃
  dsimp only
  rw [show 3*pipeline n σ D 8 = pipeline n σ D 8 + pipeline n σ D 8 + pipeline n σ D 8 by omega]
  exact join (join (join (join (intro_ok hn ..)
    (join (join (base_ok hn ..) (base_ok hn ..)) (base_ok hn ..)))
    (delayed_ok hn hw ..)) (serial_ok hn h₁ ..)) (last_ok hn ..)

theorem packed₂ (hn : 2 ≤ n) (hs : 0 < σ) (hsn : σ ≤ n)
    (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (D : Nat)
    (S : Finset (Fin n)) (z : Tape₂ n m c σ) (x y : Fin n) :
    (all₂ P edge D S z x y).length ≤ 2*D + 160*units σ 2 (root n σ 2)*(roundsLog n c)^3 ∧
    ∀ b, some b ∈ all₂ P edge D S z x y → b.length ≤ (48+2*c)*n.log2 := by
  obtain ⟨l,h⟩ := all₂_ok hn hs hsn P edge D S z x y
  exact ⟨l.le.trans (total₂_bound hs hsn D c),h⟩

theorem packed₃ (hn : 2 ≤ n) (hs : 0 < σ) (hsn : σ ≤ n)
    (P : Neighbors n) (edge : Fin m → Arc (Fin n)) (D : Nat)
    (S : Finset (Fin n)) (z : Tape₃ n m c σ) (x y : Fin n) :
    (all₃ P edge D S z x y).length ≤ 3*D + 25000*units σ 8 (root n σ 8)*(roundsLog n c)^6 ∧
    ∀ b, some b ∈ all₃ P edge D S z x y → b.length ≤ (48+2*c)*n.log2 := by
  obtain ⟨l,h⟩ := all₃_ok hn hs hsn P edge D S z x y
  exact ⟨l.le.trans (total₃_bound hs hsn D c),h⟩

#print axioms all₂_ok
#print axioms all₃_ok
#print axioms packed₂
#print axioms packed₃
end DeliveryBudget

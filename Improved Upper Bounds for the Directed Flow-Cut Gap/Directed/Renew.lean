import Directed.Congestion

namespace Directed.Witness
open Finset
variable {V J K : Type} [Fintype V] [Fintype J] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {h D r : ℕ}
    {G : V → V → Prop} {ε M B : K} {pair : J → V × V}
    {U : Finset V} {w d : J → V → K}

def mass (U : Finset V) (w : J → V → K) := ∑ i, ∑ x ∈ U, w i x
def value (d : J → V → K) (x y : V) := ∑ j, gain (d j) x y

structure Valid (G : V → V → Prop) (pair : J → V × V) (U : Finset V) (w : J → V → K)
    (B : K) : Prop where
  nn : ∀ i x, 0 ≤ w i x
  cap : ∀ i x, x ∈ U → w i x ≤ B
  far : ∀ i, Far G (w i) (pair i).1 (pair i).2

omit [Fintype V] in
theorem distinct_cost {R : V → V → Prop} {P : J → Finset (Tile V h)}
    (hg : ∀ j, Packed R (d j) ε (P j))
    (hs : ∀ x y, R x y → value d x y ≤ M) :
    Scarce R (fun i : Σ j, ↥(P j) => d i.1) (fun i => i.2.val) M := by
  intro u x y hxy
  refine le_trans ?_ (hs x y hxy)
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro i _
  let occ := fun t : ↥(P i) => u ∈ t.val.used
  by_cases e : ∃ t, occ t
  · obtain ⟨t,ht⟩ := e
    rw [sum_eq_single t]
    · exact le_of_eq (ite_eq_left ht)
    · intro t' _ hne
      have hnot : u ∉ t'.val.used :=
        fun h => hne (Subtype.ext ((hg i).2 _ t'.property _ t.property _ h ht))
      simp [hnot]
    · simp
  · push Not at e
    have hno : ∀ t : ↥(P i), u ∉ t.val.used := e
    simp [hno,gain]

/-- Per-epoch replacement bound. Demand endpoints are always retained as
labels. The relation used in the counting step requires both ends active. -/
theorem renew (valid : Valid G pair U w B) (hd : ∀ i, Label G (w i) (d i) (pair i).1 (pair i).2)
    (hs : ∀ x y, Rel G U x y → value d x y ≤ M) (hm : 0 ≤ M)
    (he : 0 < ε) (hb : 0 ≤ B) (hsm : B + ε ≤ 1/4)
    (hh : (3:K)*h*(B+ε) ≤ 1/2) (hh0 : 0 < h) (hD : h ≤ 2^D)
    (hr : 0 < r) (hrh : r ≤ h)
    (bal : (Fintype.card V:K) * (r:K)^2 ≤ 4 * (h:K)^3) :
    ∃ w', Valid G pair U w' (4*B) ∧
      mass U w' * (h*r*ε^2) ≤ 96*B*Fintype.card V*(D+1:K)*M := by
  classical
  choose P u hpu using fun j => rebuild he hb hsm hh (valid.nn j) (valid.cap j) (hd j)
  have hg := fun j => (hpu j).1
  have hsc := distinct_cost hg hs
  have hc := congestion (R := Rel G U) (fun hx hy => compose hx hy)
    (fun i : Σ j, ↥(P j) => (hg i.1).1 _ i.2.property) he hm hsc hh0 hD hr hrh bal
  refine ⟨u,⟨fun j => (hpu j).2.2.1,fun j => (hpu j).2.2.2.1,fun j => (hpu j).2.1⟩,?_⟩
  have h1 : mass U u * ε ≤ 8*B*(Fintype.card (Σ j, ↥(P j)):K) := by
    rw [mass,sum_mul,Fintype.card_sigma,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun j _ => by simpa only [Fintype.card_coe] using (hpu j).2.2.2.2
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (h:K)*r*ε by positivity)
  have h3 := mul_le_mul_of_nonneg_left hc (show 0 ≤ (8:K)*B by positivity)
  linarith only [h2,h3]

end Directed.Witness

import VeryFaulty.TrackSize

namespace VeryFaulty.Unit
open Sum Finset

structure OracleFamily where
  V : Type
  [fv : Fintype V]
  [de : DecidableEq V]
  R : Type
  E : R → Edges V
  s : V
  t : V
  distinct : s ≠ t
  clean : ∀ r, Clean (E r)
attribute [instance] OracleFamily.fv OracleFamily.de

namespace OracleFamily
def Requires (A : OracleFamily) (β k : ℕ) :=
  ∀ (State : Type) [Fintype State] (bits : ℕ), Fintype.card State < 2^(bits+1) →
    ∀ (enc : Edges A.V → State) (dec : State → Edges A.V → Set ℕ),
      (∀ r, Approx enc dec (A.E r) A.s A.t 3 β) → k ≤ bits

def add (A : OracleFamily) (m : ℕ) : OracleFamily where
  V := A.V ⊕ Fin m
  R := A.R
  E r := join (A.E r) ∅ ∅
  s := inl A.s
  t := inl A.t
  distinct e := A.distinct (inl.inj e)
  clean r := clean_join (A.clean r) (fun _ _ h => (notMem_empty _ h).elim)

theorem extend {A : OracleFamily} {β k : ℕ} (h : A.Requires β k) (m : ℕ) :
    (A.add m).Requires β k := by
  intro State inst bits size enc dec ok
  let D : Edges (Fin m) := ∅
  let E := fun G : Edges A.V => enc (join G D ∅)
  let Q := fun s (F : Edges A.V) => dec s (fail F D)
  apply h State bits size E Q
  intro r F sub hc a
  have incl : fail F D ⊆ join (A.E r) D ∅ := fail_sub sub (empty_subset _)
  have card : (fail F D).card ≤ 3 := fail_card.trans (by simpa [D])
  have pair := ok r incl card a
  constructor
  · rintro ⟨d,p,l⟩
    refine pair.1 ⟨d,?_,l⟩
    apply walk_map p (left (Fin m))
    intro x y e
    change (inl x,inl y) ∈ join (A.E r) D ∅ \ fail F D
    simpa only [mem_sdiff,jl,fl] using e
  · intro g
    obtain ⟨d,p,l⟩ := pair.2 g
    refine ⟨d,?_,l⟩
    apply walk_map p (Sum.elim id (fun _ => A.s))
    rintro (x|x) (y|y) e <;> change (_,_) ∈ join (A.E r) D ∅ \ fail F D at e <;>
      obtain ⟨he,hf⟩ := mem_sdiff.mp e
    · exact mem_sdiff.mpr ⟨jl.mp he,mt fl.mpr hf⟩
    · exact (notMem_empty _ (jc.mp he)).elim
    · exact (jn he).elim
    · exact (notMem_empty _ (jr.mp he)).elim

theorem resize {A : OracleFamily} {β k n : ℕ} (h : A.Requires β k)
    (le : Fintype.card A.V ≤ n) :
    ∃ B : OracleFamily, Fintype.card B.V = n ∧ B.Requires β k := by
  refine ⟨A.add (n-Fintype.card A.V),?_,extend h _⟩
  change Fintype.card (A.V ⊕ Fin (n-Fintype.card A.V)) = n
  rw [Fintype.card_sum,Fintype.card_fin]
  omega

open Tracks
theorem from_tracks {S P A C : Type} [Fintype S] [Fintype P] [Fintype A] [Fintype C]
    [DecidableEq S] [DecidableEq P] [DecidableEq A] [DecidableEq C]
    {h β d e : ℕ} (T : System S P A h) (c₀ : C) (hg : 2*β < h)
    (hd : 0 < d) (he : 0 < e) (hi : Fintype.card (S × S) ≤ d)
    (hj : Fintype.card (C × P × P) ≤ e^2) :
    ∃ Z : OracleFamily, Fintype.card Z.V ≤ Fintype.card (Tracks.V S P A C h) +
      overhead d 1 h + overhead e 2 h ∧ Z.Requires β (Fintype.card (RouteId S A C)) := by
  classical
  let _ : DecidableEq (Tracks.V S P A C h) := Classical.typeDecidableEq _
  obtain ⟨F,hv,hs,hc,lower⟩ := theorem36_transfer (code T c₀ (by omega)) hg d e hd he hi hj
  exact ⟨⟨F.N,RouteId S A C → Bool,fun b => F.graph (G T c₀ b),F.s,F.t,hs,hc⟩,hv,lower⟩

set_option exponentiation.threshold 50000

theorem concrete {h β : ℕ} (hh : 100000 ≤ h) (hg : 2*β < h) :
    ∃ Z : OracleFamily, Fintype.card Z.V ≤ h^910 ∧ Z.Requires β (144*h^960) := by
  have hp : 0 < h := by omega
  obtain ⟨hi,hj⟩ := terminal_bounds hh
  let c₀ : C₀ h := ⟨0,Nat.pow_pos hp⟩
  obtain ⟨Z,sz,proof⟩ := from_tracks (Parabola.tracks 12 (h^16) h) c₀ hg
    (Nat.pow_pos hp) (Nat.pow_pos hp) hi hj
  exact ⟨Z,sz.trans (total hh),by rw [← bits h]; exact proof⟩


theorem choose_scale {n m u : ℕ} (hm : 0 < m) (hu : 4*m ≤ u) (hn : u^m ≤ n) :
    ∃ t, u ≤ t ∧ t^m ≤ n ∧ n ≤ t^(m+1) := by
  let f : ℕ → Prop := fun t => t^m ≤ n
  have ub : u ≤ n := (Nat.le_pow hm).trans hn
  let t := Nat.findGreatest f n
  have lo : u ≤ t := Nat.le_findGreatest (P := f) ub hn
  have le : f t := Nat.findGreatest_spec (P := f) ub hn
  have hi : n ≤ (t+2)^m := by
    by_cases ht : t+1 ≤ n
    · have bad : ¬ f (t+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self t) ht
      exact (Nat.le_of_not_ge bad).trans (Nat.pow_le_pow_left (by omega) _)
    exact le_trans (by omega : n ≤ t+2) (Nat.le_pow hm)
  refine ⟨t,lo,le,(hi.trans (growth t m (by omega) (by omega))).trans ?_⟩
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Theorem 3.6 with explicit polynomial exponents. No core-family
hypothesis.  At every sufficiently large n, one fixed family of n-vertex
graphs with common s,t requires at least n^(21/20) bits even with
two-sided additive error at least n^(1/1821), for three edge faults. -/
theorem theorem36 (n : ℕ) (hn : 100000^1820 ≤ n) :
    ∃ (Z : OracleFamily) (β : ℕ), Fintype.card Z.V = n ∧ n ≤ β^1821 ∧
      ∀ (State : Type) [Fintype State] (bits : ℕ), Fintype.card State < 2^(bits+1) →
        ∀ (enc : Edges Z.V → State) (dec : State → Edges Z.V → Set ℕ),
          (∀ r, Approx enc dec (Z.E r) Z.s Z.t 3 β) → n^21 ≤ bits^20 := by
  obtain ⟨t,ht,lo,hi⟩ := choose_scale (by decide) (by decide) hn
  obtain ⟨Z,sz,hz⟩ := concrete (h := t^2) (β := t) (by nlinarith) (by nlinarith)
  obtain ⟨W,card,hw⟩ := resize hz (sz.trans (show (t^2)^910 ≤ n by rw [← pow_mul]; exact lo))
  refine ⟨W,t,card,hi,?_⟩
  intro State inst bits hsize enc dec ok
  have large := hw State bits hsize enc dec ok
  calc
    _ ≤ (t^1821)^21 := Nat.pow_le_pow_left hi 21
    _ ≤ ((t^2)^960)^20 := by
      rw [← pow_mul,← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ bits^20 := Nat.pow_le_pow_left
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 144)).trans large) _

end OracleFamily
end VeryFaulty.Unit

import Ties.Sample
namespace VeryFaulty.Source.Tie
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {k f L D : ℕ} (π : Rule V)

noncomputable def runTarget (sym : Bool) (t : V) (L k : ℕ) :
    (f : ℕ) → Rel V → Finset V → (tape V L k f).Ω → Finset V
  | 0,R,S,_ => Near (π.pick R t) t 1 (BFS.support (π.pick R t) S t)
  | f+1,R,S,z =>
    let T := BFS.support (π.pick R t) S t
    let E := Near (π.pick R t) t 1 T
    let U := Near (π.pick R t) t (threshold L f) T ∪ capped z.1
    E ∪ runTarget sym t L k f (prune R t T E) U z.2

/-- The budget drops by one at each coordinate. Each target is
certified with its residual output, before including earlier rounds. -/
def AllRounds (sym : Bool) (t : V) (L k : ℕ) :
    (f : ℕ) → Rel V → Finset V → (tape V L k f).Ω → Prop
  | 0,R,S,z => Endings π R sym S t (runTarget π sym t L k 0 R S z) 0
  | f+1,R,S,z =>
    let T := BFS.support (π.pick R t) S t
    let E := Near (π.pick R t) t 1 T
    let U := Near (π.pick R t) t (threshold L f) T ∪ capped z.1
    Endings π R sym S t (runTarget π sym t L k (f+1) R S z) (f+1) ∧
      AllRounds sym t L k f (prune R t T E) U z.2

theorem head {R : Rel V} {sym : Bool} {S : Finset V} {t : V} {z : (tape V L k f).Ω}
    (h : AllRounds π sym t L k f R S z) :
    Endings π R sym S t (runTarget π sym t L k f R S z) f := by
  cases f <;> rw [AllRounds] at h
  · exact h
  · exact h.1

theorem run_correct (R : Rel V) (sym : Bool) (S : Finset V) (t : V) (f : ℕ)
    (hk : D * Fintype.card (Scenario V f) ≤ 2^k) (hk' : 0 < k)
    (hd : 0 < D) (hl : 2 ≤ L)
    (hn : L^(2^f) ≤ Fintype.card V)
    (hs : S.card * L^(2^f) ≤ 8*Fintype.card V*k) :
    Chance D f (fun z =>
      let E := runTarget π sym t L k f R S z
      E.card*L*L^(2^f) + 8*Fintype.card V*k*L ≤ 16*Fintype.card V*k*L^(2^f) ∧
        AllRounds π sym t L k f R S z) := by
  let n := Fintype.card V
  induction f generalizing R S with
  | zero =>
    apply Chance.sure
    intro z
    rw [AllRounds,runTarget]
    let T := BFS.support (π.pick R t) S t
    have pl : Plan (π.pick R t) S t T := BFS.correct (π.pick R t) S t
    constructor
    · have := pl.2.1 1
      simp only [Nat.pow_zero,pow_one] at hs
      have he := (Nat.mul_le_mul_right L (show (Near (π.pick R t) t 1 T).card ≤ S.card by omega)).trans hs
      simp only [Nat.pow_zero,pow_one]
      exact (Nat.add_le_add_right (Nat.mul_le_mul_right L he) _).trans (by apply le_of_eq; ring)
    intro s hm F hc a p
    apply unchanged π pl hm p
    have he : F = ∅ := card_eq_zero.mp (by omega)
    simp [he]
  | succ f ih =>
    let T := BFS.support (π.pick R t) S t
    have pl : Plan (π.pick R t) S t T := BFS.correct (π.pick R t) S t
    let x := L^(2^f)
    have hx : L ≤ x := Nat.le_self_pow (by positivity) L
    have hn' : x ≤ n := le_trans (Nat.pow_le_pow_right (by omega : 0 < L)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _))) hn
    have hs' : S.card*(x*x) ≤ 8*n*k := by
      unfold x n; rwa [pow_succ, pow_mul,pow_two] at hs
    have good := sample_success (suffixes (f := f+1) π R sym t T)
      (by unfold threshold; omega : 0 < threshold L f) hk hk' (Fintype.card_pos_iff.mpr ⟨t⟩)
    have hkk : D * Fintype.card (Scenario V f) ≤ 2^k := by
      apply le_trans _ hk
      simp only [Scenario,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_option]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    conv => arg 2; rw [Nat.add_comm f 1]
    change Chance D (1+f) (fun z : Draw V (threshold L f) k × (tape V L k f).Ω =>
      let E := runTarget π sym t L k (f+1) R S z
      E.card*L*L^(2^(f+1)) + 8*Fintype.card V*k*L ≤ 16*Fintype.card V*k*L^(2^(f+1)) ∧
        AllRounds π sym t L k (f+1) R S z)
    apply Chance.bind hd good
    intro z hz
    let W := capped z
    let U := Near (π.pick R t) t (threshold L f) T ∪ W
    have hw : W.card ≤ (n/(x/2)+1)*k := cap_bound z
    have hu := (card_union_le (Near (π.pick R t) t (threshold L f) T) W).trans
      (Nat.add_le_add (pl.2.1 _) hw)
    apply (ih (prune R t T (Near (π.pick R t) t 1 T)) U hkk hn'
      (next_size n S.card k x U.card (by omega) hs' hu hn')).mono
    intro w hh
    let J := runTarget π sym t L k f (prune R t T (Near (π.pick R t) t 1 T)) U w
    have hj : J.card*L*x + 8*n*k*L ≤ 16*n*k*x := hh.1
    change (Near (π.pick R t) t 1 T ∪ J).card * L * L^(2^(f+1)) + 8*n*k*L ≤ 16*n*k*L^(2^(f+1)) ∧ AllRounds π sym t L k (f+1) R S (z,w)
    have hit : ∀ i : Scenario V (f+1), threshold L f ≤ (suffixes π R sym t T i).card →
        ∃ x ∈ W, x ∈ suffixes π R sym t T i := by
      intro i hi
      obtain ⟨u,hu,h⟩ := hz i hi
      exact ⟨u,cap_sub z hu,h⟩
    refine ⟨?_,with_sample π pl sym W hit J (head π hh.2),hh.2⟩
    let B := 8*n*k
    have h₁ : (Near (π.pick R t) t 1 T).card * (x*x) ≤ B := by
      have he : (Near (π.pick R t) t 1 T).card ≤ S.card := by simpa using pl.2.1 1
      exact (Nat.mul_le_mul_right _ he).trans hs'
    rw [pow_succ,pow_mul,pow_two]
    change J.card*L*x + B*L ≤ 16*n*k*x at hj
    change _ + B*L ≤ 16*n*k*(x*x)
    let E := Near (π.pick R t) t 1 T
    calc
      _ ≤ (E.card+J.card)*L*(x*x) + B*L :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_union_le _ _))) _
      _ = J.card*L*x*x + (E.card*(x*x)*L+B*L) := by ring
      _ ≤ J.card*L*x*x + (B*L+B*L) :=
        Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ h₁) _) _
      _ = J.card*L*x*x + B*L*2 := by ring
      _ ≤ J.card*L*x*x + B*L*x := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = (J.card*L*x+B*L)*x := by ring
      _ ≤ _ := (Nat.mul_le_mul_right x hj).trans (by apply le_of_eq; ring)

end VeryFaulty.Source.Tie

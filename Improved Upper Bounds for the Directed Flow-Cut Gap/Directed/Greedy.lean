import Directed.Menu
namespace Directed.Program
open Finset Witness
variable {V J K : Type} [DecidableEq V] [Fintype V] [LinearOrder J] [Fintype J]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : V → V → Prop} {w d : J → V → K} {U : Finset V} {H : Finset (V × V)}
    {pair : J → V × V} {M B : K}


abbrev Tape := ℕ → ℕ → ℕ → Bool

def block (U : Finset V) (w d : J → V → K) (M : K) (coin : ℕ → Bool) (q : ℕ) :
    ℕ → Finset (V × V) → Finset V × Finset (V × V)
  | 0,H => (∅,H)
  | n+1,H =>
    if 2*H.card ≤ q then (∅,H) else
      match chooseLevel w d U M H (coin n) with
      | none => (∅,H)
      | some (j,t) =>
        let z := block U w d M coin q n (H \ covers H (d j) t)
        (hit U (w j) (d j) t ∪ z.1,z.2)

def sweep (U : Finset V) (w d : J → V → K) (M : K) (coin : ℕ → ℕ → Bool) :
    ℕ → Finset (V × V) → Finset V
  | 0,_ => ∅
  | l+1,H =>
    if H = ∅ then ∅ else
      let z := block U w d M (coin l) H.card H.card H
      z.1 ∪ sweep U w d M coin l z.2

def pruned (U : Finset V) (w d : J → V → K) (M : K) (coin : ℕ → ℕ → Bool) (D : ℕ) :=
  let H := univ.filter fun p : V × V => M < value d p.1 p.2
  U \ sweep U w d M coin (2*(D+1)) H

variable (valid : Valid G pair U w B)
    (hd : ∀ i, Label G (w i) (d i) (pair i).1 (pair i).2)
    (hw : 0 < mass U w) (hm : 0 < M)

include valid hd hw hm
theorem block_spec (coin : ℕ → Bool) (q : ℕ) (H : Finset (V × V))
    (hs : ∀ p ∈ H, M ≤ value d p.1 p.2) :
    ∀ n : ℕ, H.card ≤ n →
      let z := block U w d M coin q n H
      let Y := z.1
      let F := z.2
      F ⊆ H ∧ 2*F.card ≤ q ∧
      (∀ p ∈ H, Rel G (U \ Y) p.1 p.2 → p ∈ F) ∧
      (Y.card:K)*q*M ≤ 4*mass U w*H.card := by
  intro n
  induction n generalizing H with
  | zero =>
    intro hn
    simp [block,show H=∅ by simpa using hn]
  | succ n ih =>
    intro hn
    rw [block]
    by_cases he : 2*H.card ≤ q
    · simp only [he,↓reduceIte]
      exact ⟨Subset.rfl,trivial,fun _ hp _ => hp,by simp; positivity⟩
    obtain ⟨⟨j,t⟩,e,hp⟩ := choose_spec valid hd hw hm (card_pos.mp (by omega)) hs (coin n)
    simp only [he,↓reduceIte,e]
    rw [accept,decide_eq_true_eq] at hp
    let A := hit U (w j) (d j) t
    let C := covers H (d j) t
    change (A.card:K)*H.card*M < 2*mass U w*C.card at hp
    have hc : C ⊆ H := filter_subset _ _
    have hpos : 0 < C.card := by
      by_contra! e
      rw [show C.card = 0 by omega,Nat.cast_zero,mul_zero] at hp
      exact hp.not_ge (by positivity)
    have ee : (H \ C).card + C.card = H.card := by
      rw [card_sdiff_of_subset hc,Nat.sub_add_cancel (card_le_card hc)]
    let z := block U w d M coin q n (H \ C)
    let Y := z.1
    let F := z.2
    obtain ⟨hf,hq,hr,hy⟩ := ih (H \ C) (fun p h => hs p (mem_sdiff.mp h).1) (by omega)
    change (Y.card:K)*q*M ≤ 4*mass U w*(H \ C).card at hy
    change F ⊆ H ∧ 2*F.card ≤ q ∧ (∀ p ∈ H, Rel G (U \ (A ∪ Y)) p.1 p.2 → p ∈ F) ∧
      ((A ∪ Y).card:K)*q*M ≤ 4*mass U w*H.card
    refine ⟨hf.trans sdiff_subset,hq,?_,?_⟩
    · intro p ph hrel
      refine hr p (mem_sdiff.mpr ⟨ph,?_⟩)
        (hrel.mono (sdiff_subset_sdiff Subset.rfl subset_union_right))
      intro pc
      obtain ⟨_,h1,h2⟩ := mem_filter.mp pc
      have no : ∀ x ∈ U \ (A ∪ Y), ¬ Slice (w j) (d j) t x := by
        intro x hx sl
        obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
        exact hn (mem_union_left _ (show x ∈ A from mem_filter.mpr ⟨ha,sl⟩))
      rcases separate (hd j).edge hrel.2.2 h1 h2 with sl | ⟨x,hx,sl⟩
      · exact no _ hrel.1 sl
      · exact no x hx sl
    · have hq' : (q:K) ≤ 2*H.card := by exact_mod_cast le_of_not_ge he
      have ya := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg A.card)) hm.le
      have hsum : (((H \ C).card:K) + C.card) = H.card := by exact_mod_cast ee
      calc
        _ ≤ ((A.card:K)+Y.card)*q*M := by
          gcongr
          exact_mod_cast card_union_le A Y
        _ ≤ _ := by linarith only [ya,hp,hy,congrArg (fun x => 4*mass U w*x) hsum]

theorem sweep_spec (coin : ℕ → ℕ → Bool) (l : ℕ) (H : Finset (V × V)) (hn : H.card < 2^l)
    (hs : ∀ p ∈ H, M ≤ value d p.1 p.2) :
    let Y := sweep U w d M coin l H; (∀ p ∈ H, ¬Rel G (U \ Y) p.1 p.2) ∧
      (Y.card:K)*M ≤ 4*l*mass U w := by
  induction l generalizing H with
  | zero =>
    simp only [pow_zero,Nat.lt_one_iff,card_eq_zero] at hn
    simp [sweep,hn]
  | succ l ih =>
    rw [sweep]
    by_cases ez : H = ∅
    · simp [ez]; positivity
    simp only [ez,↓reduceIte]
    let z := block U w d M (coin l) H.card H.card H
    let Y := z.1
    let F := z.2
    obtain ⟨hf,hq,hr,hy⟩ := block_spec valid hd hw hm (coin l) H.card H hs H.card le_rfl
    change 2*F.card ≤ H.card at hq
    change (Y.card:K)*H.card*M ≤ 4*mass U w*H.card at hy
    rw [pow_succ] at hn
    let Z := sweep U w d M coin l F
    obtain ⟨hz,he⟩ := ih F (by omega) fun p h => hs _ (hf h)
    change (Z.card:K)*M ≤ 4*l*mass U w at he
    change (∀ p ∈ H, ¬Rel G (U \ (Y ∪ Z)) p.1 p.2) ∧ ((Y ∪ Z).card:K)*M ≤ 4*(↑(l+1:ℕ):K)*mass U w
    constructor
    · intro p ph rel
      exact hz p (hr p ph (rel.mono (sdiff_subset_sdiff Subset.rfl subset_union_left)))
        (rel.mono (sdiff_subset_sdiff Subset.rfl subset_union_right))
    · have hb : (Y.card:K)*M ≤ 4*mass U w :=
        le_of_mul_le_mul_right (by linarith only [hy]) (Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr ez)))
      rw [Nat.cast_succ]
      calc
        _ ≤ ((Y.card:K)+Z.card)*M := by gcongr; exact_mod_cast card_union_le Y Z
        _ ≤ _ := by linarith only [hb,he]

theorem pruned_spec (coin : ℕ → ℕ → Bool) {D : ℕ} (hD : Fintype.card V ≤ 2^D) :
    let A := pruned U w d M coin D; A ⊆ U ∧ ((U \ A).card:K)*M ≤ 8*(D+1:K)*mass U w ∧
      ∀ x y, Rel G A x y → value d x y ≤ M := by
  let H := univ.filter fun p : V × V => M < value d p.1 p.2
  have hn : H.card < 2^(2*(D+1)) := by
    calc
      _ ≤ Fintype.card (V × V) := card_le_univ _
      _ ≤ 2^(D+D) := by rw [Fintype.card_prod,pow_add]; gcongr
      _ < _ := pow_lt_pow_right₀ (by decide) (by omega)
  let Y := sweep U w d M coin (2*(D+1)) H
  obtain ⟨hy,hb⟩ := sweep_spec valid hd hw hm coin _ H hn (fun _ h => (mem_filter.mp h).2.le)
  refine ⟨sdiff_subset,?_,?_⟩
  · push_cast at hb
    have hl : U \ (U \ Y) ⊆ Y := by intro x; simp
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hl)) hm.le).trans
      (by linarith only [hb])
  · intro x y rel
    exact le_of_not_gt fun e => hy (x,y) (mem_filter.mpr ⟨mem_univ _,e⟩) rel
end Directed.Program

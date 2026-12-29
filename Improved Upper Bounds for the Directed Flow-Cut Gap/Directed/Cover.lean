import Directed.Draw
namespace Directed.Witness
open Finset
variable {V J K : Type} [Fintype V] [Fintype J] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : V → V → Prop} {M B : K} {pair : J → V × V}
    {U : Finset V} {w d : J → V → K}

omit [Fintype V] [DecidableEq V] in
theorem Rel.mono {A : Finset V} {x y : V} (h : Rel G U x y) (hs : U ⊆ A) :
    Rel G A x y := ⟨hs h.1,hs h.2.1,h.2.2.mono hs⟩

variable (valid : Valid G pair U w B)
    (hd : ∀ i, Label G (w i) (d i) (pair i).1 (pair i).2)
    (hw : 0 < mass U w) (hm : 0 < M)

include valid hd hw hm
private theorem halve (q : ℕ) (H : Finset (V × V))
    (hs : ∀ p ∈ H, M ≤ value d p.1 p.2) :
    ∃ Y : Finset V, ∃ F ⊆ H, 2*F.card ≤ q ∧
      (∀ p ∈ H, Rel G (U \ Y) p.1 p.2 → p ∈ F) ∧
      (Y.card:K)*q*M ≤ 4*mass U w*H.card := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases he : 2*H.card ≤ q
    · exact ⟨∅,H,Subset.rfl,he,fun _ hp _ => hp,by simp; positivity⟩
    obtain ⟨j,t,hp⟩ := pick valid hd hw hm H (card_pos.mp (by omega)) hs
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
    obtain ⟨Y,F,hf,hq,hr,hy⟩ := ih (H \ C)
      (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun e => by rw [e] at ee; omega⟩)
      (fun p h => hs p (mem_sdiff.mp h).1)
    refine ⟨A ∪ Y,F,hf.trans sdiff_subset,hq,?_,?_⟩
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

private theorem cover (l : ℕ) (H : Finset (V × V)) (hn : H.card < 2^l)
    (hs : ∀ p ∈ H, M ≤ value d p.1 p.2) :
    ∃ Y : Finset V, (∀ p ∈ H, ¬Rel G (U \ Y) p.1 p.2) ∧
      (Y.card:K)*M ≤ 4*l*mass U w := by
  induction l generalizing H with
  | zero =>
    simp only [pow_zero,Nat.lt_one_iff,card_eq_zero] at hn
    exact ⟨∅,by simp [hn]⟩
  | succ l ih =>
    by_cases ez : H = ∅
    · exact ⟨∅,by simp [ez]; positivity⟩
    obtain ⟨Y,F,hf,hq,hr,hy⟩ := halve valid hd hw hm H.card H hs
    rw [pow_succ] at hn
    obtain ⟨Z,hz,he⟩ := ih F (by omega) fun p h => hs _ (hf h)
    refine ⟨Y ∪ Z,?_,?_⟩
    · intro p ph rel
      exact hz p (hr p ph (rel.mono (sdiff_subset_sdiff Subset.rfl subset_union_left)))
        (rel.mono (sdiff_subset_sdiff Subset.rfl subset_union_right))
    · have hb : (Y.card:K)*M ≤ 4*mass U w :=
        le_of_mul_le_mul_right (by linarith only [hy]) (Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr ez)))
      rw [Nat.cast_succ]
      calc
        _ ≤ ((Y.card:K)+Z.card)*M := by gcongr; exact_mod_cast card_union_le Y Z
        _ ≤ _ := by linarith only [hb,he]

theorem prune {D : ℕ} (hD : Fintype.card V ≤ 2^D) :
    ∃ A ⊆ U, ((U \ A).card:K)*M ≤ 8*(D+1:K)*mass U w ∧
      ∀ x y, Rel G A x y → value d x y ≤ M := by
  let H := univ.filter fun p : V × V => M < value d p.1 p.2
  have hn : H.card < 2^(2*(D+1)) := by
    calc
      _ ≤ Fintype.card (V × V) := card_le_univ _
      _ ≤ 2^(D+D) := by rw [Fintype.card_prod,pow_add]; gcongr
      _ < _ := pow_lt_pow_right₀ (by decide) (by omega)
  obtain ⟨Y,hy,hb⟩ := cover valid hd hw hm _ H hn (fun _ h => (mem_filter.mp h).2.le)
  refine ⟨U \ Y,sdiff_subset,?_,?_⟩
  · push_cast at hb
    have hl : U \ (U \ Y) ⊆ Y := by intro x; simp
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hl)) hm.le).trans
      (by linarith only [hb])
  · intro x y rel
    exact le_of_not_gt fun e => hy (x,y) (mem_filter.mpr ⟨mem_univ _,e⟩) rel
end Directed.Witness

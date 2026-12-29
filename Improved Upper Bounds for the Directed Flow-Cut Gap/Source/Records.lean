import Source.Quarter
namespace Directed.Source
open Finset Witness
variable {V K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {G : V → V → Prop} {a b : V} {w d : V → K} {U : Finset V}
  {ε B : K} {h : ℕ} [DecidableEq V]

def Records (G : V → V → Prop) (U : Finset V) (a b : V) (d : V → K) (ε : K)
    (P : Finset (Tile V h)) :=
  Packed (Rel G U) d ε P ∧ ∀ i ∈ P, Origin G U a b d ε i

/-- Preserve simple path provenance and use a fixed number of points in each quarter. -/
theorem recordPack (hh0 : 0<h) (he : 0 < ε) (hb : 0 ≤ B) (hsm : B + ε ≤ 1/4)
    (hh : (4:K)*h*(B+ε) ≤ 1/2) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x ∈ U, w x ≤ B)
    (hd : Label G w d a b) :
    ∃ P : Finset (Tile V h), Records G U a b d ε P ∧
      ∀ S ⊆ U, Can G S a b → 1/4 ≤ ∑ x ∈ S ∩ used P, w x := by
  classical
  suffices ∀ n : ℕ, ∀ P : Finset (Tile V h), Records G U a b d ε P →
      (U \ used P).card ≤ n →
      ∃ Q : Finset (Tile V h), Records G U a b d ε Q ∧
        ∀ S ⊆ U, Can G S a b → 1/4 ≤ ∑ x ∈ S ∩ used Q, w x from
    this _ ∅ (by simp [Records,Packed]) le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hp hn
    by_cases done : ∀ S ⊆ U, Can G S a b → 1/4 ≤ ∑ x ∈ S ∩ used P, w x
    · exact ⟨P,hp,done⟩
    push Not at done
    obtain ⟨S,hs,hcan,hlt⟩ := done
    obtain ⟨l,hl,hsub⟩ := hcan.simple
    have hu := fun x hx => hs (hsub x hx)
    have hcost : ∑ x ∈ l.toFinset ∩ used P, w x < 1/4 := by
      have hls : l.toFinset ⊆ S := fun x hx => hsub x (List.mem_toFinset.mp hx)
      exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg
        (inter_subset_inter_right hls) (fun x _ _ => hw x)) hlt
    obtain ⟨v,k,hv,havoid,hs0,hk,hlow,_⟩ := long_subsequence (used P) he hb hsm
      (fun x hx => ⟨hw x,hc x (hu x hx)⟩) hd.lo (hd.progress hw hl.1) hl.2.1 hcost
    have hlen : 4*h < v.length := by
      have hle : 4*(h:K) ≤ k := le_of_mul_le_mul_right (hh.trans hlow) (by linarith)
      have : 4*h ≤ k := by exact_mod_cast hle
      omega
    let z := v.take (4*h)
    have hz : z.Sublist l := (List.take_sublist ..).trans hv
    have len : z.length=4*h := List.length_take_of_le hlen.le
    have hfree (x : V) (hx : x ∈ z) := havoid x ((List.take_sublist ..).subset hx)
    have hsp : Spaced d ε 0 z := take_spaced _ hs0
    have hzu : ∀ x ∈ z, x ∈ U := fun x hx => hu _ (hz.subset hx)
    obtain ⟨q,hq,origin⟩ := quarters he (by linarith) (hl.2.1.sublist hz)
      ((along hl.1 hu).2.sublist hz) hzu hsp len
    have hused := origin.choose_spec.1
    have path : Origin G U a b d ε q := ⟨l,z,hl,hu,hz,hsp,below he hlen hs0,origin⟩
    have disj : ∀ x ∈ q.used, x ∉ used P :=
      fun x hx => hfree x (List.mem_toFinset.mp (hused ▸ hx))
    have hp' : Packed (Rel G U) d ε (insert q P) := by
      constructor
      · intro i hi; rcases mem_insert.mp hi with rfl | h; exact hq; exact hp.1.1 _ h
      · intro i hi j hj x hx hy
        rcases mem_insert.mp hi with rfl | h1 <;> rcases mem_insert.mp hj with rfl | h2
        · rfl
        · exact (disj x hx (mem_biUnion.mpr ⟨_,h2,hy⟩)).elim
        · exact (disj x hy (mem_biUnion.mpr ⟨_,h1,hx⟩)).elim
        · exact hp.1.2 _ h1 _ h2 x hx hy
    have extended : Records G U a b d ε (insert q P) := by
      refine ⟨hp',fun i hi => ?_⟩
      rcases mem_insert.mp hi with rfl|h
      · exact path
      exact hp.2 _ h
    have shrink : U \ used (insert q P) ⊂ U \ used P := by
      constructor
      · exact sdiff_subset_sdiff (Subset.refl _) (biUnion_subset_biUnion_of_subset_left Tile.used
          (subset_insert _ _))
      · intro hsub'
        have hz' : z ≠ [] := by intro bad; rw [bad,List.length_nil] at len; have : 0 < h := hh0; omega
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil z hz'
        have hmem := hsub' (mem_sdiff.mpr ⟨hzu x hx,hfree x hx⟩)
        exact (mem_sdiff.mp hmem).2 (mem_biUnion.mpr
          ⟨q,mem_insert_self _ _,hused.symm ▸ List.mem_toFinset.mpr hx⟩)
    exact ih _ ((card_lt_card shrink).trans_le hn) _ extended le_rfl

theorem recordBill (hh0 : 0<h) (he : 0 < ε) (hb : 0 ≤ B) (hsm : B + ε ≤ 1/4)
    (hh : (4:K)*h*(B+ε) ≤ 1/2) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x ∈ U, w x ≤ B)
    (hd : Label G w d a b) :
    ∃ (P : Finset (Tile V h)) (w' : V → K), Records G U a b d ε P ∧
      Far G w' a b ∧ (∀ x, 0 ≤ w' x) ∧ (∀ x ∈ U, w' x ≤ 4*B) ∧
      (∑ x ∈ U, w' x) * ε ≤ 8*B*P.card := by
  obtain ⟨P,hp,hs⟩ := recordPack hh0 he hb hsm hh hw hc hd
  let u := refresh U w P
  have h0 (x) : 0 ≤ u x := by
    have := hw x
    unfold u refresh
    split_ifs <;> positivity
  refine ⟨P,u,hp,?_,h0,?_,?_⟩
  · intro S hcan
    by_cases he : S ⊆ U
    · have eq : ∑ x ∈ S, u x = 4 * ∑ x ∈ S ∩ used P, w x := by
        rw [← sum_ite_mem,mul_sum]
        exact sum_congr rfl (fun x hx => by simp [u,refresh,he hx,mul_ite])
      rw [eq]
      linarith [hs S he hcan]
    obtain ⟨x,hx,hn⟩ := not_subset.mp he
    have eq : u x = 1 := by simp [u,refresh,hn]
    exact eq.ge.trans (single_le_sum (fun i _ => h0 i) hx)
  · intro x hx
    have := hc x hx
    simp only [u,refresh,hx,↓reduceIte]
    split <;> linarith
  · have bound : (used P).card * ε ≤ (P.card:K)*2 := by
      have hsum : (↑(∑ q ∈ P, q.used.card):K) * ε ≤ (P.card:K)*2 := by
        rw [Nat.cast_sum,sum_mul]
        exact (sum_le_sum fun q hq => (hp.1.1 q hq).size).trans_eq (by simp [nsmul_eq_mul])
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) he.le).trans hsum
    have hm : ∑ x ∈ U, u x ≤ (used P).card * (4*B) := by
      calc
        _ ≤ ∑ x ∈ U, if x ∈ used P then 4*B else 0 := by
          apply sum_le_sum
          intro x hx
          have := hc x hx
          simp only [u,refresh,hx,↓reduceIte]
          split <;> linarith
        _ ≤ _ := by
          rw [sum_ite_mem U (used P) (fun _ => 4*B),sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) (by positivity)
    exact (mul_le_mul_of_nonneg_right hm he.le).trans (by
      linarith only [mul_le_mul_of_nonneg_right bound hb])
end Directed.Source

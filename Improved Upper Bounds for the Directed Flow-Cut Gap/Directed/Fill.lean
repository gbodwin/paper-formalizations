import Directed.Select
namespace Directed.Program
open Finset Witness
variable {V K : Type} [LinearOrder V] [Fintype V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : V → V → Prop} [DecidableRel G] {w d : V → K} {a b : V} {B ε : K}
    {U : Finset V} {h : ℕ}

def fill (G : V → V → Prop) [DecidableRel G] (U : Finset V) (w d : V → K)
    (a b : V) (B ε : K) : ℕ → Finset V → Finset V
  | 0, D => D
  | n+1, D =>
    match best G U (penalty w D) a b with
    | none => D
    | some l =>
      if len (penalty w D) l < 1/4 then
        let z := select d w D B ε 0 (-B) l
        fill G U w d a b B ε n (z.toFinset ∪ D)
      else D

def Paid (G : V → V → Prop) (U : Finset V) (w : V → K) (a b : V) (D : Finset V) :=
  ∀ S ⊆ U, Can G S a b → 1/4 ≤ ∑ x ∈ S ∩ D, w x

private theorem paid (hw : ∀ x, 0 ≤ w x) {D : Finset V}
    (he : ∀ l, best G U (penalty w D) a b = some l → 1/4 ≤ len (penalty w D) l) :
    Paid G U w a b D := by
  intro S hs hc
  have hp : ∀ x, 0 ≤ penalty w D x := by intro x; unfold penalty; split; exact hw _; exact le_rfl
  obtain ⟨l,h,hc'⟩ := best_min hp hs hc
  have e := (he l h).trans hc'
  simpa only [penalty,sum_ite_mem] using e

theorem fill_spec (he : 0 < ε) (hb : 0 ≤ B) (hsm : B + ε ≤ 1/4)
    (hh : (3:K)*h*(B+ε) ≤ 1/2) (hw : ∀ x, 0 ≤ w x) (hc : ∀ x ∈ U, w x ≤ B)
    (hd : Label G w d a b) (hf : Far G w a b)

    (n : ℕ) (P : Finset (Tile V h)) (hp : Packed (Rel G U) d ε P)
    (hn : (U \ used P).card ≤ n) :
    ∃ Q : Finset (Tile V h), Packed (Rel G U) d ε Q ∧ Paid G U w a b (used Q) ∧
      used Q = fill G U w d a b B ε n (used P) := by
  classical
  induction n generalizing P with
  | zero =>
    refine ⟨P,hp,?_,rfl⟩
    intro S hs hcan
    have hsub : U ⊆ used P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    rw [inter_eq_left.mpr (hs.trans hsub)]
    linarith [hf _ hcan]
  | succ n ih =>
    rw [fill]
    cases e : best G U (penalty w (used P)) a b with
    | none => exact ⟨P,hp,paid hw (by simp [e]),rfl⟩
    | some l =>
      by_cases hcost : len (penalty w (used P)) l < 1/4
      case neg =>
        exact ⟨P,hp,paid hw (by simpa [e] using le_of_not_gt hcost),by simp only [hcost,↓reduceIte]⟩
      simp only [hcost,↓reduceIte]
      obtain ⟨hl,hu⟩ := dp_path e
      let z := select d w (used P) B ε 0 (-B) l
      obtain ⟨k,hz,hfree,hsp,hk,hlow,_⟩ := select_long (used P) he hb hsm
        (fun x hx => ⟨hw x,hc x (hu x hx)⟩) hd.lo (hd.progress hw hl) hcost
      change z.length = k+1 at hk
      have hlen : 3*h ≤ z.length := by
        have hle : 3*(h:K) ≤ k := le_of_mul_le_mul_right (hh.trans hlow) (by linarith)
        have : 3*h ≤ k := by exact_mod_cast hle
        omega
      have hzu : ∀ x ∈ z, x ∈ U := fun x hx => hu _ (hz.subset hx)
      obtain ⟨q,hq,hused⟩ := extract he (by linarith) (spaced_nodup he hsp)
        ((along hl hu).2.sublist hz) hzu hsp hlen
      have disj : ∀ x ∈ q.used, x ∉ used P :=
        fun x hx => hfree x (List.mem_toFinset.mp (hused ▸ hx))
      have hp' : Packed (Rel G U) d ε (insert q P) := by
        constructor
        · intro i hi; rcases mem_insert.mp hi with rfl | h; exact hq; exact hp.1 _ h
        · intro i hi j hj x hx hy
          rcases mem_insert.mp hi with rfl | h1 <;> rcases mem_insert.mp hj with rfl | h2
          · rfl
          · exact (disj x hx (mem_biUnion.mpr ⟨_,h2,hy⟩)).elim
          · exact (disj x hy (mem_biUnion.mpr ⟨_,h1,hx⟩)).elim
          · exact hp.2 _ h1 _ h2 x hx hy
      have shrink : U \ used (insert q P) ⊂ U \ used P := by
        constructor
        · exact sdiff_subset_sdiff (Subset.refl _) (biUnion_subset_biUnion_of_subset_left Tile.used
            (subset_insert _ _))
        · intro hsub'
          have hz' : z ≠ [] := by intro e; simp [e] at hk
          obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil z hz'
          have hmem := hsub' (mem_sdiff.mpr ⟨hzu x hx,hfree x hx⟩)
          exact (mem_sdiff.mp hmem).2 (mem_biUnion.mpr
            ⟨q,mem_insert_self _ _,hused.symm ▸ List.mem_toFinset.mpr hx⟩)
      obtain ⟨Q,hq,hpaid,hres⟩ := ih _ hp' (by have := card_lt_card shrink; omega)
      refine ⟨Q,hq,hpaid,hres.trans ?_⟩
      rw [show used (insert q P) = z.toFinset ∪ used P by simp [used,hused,z]]
end Directed.Program

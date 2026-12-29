import Generate.Paper
import PolynomialVFT.Cap
noncomputable section
namespace PolynomialVFT.Generate
open SimpleGraph Finset Propagation
attribute [local instance] Classical.propDecidable

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {q : ℕ} [NeZero q]
variable {rank : V ≃ Fin (Fintype.card V)} {g : Plan} {h : I → V → ZMod q}
variable {e : I ≃ Fin g.keys}

omit [DecidableEq V] in
theorem records (a : Matches g rank h e) (x : V) :
    (row g (rank x).val).length = co (bucketSets h) {x} := by
  rw [← List.toFinset_card_of_nodup (row_sorted (valid a x)).nodup,co,count_def,
    ← card_image_of_injective _ (unique e)]
  apply congrArg Finset.card
  ext z
  simp only [List.mem_toFinset,row_exact a,mem_image,mem_filter,mem_univ,true_and,singleton_subset_iff]
  exact exists_congr fun i => and_congr_right fun _ => eq_comm

theorem sizes (a : Matches g rank h e) (d : Sym2 V) :
    let t := (table g (Fintype.card V)).toArray
    let l := getRow t (rank (ends d).1).val
    let r := getRow t (rank (ends d).2).val
    let z := intersect l r
    z.1.length = hits (bucketSets h) d ∧
    z.2 + z.1.length ≤ Oracle.scans (bucketSets h) d := by
  intro t l r z
  have hh : d.toFinset = {(ends d).1,(ends d).2} := by
    exact (congrArg (fun e : Sym2 V => e.toFinset) (label d).symm).trans (by rw [Sym2.toFinset_mk_eq])
  have hs := contacts a (ends d).1 (ends d).2
  have hc : z.1.length = hits (bucketSets h) d := by
    rw [← List.toFinset_card_of_nodup hs.2.1,hits,count_def,
      ← card_image_of_injective _ (unique e)]
    apply congrArg Finset.card
    ext b
    rw [List.mem_toFinset,hs.2.2]
    simp only [mem_image,mem_filter,mem_univ,true_and,hh,insert_subset_iff,singleton_subset_iff]
    exact exists_congr fun i => by rw [and_assoc]; exact and_congr_right fun _ => and_congr_right fun _ => eq_comm
  refine ⟨hc,?_⟩
  rw [hc,Oracle.scans]
  apply Nat.add_le_add_right
  have hl : l = row g (rank (ends d).1).val := table_at _ _ _ (rank _).isLt
  have hr : r = row g (rank (ends d).2).val := table_at _ _ _ (rank _).isLt
  unfold z
  rw [hl,hr,← records a,← records a]
  exact (common_spec _ _ _ (row_sorted (valid a _)) (row_sorted (valid a _)) le_rfl).1

theorem uniform {W k f D B : ℕ} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hk : 1 ≤ k) (hf : 1 ≤ f) (hd : Dense G f)
    (hc : Certified G w rank (cap V k) f D W B g) :
    ∃ (J : Type) (_ : Fintype J) (b : ℕ) (_ : NeZero b)
      (H : J → V → ZMod b) (idx : J ≃ Fin g.keys),
      Matches g rank H idx ∧ g.keys ≤ B ∧
      Result G ((incremental V).oracle.result (bucketSets H) G w (cap V k) (10*(2+2*D))) w k f
        (2*(2*(160*D^2*(10*(2+2*D)))*20^2)) ∧
      ∀ U : ℕ, f^(k-1)*Fintype.card V^(k+1) ≤ U^k →
        f * total G w (cap V k) D g H ≤ factor D W * B *
          target (Fintype.card V) G.edgeFinset.card (depth V) f (2*U) := by
  obtain ⟨J,fin,b,nb,H,idx,ok,_,hb,_,ho,ht⟩ := hc
  exact ⟨J,fin,b,nb,H,idx,ok,hb,cap_result hk hf hd.1 ho,fun U hu =>
    (ht _ (cap_scale hk hf hd.1 hu)).trans (Nat.mul_le_mul_left _ (cap_target _ _ _ _))⟩

end PolynomialVFT.Generate

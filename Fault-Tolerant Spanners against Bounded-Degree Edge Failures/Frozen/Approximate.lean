prelude
import RandomSpanner
namespace Rounding
open JointCover Sample Host Fabric
variable {A I V E : Type} [DecidableEq A] {xs : List A} {seeds : List I} {d : I}
  {w : A → I → Nat} {C j : Nat}

theorem scale_fall (a B k x : Nat) : fall (a*B) k x = a^k*fall B k x := by
  induction k generalizing x with
  | zero => simp [fall]
  | succ k ih => rw [fall,fall,ih,Nat.pow_succ]; ac_rfl

theorem slack_factor {B C j x : Nat} (hc : 400*j ≤ C) (hx : 11*C < 10*x) :
    2^j*(20^(15*j)*(100*C*B)^(15*j)) ≤ 20^(15*j)*(99^(15*j)*fall B (15*j) x) := by
  rw [← scale_fall]
  apply Nat.le_trans _ (floor_bound (c := 100*C*B) (by omega) (by
    rw [← Nat.mul_assoc 21 (100*C) B,← Nat.mul_assoc _ 99 B]; exact Nat.mul_le_mul_right B (by omega)))
  rw [Nat.mul_pow 21,← Nat.mul_assoc,Nat.pow_mul 20,Nat.pow_mul 21,← Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

theorem approximate_tail (nd : xs.Nodup) (hw : ∀ a ∈ xs, ∀ i ∈ seeds, w a i ≤ 1)
    (hs : 0 < seeds.length) (hc : 0 < C) (hm : 99*total xs w seeds ≤ 100*C*seeds.length)
    (hj : 400*j ≤ C) :
    count (draw d seeds xs) (fun f => 11*C < 10*value xs w f)*2^j ≤
      (draw d seeds xs).length := by
  let K := 15*j
  let M := (100*C*seeds.length)^K
  have bp : 0 < 20^K*M := Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) hc) hs))
  apply Nat.le_of_mul_le_mul_right _ bp
  rw [Nat.mul_assoc]
  apply Nat.le_trans (weighted (w := fun f =>
    20^K*(99^K*fall seeds.length K (value xs w f))) (fun f _ h => slack_factor hj h))
  have h := Nat.mul_le_mul_right (20^K*99^K) (bound (d := d) nd hw K)
  rw [moment,← mscale] at h
  apply Nat.le_trans _ (Nat.le_trans h _)
  · exact mono fun _ _ => Nat.le_of_eq (by ac_rfl)
  · apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm K)))
    rw [Nat.mul_pow 99]
    exact Nat.le_of_eq (by ac_rfl)

variable [DecidableEq E] {phys : E → V × V} {virt : A → V × V}
  {links : List A} {G pool : List E} {L : Nat} {paths : A → I → List E}

structure Fractional (virt : A → V × V) (phys : E → V × V)
    (links : List A) (G : List E) (L C : Nat) (seeds : List I) (paths : A → I → List E) : Prop where
  positive : 0 < seeds.length
  legal : ∀ a ∈ links, ∀ i ∈ seeds, Connects phys G L (virt a) (paths a i)
  simple : ∀ a ∈ links, ∀ i ∈ seeds, (paths a i).Nodup
  mean : ∀ e ∈ G, 99*total links (fun a i => mass (paths a i) (hit e)) seeds ≤ 100*C*seeds.length

theorem lemma_3_3 (sub : G ⊆ pool) (nd : links.Nodup) (hc : 0 < C) (hj : 400*j ≤ C)
    (opt : Fractional virt phys links G L C seeds paths) :
    count (draw d seeds links) (fun f => ¬ Embeds virt phys links G L (11*C/10) (pick paths f))*2^j
      ≤ pool.length*(draw d seeds links).length := by
  let w := fun e a i => mass (paths a i) (hit e)
  refine union (fails := fun e f => 11*C < 10*value links (w e) f) ?_ ?_
  · intro f hf bad
    have h := fun a ha => opt.legal a ha (f a) (valid hf a ha)
    apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨h,?_⟩
    intro e
    by_cases he : e ∈ G
    · rw [mjoin]
      have hm : 10*value links (w e) f ≤ 11*C :=
        Nat.le_of_not_gt fun h' => no ⟨e,sub he,h'⟩
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (by rw [Nat.mul_comm]; exact hm)
    · rw [no_hit]; exact Nat.zero_le _
      intro mem
      obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp mem
      exact he ((h a ha).2.2 e hp)
  · intro e he
    by_cases h : e ∈ G
    · exact approximate_tail nd (fun a ha i hi => oneHit (opt.simple a ha i hi) e)
        opt.positive hc (opt.mean e h) hj
    · refine Nat.le_trans (weighted (w := fun _ => 0) ?_) (by simp [mconst])
      intro f hf hb
      have hz : value links (w e) f = 0 := by
        rw [value, list_congr (g := fun _ => 0) (fun a ha => no_hit (fun he =>
          h ((opt.legal a ha _ (valid hf a ha)).2.2 _ he))),mconst,Nat.mul_zero]
      omega

end Rounding

namespace Rounding
open JointCover
variable {A I E : Type} [DecidableEq E]
/-- For a single physical edge, compare the mass after normalizing
each request's surviving paths with its initial flow. All requests
share denominator B before normalization. New samples use a common
denominator seeds.length. -/
theorem normalize_mean {B C : Nat} {xs : List A} {seeds : List I}
    {raw retained : A → Nat} {paths : A → I → List E} {e : E}
    (hb : 0 < B) (mean : mass xs raw ≤ C*B)
    (lost : ∀ a ∈ xs, 99*B ≤ 100*retained a)
    (norm : ∀ a ∈ xs, mass seeds (fun i => mass (paths a i) (hit e))*retained a =
      raw a*seeds.length) :
    99*total xs (fun a i => mass (paths a i) (hit e)) seeds ≤ 100*C*seeds.length := by
  apply Nat.le_of_mul_le_mul_right _ hb
  rw [Nat.mul_comm 99,Nat.mul_assoc,total,← mscale]
  apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_right (100*seeds.length) mean)
    (Nat.le_of_eq (by ac_rfl)))
  rw [← mscale]
  apply mono
  intro a ha
  apply Nat.le_trans (Nat.mul_le_mul_left _ (lost a ha))
  rw [Nat.mul_comm 100 (retained _),← Nat.mul_assoc, norm a ha]
  exact Nat.le_of_eq (by ac_rfl)
end Rounding

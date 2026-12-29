import Directed.Candidate
import Directed.Epoch
noncomputable section
namespace Directed.Adaptive
open Finset Witness
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V]
  {P : Finset (Pair V)} {U : Finset V} {w y : Weights V} {B F T ε ρ : ℝ}
  {G : V → V → Prop} [DecidableRel G] {D h r : ℕ}

omit [LinearOrder V] [DecidableRel G] in
theorem demand_bound (hd : Fintype.card V ≤ 2^D)
    (v : OK G P U w B) (hb : 0 ≤ B) (hm : B ≤ 1) : W P U w ≤ 2^(3*D) := by
  have hp : P.card ≤ 2^D*2^D := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod]; gcongr
  have hn : (Fintype.card V:ℝ) ≤ 2^D := by exact_mod_cast hd
  have hp' : (P.card:ℝ) ≤ 2^D*2^D := by exact_mod_cast hp
  calc
    _ ≤ P.card * ((Fintype.card V:ℝ)*B) := W_bound v hb
    _ ≤ (2^D*2^D)*(2^D*1) := by gcongr
    _ = _ := by rw [Nat.mul_comm,pow_mul]; ring

variable (cfg : Settings (Fintype.card V) h r D ε T ρ F)
include cfg
theorem witness (v : OK G P U w B) (hb : 0 ≤ B) (ht : B ≤ T)
    (m : Min G P U B y) (stay : W P U w ≤ ρ * W P U y)
    (pos : 0 < W P U w) :
    ∃ k ∈ range (3*D+1), W P U w < 2^k*2 ∧ (high G F P U (dist G w) k).Nonempty := by
  have h1 : 1 ≤ W P U w := by
    by_contra! small
    rw [min_zero v hb m small,mul_zero] at stay
    exact pos.not_ge stay
  have hρ := cfg.scale
  have he := cfg.eps
  have hf := cfg.fee
  have hh := cfg.hh
  have hr := cfg.hr
  obtain ⟨k,hk,le,lt⟩ := bucket h1 (demand_bound cfg.hn v hb (by linarith [cfg.small]))
  refine ⟨k,hk,lt,?_⟩
  by_contra no
  let d := dist G w
  let S := univ.filter (fun p : Pair V => Rel G U p.1 p.2)
  let E := insert 0 (S.image (Q P d))
  have he0 : (0:ℝ) ∈ E := mem_insert_self _ _
  let M := E.max' ⟨_,he0⟩
  have hM : 0 ≤ M := le_max' _ _ he0
  have hstrict : F*M < 2^k := by
    rcases mem_insert.mp (show M ∈ E from max'_mem _ _) with e | e
    · rw [e]; simp
    obtain ⟨p,hp,eq⟩ := mem_image.mp e
    rw [← eq]
    exact lt_of_not_ge fun ge => no ⟨p,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2,ge⟩⟩
  have hs : ∀ x z, Rel G U x z → value (fun j : ↥P => d j.val) x z ≤ M := by
    intro x z rel
    rw [← show Q P d (x,z) = _ from Q_eq P d (x,z)]
    have ep : (x,z) ∈ S := mem_filter.mpr ⟨mem_univ _,rel⟩
    exact le_max' E _ (mem_insert_of_mem (mem_image_of_mem (Q P d) ep))
  obtain ⟨u,vu,hu⟩ := renew v (fun j => Program.metric_label (v.nn j) (v.far j)) hs hM
    he hb (by linarith [cfg.small]) (le_trans (by gcongr) cfg.length)
    hh cfg.hd hr cfg.hrh cfg.balance
  let z : Weights V := fun j => if hj : j ∈ P then u ⟨j,hj⟩ else w j
  have ez : (fun j : ↥P => z j.val) = u := by funext j; simp [z,j.property]
  have vz : OK G P U z (4*B) := by unfold OK; rwa [ez]
  have hs' := stay.trans (mul_le_mul_of_nonneg_left (m.best _ vz) hρ.le)
  rw [W_eq P U z,ez] at hs'
  have ha := mul_le_mul_of_nonneg_right (le.trans hs') (show 0 ≤ (h:ℝ)*r*ε^2 by positivity)
  have hb' : 96*B*Fintype.card V*(D+1:ℝ)*M ≤ 96*T*Fintype.card V*(D+1:ℝ)*M := by gcongr
  have hc := mul_le_mul_of_nonneg_left (hu.trans hb') hρ.le
  have hd := congrArg (fun x => x*M) cfg.identity
  have hx := mul_lt_mul_of_pos_right hstrict (show 0 < (h:ℝ)*r*ε^2 by positivity)
  linarith only [ha,hc,hd,hx]

omit cfg in
theorem drift_at (v : OK G P U w B) (hf : 0 ≤ F) (t : Trial P w (dist G w))
    (k : ℕ) (hk : k ∈ range (3*D+1)) (lt : W P U w < 2^k*2)
    (hne : (high G F P U (dist G w) k).Nonempty) :
    let d := dist G w
    let pot := potential G F D
    let after := fun x : Step V => pot (P.erase x.1) (U \ loss U w d x) d
    t.law.mean (fun x => ((loss U w d x).card:ℝ)) ≤
      2*F*(pot P U d - t.law.mean after) := by
  intro d pot after
  let L := high G F P U d k
  have e : t.law.mean (fun x => ((gone L d x).card:ℝ)) ≤
      L.card*(pot P U d - t.law.mean after) := by
    rw [← t.law.const (pot P U d),← t.law.sub,← t.law.mul]
    exact t.law.mono (fun i => saving v hf k hk _ (t.drawn i).1)
  have ep := covered_mean t F k G U
  have ee := ep.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg P.card)) hf)
  have hL : (0:ℝ) < L.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr t.live) : (0:ℝ) < P.card)
  apply le_of_mul_le_mul_left _ hL
  exact (mul_le_mul_of_nonneg_left ((t.charge v).trans lt.le) hL.le).trans
    (by unfold L at *; linarith only [ee])
end Directed.Adaptive

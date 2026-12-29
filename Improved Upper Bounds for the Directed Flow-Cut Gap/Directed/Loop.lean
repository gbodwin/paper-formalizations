import Directed.Greedy
namespace Directed.Program
open Finset Witness
variable {V J K : Type} [LinearOrder V] [Fintype V] [LinearOrder J] [Fintype J]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : V → V → Prop} [DecidableRel G] {w d : J → V → K} {U : Finset V} {H : Finset (V × V)}
    {pair : J → V × V} {M B : K}


variable {ε T ρ F : K} {h r D : ℕ}

def table (w : J → V → K) :=
  cache (univ.sort (· ≤ ·)) fun j => cache (univ.sort (· ≤ ·)) (w j)
def view (t : Cache J (Cache V K)) (j : J) := (t.read j).read
omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem table_eq (w : J → V → K) : view (table w) = w := by funext j x; simp [view,table,cache_eq]

def one (G : V → V → Prop) [DecidableRel G] (pair : J → V × V)
    (U : Finset V) (w : J → V → K) (B ε F : K) (D : ℕ) (coin : ℕ → ℕ → Bool) :=
  let dm := table (fun j => metric G (w j) (pair j).1)
  let d := view dm
  let A := pruned U w d (mass U w / F) coin D
  let wm := table (next G pair A w d B ε)
  (A,view wm)

def loop (G : V → V → Prop) [DecidableRel G] (pair : J → V × V)
    (ε F : K) (D : ℕ) (coin : Tape) : ℕ → Finset V → (J → V → K) → K → Finset V
  | 0,U,_,_ => U
  | k+1,U,w,B =>
    if 0 < mass U w then
      let z := one G pair U w B ε F D (coin k)
      loop G pair ε F D coin k z.1 z.2 (4*B)
    else U

omit [DecidableRel G] [LinearOrder V] [Fintype V] [LinearOrder J] in
private theorem finished (valid : Valid G pair U w B) (hw : mass U w < 1) :
    ∀ i, ¬ Can G U (pair i).1 (pair i).2 := by
    intro i h
    exact hw.not_ge ((valid.far _ _ h).trans
      (single_le_sum (f := fun j => ∑ x ∈ U, w j x)
        (fun j _ => sum_nonneg (fun x _ => valid.nn j x)) (mem_univ i)))

variable (cfg : Settings (Fintype.card V) h r D ε T ρ F)
include cfg
theorem one_spec (coin : ℕ → ℕ → Bool) (valid : Valid G pair U w B) (hb : 0 ≤ B)
    (hT : B ≤ T) (hw : 0 < mass U w) :
    let z := one G pair U w B ε F D coin; let A := z.1; let u := z.2;
    A ⊆ U ∧ ((U \ A).card:K) ≤ 8*(D+1:K)*F ∧
      Valid G pair A u (4*B) ∧ ρ * mass A u ≤ mass U w := by
  have hf := cfg.fee
  have he := cfg.eps
  have hh := cfg.hh
  have hr := cfg.hr
  have hρ := cfg.scale
  let M := mass U w / F
  have hm : 0 < M := div_pos hw hf
  have hm' : M*F = mass U w := div_mul_cancel₀ _ hf.ne'
  let dm := table (fun j => metric G (w j) (pair j).1)
  let d := view dm
  have hd : ∀ j, Label G (w j) (d j) (pair j).1 (pair j).2 := by
    rw [show d = _ from table_eq _]
    exact fun j => metric_label (valid.nn j) (valid.far j)
  let A := pruned U w d M coin D
  let u := next G pair A w d B ε
  obtain ⟨ha,hc,hs⟩ := pruned_spec valid hd hw hm coin cfg.hn
  have va : Valid G pair A w B := ⟨valid.nn,fun i x hx => valid.cap i x (ha hx),valid.far⟩
  obtain ⟨vu,hu⟩ := next_spec va hd hs hm.le he hb ((add_le_add_left hT ε).trans cfg.small)
    (le_trans (by gcongr) cfg.length) hh cfg.hd hr cfg.hrh cfg.balance
  change mass A u * (h*r*ε^2) ≤ 96*B*Fintype.card V*(D+1:K)*M at hu
  change ((U \ A).card:K)*M ≤ 8*(D+1:K)*mass U w at hc
  change A ⊆ U ∧ ((U \ A).card:K) ≤ 8*(D+1:K)*F ∧ Valid G pair A (view (table u)) (4*B) ∧
    ρ * mass A (view (table u)) ≤ mass U w
  rw [table_eq]
  refine ⟨ha,?_,vu,?_⟩
  · apply le_of_mul_le_mul_right _ hm
    rw [← hm'] at hc
    linarith only [hc]
  · apply le_of_mul_le_mul_right _ (show 0 < (h:K)*r*ε^2 by positivity)
    rw [← hm',mul_assoc M F,cfg.identity]
    have hl : 96*B*Fintype.card V*(D+1:K)*M ≤ 96*T*Fintype.card V*(D+1:K)*M := by gcongr
    linarith only [mul_le_mul_of_nonneg_left (hu.trans hl) hρ.le]

theorem loop_spec (coin : Tape) (k : ℕ) (valid : Valid G pair U w B) (hb : 0 ≤ B)
    (hT : 4^k*B ≤ T) (hw : mass U w < ρ^k) :
    let A := loop G pair ε F D coin k U w B; A ⊆ U ∧ ((U \ A).card:K) ≤ k*(8*(D+1:K)*F) ∧
      ∀ i, ¬ Can G A (pair i).1 (pair i).2 := by
  induction k generalizing U B w with
  | zero =>
    rw [pow_zero] at hw
    rw [loop]
    exact ⟨Subset.rfl,by simp,finished valid hw⟩
  | succ k ih =>
    have hf := cfg.fee
    have hρ := cfg.scale
    rw [pow_succ,mul_assoc] at hT
    have h1 : B ≤ T := le_trans (by linarith) (le_trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:K) ≤ 4) (n := k))) hT)
    rw [loop]
    by_cases h : 0 < mass U w
    case neg =>
      rw [ite_eq_right h]
      exact ⟨Subset.rfl,by simp; positivity,finished valid (by linarith)⟩
    rw [ite_eq_left h]
    let z := one G pair U w B ε F D (coin k)
    let A := z.1
    let u := z.2
    obtain ⟨ha,hc,hu,he⟩ := one_spec cfg (coin k) valid hb h1 h
    have hl : ρ * mass A u < ρ^(k+1) := he.trans_lt hw
    rw [pow_succ'] at hl
    let Z := loop G pair ε F D coin k A u (4*B)
    obtain ⟨hz,hb',hx⟩ := ih hu (by positivity) hT (lt_of_mul_lt_mul_left hl hρ.le)
    change ((U \ A).card:K) ≤ 8*(D+1:K)*F at hc
    change ((A \ Z).card:K) ≤ k*(8*(D+1:K)*F) at hb'
    change Z ⊆ U ∧ ((U \ Z).card:K) ≤ (↑(k+1:ℕ):K)*(8*(D+1:K)*F) ∧ _
    have hs : U \ Z ⊆ (U \ A) ∪ (A \ Z) := by intro x; simp; tauto
    refine ⟨hz.trans ha,?_,hx⟩
    rw [Nat.cast_succ]
    calc
      _ ≤ (((U \ A).card:K)+(A \ Z).card) := by
        exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
      _ ≤ _ := by linarith only [hc,hb']
end Directed.Program

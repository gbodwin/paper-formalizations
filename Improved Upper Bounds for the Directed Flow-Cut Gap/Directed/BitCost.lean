import Directed.Decision

namespace Directed.Cost
open Program Witness Finset
variable {V J : Type} [Fintype V] [LinearOrder V] [Fintype J] [LinearOrder J]
    (G : V → V → Prop) [DecidableRel G] (pair : J → V × V)

theorem throughout_mono {ε F : ℚ} {D : ℕ} {coin : Tape} {k : ℕ}
    {f g : Finset V → (J → V → ℚ) → ℚ → Prop}
    {A : Finset V} {w : J → V → ℚ} {B : ℚ}
    (h : throughout G pair ε F D coin f k A w B)
    (he : ∀ A w B, f A w B → g A w B) :
    throughout G pair ε F D coin g k A w B := by
  induction k generalizing A w B with
  | zero => exact he _ _ _ h
  | succ k ih => exact ⟨he _ _ _ h.1,fun hp => ih (h.2 hp)⟩

def bits (n b : ℕ) := 9*scale n b+1

theorem fits {n b i x : ℕ} (h : x ≤ radix n b^i) (hi : i ≤ 9) : x < 2^bits n b := by
  rw [radix,← pow_mul] at h
  exact h.trans_lt (pow_lt_pow_right₀ (by decide) (by
    unfold bits; nlinarith [Nat.mul_le_mul_left (scale n b) hi]))

def Decisions (P b t u : ℕ) (A : Finset V) (w : J → V → ℚ) (B : ℚ) : Prop :=
  let n := Fintype.card V
  let d := view (table (fun j => metric G (w j) (pair j).1))
  let M := mass A w / ((t:ℚ)/u)
  let bound := 2^bits n b
  Grid P (radix n b^2) B ∧ (∀ i x, Grid P (radix n b^2) (w i x)) ∧
  (∀ i x, Grid P P (d i x)) ∧
  (0 < mass A w → ∀ x y : V, ∀ H : Finset (V × V), ∀ p : J × ℚ,
    ∃ a g : ℕ, mass A w * P = (a:ℚ) ∧ value d x y * P = (g:ℚ) ∧
      (M < value d x y ↔ a*u < g*t) ∧ a*u < bound ∧ g*t < bound ∧
      (accept A w d M H p ↔ (hit A (w p.1) (d p.1) p.2).card*H.card*u <
        2*t*(covers H (d p.1) p.2).card) ∧
      (hit A (w p.1) (d p.1) p.2).card*H.card*u < bound ∧
      2*t*(covers H (d p.1) p.2).card < bound)

theorem large_branch (P Q b : ℕ) (hp : 0 < P) (hq : 0 < Q) (hl : Q ≤ P) (hs : P ≤ 2^b)
    (coin : Tape) (hn : (P:ℚ)/Q ≤ Fintype.card V)
    (large : (Fintype.card V:ℚ)*(32*4^depth (Fintype.card V))^3 < ((P:ℚ)/Q)^3) :
    let n := Fintype.card V
    let m := depth n
    let L := (P:ℚ)/Q
    let S := demands G L
    let p := params n L (4^m)
    let t := tariff n m (m^2) P
    let u := units Q p.1 p.2
    let F := 96*((4:ℚ)^m*(1/L))*n*((↑(m^2:ℕ):ℚ)+1)*2^(4*m) / (p.1*p.2*(1/L)^2)
    F = (t:ℚ)/u ∧
    throughout G S.get (1/L) F (m^2) coin (Decisions G S.get P b t u)
      m univ (fun _ _ => 1/L) (1/L) := by
  intro n m L S p t u F
  have he := fee_ratio hp hq n m (m^2) p.1 p.2
  refine ⟨he,?_⟩
  have hL : 1 ≤ L := (one_le_div (by positivity : (0:ℚ) < Q)).mpr (by exact_mod_cast hl)
  have hn0 : 0 < n := Nat.cast_pos (α := ℚ) |>.mp (zero_lt_one.trans_le (hL.trans hn))
  have hS : Fintype.card (Fin S.length) ≤ n^2 := by
    rw [Fintype.card_fin]
    unfold S demands
    refine (List.length_filter_le _ _).trans ?_
    simp [n,sq,List.length_product]
  obtain ⟨h0,h1,_,_,_,r0,r1,_⟩ := params_spec (one_le_pow₀ (by norm_num)) hL hn large
  change 0 < p.1 at h0
  change 0 < p.2 at r0
  have ht : 0 < t := by unfold t tariff multiplier; positivity
  have hu : 0 < u := by unfold u units; positivity
  have htu : t ≤ radix n b^6 ∧ u ≤ radix n b^3 := scale_fee n b hs hl h1 r1
  obtain ⟨hb,h96,hnr,_⟩ := scale_bounds n b
  have hnr' : n ≤ radix n b := by omega
  apply throughout_mono G S.get (run_grid G P Q b hp hq hl hs F coin)
  intro A w B hw
  let d := view (table (fun j => metric G (w j) (S.get j).1))
  have hd : ∀ i x, Grid P P (d i x) := by
    unfold d
    rw [table_eq]
    exact fun i x => label_grid G (hw.2 i) _ _
  refine ⟨hw.1,hw.2,hd,?_⟩
  intro hpos x y H c
  obtain ⟨a,g,ea,eg,ha,hg,hi,hc⟩ := bounded_decisions (U := A) (H := H)
    hnr' (hS.trans (Nat.pow_le_pow_left hnr' 2)) (by omega) (hs.trans hb)
    hw.2 hd htu.1 htu.2 x y c
  exact ⟨a,g,ea,eg,pair_test hp ht hu ea eg,fits ha (by decide),fits hg (by decide),
    accept_test ht hu hpos c,fits hi (by decide),fits hc (by decide)⟩
end Directed.Cost

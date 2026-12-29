import Directed.Original
noncomputable section
namespace Directed.Adaptive
open Finset Witness
variable {V : Type} [Fintype V] [LinearOrder V]
  {G : V → V → Prop} [DecidableRel G] {L ρ : ℝ} {p : Law (Finset V)} {m D : ℕ}

def extra (m D : ℕ) (ρ : ℝ) :=
  3 + 2*((m:ℝ)+1)*(4^m + 2*(96*4^m*(D+1:ℝ)*ρ)*bank D)
def overhead (m D : ℕ) (ρ : ℝ) := (1+extra m D ρ)*(32*4^m)^3

theorem original_bound (hl : 1 ≤ L) (hlN : L ≤ Fintype.card V)
    (hD : Fintype.card V ≤ 2^D) (hp : 0 < ρ)
    (hρ : (Fintype.card V:ℝ)^3 < ρ^m) (run : Original G L ρ p) :
    (2*(p.mean bill+1))^2 ≤ ((Fintype.card V:ℝ)/L)^3 * (overhead m D ρ)^2 := by
  let A := (4:ℝ)^m
  let n : ℝ := Fintype.card V
  have ha : 1 ≤ A := one_le_pow₀ (by norm_num)
  have ha' := zero_lt_one.trans_le ha
  have ht : 1 ≤ 32*A := by linarith
  have hz : 3 ≤ extra m D ρ := le_add_of_nonneg_right (by unfold bank; positivity)
  have hl' := zero_lt_one.trans_le hl
  have hn' : 0 < n := hl'.trans_le hlN
  have hy : 0 ≤ p.mean bill := (p.const 0).symm.le.trans (p.mono fun _ => bill_nn _)
  by_cases small : L^3 ≤ n*(32*A)^3
  · have hn : p.mean bill ≤ n := (p.mono (g:=fun _ => n) fun i =>
      sub_le_self _ (Nat.cast_nonneg _)).trans_eq (p.const _)
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have he : 16*(32*A)^3 ≤ (overhead m D ρ)^2 := by
      unfold overhead
      rw [mul_pow _ _ 2]
      exact mul_le_mul (by nlinarith) (le_self_pow₀ (one_le_pow₀ ht) (by decide : 2 ≠ 0)) (by positivity) (by positivity)
    calc
      _ ≤ (4*n)^2*(n*(32*A)^3) := by gcongr ?_^2 * ?_; change L ≤ n at hlN; linarith
      _ = n^3*(16*(32*A)^3) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨h,hh,hhn,h3,hd,hsm,hL⟩ := dimensions ha hl hlN (lt_of_not_ge small)
  obtain ⟨r,hr,hrh,hb,hb'⟩ := balance hh hhn h3
  let T := A*(1/L)
  let F := 96*T*n*(D+1:ℝ)*ρ / (h*r*(1/L)^2)
  have hf : 0 < F := by unfold F T; positivity
  have cfg : Settings (Fintype.card V) h r D (1/L) T ρ F :=
    ⟨by positivity,hp,hf,hsm,hL,hD,hh,hhn.trans hD,hr,hrh,hb,
      div_mul_cancel₀ _ (by positivity)⟩
  have e := expected cfg run (start hl') (by positivity) (k:=m) le_rfl ((initial_mass hl).trans_lt hρ)
  have ec : p.mean bill ≤ ((m:ℝ)+1)*(n*T+2*F*bank D) := by
    apply e.trans
    unfold account allowance bill
    rw [card_univ]
    have u := mul_le_mul_of_nonneg_left (bounds (G:=G) (P:=P0 G L) (U:=univ)
      (d:=dist G (w0 L)) (F:=F) hD).2 (by positivity : 0 ≤ 2*F)
    change _ ≤ ((m:ℝ)+1)*((Fintype.card V:ℝ)*T+2*F*bank D)
    linarith only [u,show 0 ≤ (Fintype.card V:ℝ)*T by unfold T; positivity]
  have hle : (h:ℝ) ≤ L := by
    field_simp at hL
    nlinarith
  have rle : (r:ℝ) ≤ L := (Nat.cast_le.mpr hrh).trans hle
  have e1 : (h:ℝ)*r ≤ n*L := by gcongr; exact hle.trans hlN
  have e2 : n*T*(h*r) ≤ A*n*L := by
    unfold T
    field_simp
    rw [sq]; gcongr
  have e3 : F*(h*r) = 96*A*(D+1:ℝ)*ρ*n*L := by unfold F T; field_simp
  refine algebra hn'.le hl' (by positivity) (by positivity) (by positivity) (by linarith : 0 ≤ extra m D ρ) ht hd hb' ?_
  calc
    _ ≤ 2*(((m:ℝ)+1)*(n*T+2*F*bank D)+1)*(h*r) := by gcongr
    _ = 2*((m:ℝ)+1)*(n*T*(h*r)+2*(F*(h*r))*bank D)+2*(h*r) := by ring
    _ ≤ 2*((m:ℝ)+1)*(A*n*L+2*(96*A*(D+1:ℝ)*ρ*n*L)*bank D)+3*(n*L) := by
      rw [e3]
      gcongr
      norm_num
    _ = _ := by unfold extra A n; ring
end Directed.Adaptive

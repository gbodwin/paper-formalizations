import DistanceTips
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Filter Fintype
variable {k : ℕ} {α c : ℝ} {u : ℕ → ℕ}
theorem intro2 (hk : 0<k) (hα : α < exponent (k+1))
    (pc : 0≤c) (hc : c < 2/(k:ℝ)^power (k+1))
    (hs : Source.Slow (fun n => u n)) (hu : Tendsto u atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ,
      f (u n) ≤ (u n:ℝ) + c*(u n:ℝ)^power (k+1) → Hard n f ((n:ℝ)^α) := by
  obtain ⟨h,hh,he⟩ := scale_choice hα
  have hc0 : 0 < Hierarchy.cost (3*h+6) k := by
    have e : 1 < 2^(k+1) := one_lt_pow₀ (by decide) (by omega)
    unfold Hierarchy.cost; exact Nat.mul_pos (by omega) (by omega)
  have he' : α*Hierarchy.cost (3*h+6) k < demand (3*h) k := by
    rw [show Hierarchy.cost (3*h+6) k = 3*Hierarchy.cost h k by unfold Hierarchy.cost; ring,
      show demand (3*h) k = 3*demand h k by unfold demand; ring]
    push_cast; linarith
  obtain ⟨η,hη,hround⟩ := spaceTips hc0 (by unfold demand; positivity)
    (show 0 < capacity (3*h) k by unfold capacity;omega) he'
  have g : c<2/(((1:ℕ):ℝ)*k)^power (k+1) := by simpa using hc
  filter_upwards [hround,hu.eventually (selectDistance (by decide) hk pc g),
    roomTips hs hη 0] with n hn v z
  obtain ⟨l,t,hl,b1,b2,jj,p⟩ := v
  have b3 : (l:ℝ) ≤ u n := by exact_mod_cast b1
  have b4 : (t:ℝ) ≤ u n := by exact_mod_cast b2
  have b5 : 0≤(u n:ℝ) := by positivity
  obtain ⟨m,hq,hv,hg⟩ := hn
  intro f hf
  have hm := hg (4*l+4) (by push_cast;linarith)
  obtain ⟨X,V,cx,cv,q,s,j,b,u⟩ := uniqueFamily hl hm
  obtain ⟨a,_,_,B,_,rfl,split,_⟩ := s
  have mp : 0<m := lt_of_lt_of_le (by positivity) hm
  have : Nonempty V := card_pos_iff.mp (lt_of_lt_of_le
    (by rw [j];positivity) (card_le_of_injective _ a.injective))
  apply lower (tips B t) (tipsSplit B split t)
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ b).trans (hv _ (by linarith))
  · exact hq.trans (by exact_mod_cast u)
  rw [← jj,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact hf.trans_lt (by linarith)

open Hierarchy.High Hierarchy.Upper
theorem intro5 (hg : 0 < γ) (gc : Conjecture γ) (hk : 0<k)
    (hα : α < 1+1/(den γ k:ℝ)) (pc : 0≤c) (hc : c < 2/((γ:ℝ)*k)^power (k+1))
    (hs : Source.Slow (fun n => u n)) (hu : Tendsto u atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ,
      f (u n) ≤ (u n:ℝ) + c*(u n:ℝ)^power (k+1) →
      ∀ s, High.Oracle (Fin n) γ f s → (n:ℝ)^α ≤ s := by
  obtain ⟨h,hh,hb⟩ := dimension hg hα
  obtain ⟨N,hN⟩ := eventually_atTop.mp (family53 hg gc h k)
  have ha : 0 < budgetExp γ h k := by unfold budgetExp;omega
  obtain ⟨η,hη,E⟩ := spaceTips (show 0<envelope γ h k from High.cost_pos _ _ _)
    (show 0 < High.demand γ h k by unfold High.demand; positivity) ha hb
  filter_upwards [E,(power_growth hη).eventually (eventually_ge_atTop ((N:ℝ)+1)),
    hu.eventually (selectDistance hg hk pc hc), roomTips hs hη γ] with n e a v z
  obtain ⟨m,large,cap,sm⟩ := e
  have hm := (Nat.le_self_pow ha.ne' (N+1)).trans (sm (N+1) (by push_cast;exact a))
  obtain ⟨l,t,hl,b1,b2,jj,p⟩ := v
  have b3 : (l:ℝ) ≤ u n := by exact_mod_cast b1
  have b4 : (t:ℝ) ≤ u n := by exact_mod_cast b2
  have b5 : 0≤(u n:ℝ) := by positivity
  have b6 : 0≤(γ:ℝ) := by positivity
  intro f hf s O
  obtain ⟨_,_,_,q,w,_,h1,h2⟩ := hN m (by omega) l hl (sm (4*l+4+γ) (by push_cast;linarith))
  have h3 : f (t+dist l γ k)<((t+dist l γ k+2*(2*l-1)^k:ℕ):ℝ) := by
    rw [← jj,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact hf.trans_lt (by linarith)
  exact large.trans (by exact_mod_cast h2.trans (outputTips w
    ((Nat.mul_le_mul_right _ h1).trans (cap t (by linarith))) O h3))

end Tower
end

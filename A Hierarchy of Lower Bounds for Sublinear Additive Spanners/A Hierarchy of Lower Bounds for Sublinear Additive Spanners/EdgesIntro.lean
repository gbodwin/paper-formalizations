import SparseIntro
import Uniform27
set_option autoImplicit false
open Hierarchy Modular21 Periodic61 Unequal Terminal
open scoped Classical
noncomputable section
namespace Tower
variable {l t γ r d h D : ℕ} {V X Y : Type} (F J : Alphabet l)
  (P : Unequal.Ports F J V)

open Filter Fintype
variable {k : ℕ} {α c : ℝ} {u : ℕ → ℕ}
theorem introGraph (hk : 0<k) (hα : α < exponent (k+1))
    (pc : 0≤c) (hc : c < 2/(k:ℝ)^power (k+1))
    (hs : Source.Slow (fun n => u n)) (hu : Tendsto u atTop atTop) :
    ∀ᶠ n : ℕ in atTop, Witness n (u n) ⌈(n:ℝ)^α⌉₊
      ((u n:ℝ)+c*(u n:ℝ)^power (k+1)) := by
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
  have hm := hg (4*l+4) (by push_cast;linarith)
  obtain ⟨X,V,cx,cv,q,s,j,b,u1⟩ := uniqueFamily hl hm
  obtain ⟨a,_,_,B,_,rfl,split,_⟩ := s
  have mp : 0<m := lt_of_lt_of_le (by positivity) hm
  have : Nonempty V := card_pos_iff.mp (lt_of_lt_of_le
    (by rw [j];positivity) (card_le_of_injective _ a.injective))
  generalize he : (u n:ℝ)+c*(u n:ℝ)^power (k+1)=cut
  rw [jj]
  apply sparseIntro (tips B t) (tipsSplit B split t)
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ b).trans (hv _ (by linarith))
  · exact Nat.ceil_le.mpr (hq.trans (by exact_mod_cast u1))
  rw [← jj,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith


theorem witnessSize {n d q : ℕ} {cut : ℝ} (h : Witness n d q cut) (strict : (d:ℝ)<cut) :
    ∃ G : SimpleGraph (Fin n), q≤G.edgeFinset.card ∧ G.edgeFinset.card≤q*d ∧
      ∀ H : SimpleGraph (Fin n), H≤G → H.edgeFinset.card<q →
        ∃ x y, G.Reachable x y ∧ G.dist x y=d ∧ (H.Reachable x y → cut≤H.dist x y) := by
  obtain ⟨G,b,v⟩ := h
  have hard (H : SimpleGraph (Fin n)) (sub : H≤G.simple) (small : H.edgeFinset.card<q) :
      ∃ x y, G.simple.Reachable x y ∧ G.simple.dist x y=d ∧ (H.Reachable x y → cut≤H.dist x y) := by
    obtain ⟨E,e,f⟩ := edge_rep H
    obtain ⟨x,y,j,k⟩ := v E (by rw [f];exact fun _ _ u => sub u) (e.trans_lt small)
    obtain ⟨z,t⟩ := shortest_iff.mp j
    refine ⟨x,y,z,t,fun r => k _ ?_⟩
    rw [f]
    obtain ⟨p,g⟩ := r.exists_walk_length_eq_dist
    rw [← g];exact fromMathlib p
  refine ⟨G.simple,?_,b,hard⟩
  by_contra! t
  obtain ⟨_,_,a,e,k⟩ := hard G.simple le_rfl t
  exact strict.not_ge (by simpa only [e] using k a)

end Tower
end

prelude
import Conditioning
namespace LocalGraph
open JointCover Rounding Lottery
variable {U F I : Type} [DecidableEq F] [DecidableEq U] {n b k L C N : Nat}
  {G : List F} {phys : F → U × U} {v : V n → U} {S : List I}
  {paths : State n → E n → I → List F}

def Menus (phys : F → U × U) (v : V n → U) (G : List F) (W L C : Nat)
    (S : List I) (paths : State n → E n → I → List F) :=
  ∀ f, Fits f W → Fractional (Pad.via v id) phys (graph f) G L C S (paths f)

omit [DecidableEq U] in
theorem menus_exist (host : Host phys v G (width b k) L C) (hs : 0 < S.length) :
    ∃ paths, Menus phys v G (width b k) L C S paths := by
  classical
  have h (f : State n) : ∃ r, Fits f (width b k) →
      Fractional (Pad.via v id) phys (graph f) G L C S r := by
    by_cases hf : Fits f (width b k)
    · obtain ⟨r,hr,_⟩ := (fractional_supply hs).mp (embed host hf)
      exact ⟨r,fun _ => hr.fractional⟩
    · exact ⟨fun _ _ => [],fun he => False.elim (hf he)⟩
  exact ⟨_,fun f => Classical.choose_spec (h f)⟩

def conditional (G : List F) (S : List I) (d : I)
    (paths : State n → E n → I → List F) (f : State n) :=
  (padded (n*n) d S (graph f)).map fun t => union G f (pick (paths f) t)

theorem two_stage (w : Window n b k) (hn : n ≤ N) (hk : 8*(N.log2+1)+2 ≤ k)
    (nd : G.Nodup) (inj : ∀ x y, v x = v y → x = y) (hg : G.length ≤ N*N)
    (hc : cap N ≤ C) (hs : 0 < S.length) (d : I)
    (hm : Menus phys v G (width b k) L C S paths) :
    let law := (samples n b).flatMap (conditional G S d paths)
    0 < law.length ∧ Sample.count law (fun H =>
      ¬ Quality phys v G H (width b k) L (11*C/10))*N^6 ≤ law.length*2 := by
  have hp : 0 < N := by have := w.low; omega
  have cp : 0 < C := Nat.lt_of_lt_of_le (by unfold cap bits; omega) hc
  apply two_events (global_bound w hn hk) _ (Nat.pow_pos (n := n*n) hs)
  · intro f h
    have opt := hm f (fits h)
    have hr := lemma_3_3 (pool := G) (d := d) (fun _ ha => ha) (simple f) cp
      (show 400*bits N ≤ C from hc) opt
    have hpre : safe (draw d S (graph f))
        (fun t => Mapped phys v G f L (11*C/10) (pick (paths f) t)) (N^6) := by
      refine ⟨by rw [length_draw]; exact Nat.pow_pos hs,?_⟩
      apply Nat.le_of_mul_le_mul_right (c := N*N) _ (Nat.mul_pos hp hp)
      rw [Nat.mul_assoc,Nat.mul_comm (draw _ _ _).length,← Nat.pow_two,← Nat.pow_add]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (power N)))
      exact Nat.le_trans hr (Nat.mul_le_mul_right _ (by rw [Nat.pow_two]; exact hg))
    exact (preserve hs hpre).map (fun _ he => quality w h nd inj he)
  · intro f
    rw [conditional,List.length_map,padded_size]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (inventory n))
end LocalGraph

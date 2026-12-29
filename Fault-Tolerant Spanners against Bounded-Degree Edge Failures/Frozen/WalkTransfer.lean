prelude
import Extension
namespace WalkMix
open LocalGraph JointCover Rounding Lottery
variable {U F I : Type} [DecidableEq F] [DecidableEq U] {n b k m u W t q Q L C N : Nat}
  {G : List F} {phys : F → U × U} {v : V n → U} {S : List I}
  {paths : State n → E n → I → List F} {law : List (State n)}

def Certificate (W t Q : Nat) (f : State n) :=
  ∃ d B, Regular f d W ∧ Scale f B ∧ Enough f B t Q

theorem spectral (hn : 0 < n) (ht : 2*n^4 ≤ q^t)
    (h : safe law (fun f => ∃ d B, Regular f d W ∧ Scale f B ∧ Contracts f B q) (N^6)) :
    safe law (fun f => Certificate W t 32 f ∧ RoutesAll f W t 32) (N^6) := by
  rw [← List.map_id (l := law)]
  apply h.map
  rintro f ⟨d,B,r,s,hc⟩
  exact ⟨⟨d,B,r,s,many (reach_all r s hc ht)⟩,multi hn r s hc ht⟩

theorem sparse_law (w : Range n b u k m) (hn : n ≤ N) (hk : 8*(N.log2+1)+2 ≤ k)
    (lo : 41*u ≤ W) (hi : W ≤ 64*u) :
    safe (samples n b) (Certificate W 3 34461) (N^6) := by
  rw [← List.map_id (l := samples n b)]
  apply (global_bound w hn hk).map
  intro f h
  obtain ⟨B,s⟩ := scale_exists h.reg
  exact ⟨4*u,B,⟨h.reg.pos,h.reg.low,fun x => Nat.le_trans (h.reg.high x) lo,
    by omega⟩,s,adequate w h s⟩

theorem transfer (hn : 0 < n) (h : safe law (Certificate W t Q) (N^6))
    (nd : G.Nodup) (inj : ∀ x y, v x = v y → x = y)
    (host : Host phys v G W L C) :
    (∃ out, Algorithm phys v G W L C out) ∧
    ∀ out, Algorithm phys v G W L C out →
      safe (law.map out) (fun H => Quality phys v G H W L C t Q) (N^6) := by
  refine ⟨possible host,?_⟩
  intro out ho
  apply h.map
  rintro f ⟨_,_,r,s,a⟩
  obtain ⟨p,hp,eq⟩ := ho f (fits r)
  rw [eq]
  exact quality hn r s a nd inj hp

theorem theorem_5_4 (w : Range n b u k m) (hn : n ≤ N) (hk : 8*(N.log2+1)+2 ≤ k)
    (lo : 41*u ≤ W) (hi : W ≤ 64*u)
    (nd : G.Nodup) (inj : ∀ x y, v x = v y → x = y)
    (host : Host phys v G W L C) :
    (∃ out, Algorithm phys v G W L C out) ∧
    ∀ out, Algorithm phys v G W L C out →
      safe ((samples n b).map out) (fun H => Quality phys v G H W L C 3 34461) (N^6) :=
  transfer (by have := w.low; omega) (sparse_law w hn hk lo hi) nd inj host

omit [DecidableEq U] in
theorem menus_exist (host : Host phys v G W L C) (hs : 0 < S.length) :
    ∃ paths, Menus phys v G W L C S paths := by
  classical
  have h (f : State n) : ∃ r, Fits f W →
      Fractional (Pad.via v id) phys (graph f) G L C S r := by
    by_cases hf : Fits f W
    · obtain ⟨r,hr,_⟩ := (fractional_supply hs).mp (embed host hf)
      exact ⟨r,fun _ => hr.fractional⟩
    · exact ⟨fun _ _ => [],fun he => False.elim (hf he)⟩
  exact ⟨_,fun f => Classical.choose_spec (h f)⟩

theorem two_stage (hn : 0 < n) (hp : 0 < N)
    (hgood : safe (samples n b) (Certificate W t Q) (N^6))
    (nd : G.Nodup) (inj : ∀ x y, v x = v y → x = y) (hg : G.length ≤ N*N)
    (hc : cap N ≤ C) (hs : 0 < S.length) (d : I)
    (hm : Menus phys v G W L C S paths) :
    let law := (samples n b).flatMap (conditional G S d paths)
    0 < law.length ∧ Sample.count law (fun H =>
      ¬ Quality phys v G H W L (11*C/10) t Q)*N^6 ≤ law.length*2 := by
  have cp : 0 < C := Nat.lt_of_lt_of_le (by unfold cap bits; omega) hc
  apply two_events hgood _ (Nat.pow_pos (n := n*n) hs)
  · rintro f ⟨_,_,r,s,a⟩
    have opt := hm f (fits r)
    have hr := lemma_3_3 (pool := G) (d := d) (fun _ ha => ha) (simple f) cp
      (show 400*bits N ≤ C from hc) opt
    have hpre : safe (draw d S (graph f))
        (fun t => Mapped phys v G f L (11*C/10) (pick (paths f) t)) (N^6) := by
      refine ⟨by rw [length_draw]; exact Nat.pow_pos hs,?_⟩
      apply Nat.le_of_mul_le_mul_right (c := N*N) _ (Nat.mul_pos hp hp)
      rw [Nat.mul_assoc,Nat.mul_comm (draw _ _ _).length,← Nat.pow_two,← Nat.pow_add]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (power N)))
      exact Nat.le_trans hr (Nat.mul_le_mul_right _ (by rw [Nat.pow_two]; exact hg))
    exact (preserve hs hpre).map (fun _ he => quality hn r s a nd inj he)
  · intro f
    rw [conditional,List.length_map,padded_size]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (inventory n))
end WalkMix

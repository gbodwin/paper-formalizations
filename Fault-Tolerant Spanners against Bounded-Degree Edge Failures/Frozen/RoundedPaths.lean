prelude
import ProductLaw
namespace Rounding
open JointCover Sample Host Fabric
variable {A V E I : Type} {phys : E → V × V} {virt : A → V × V}
  {links : List A} {G pool : List E} {seeds : List I} {d : I} {C L j : Nat}
  {paths : A → I → List E}

theorem union {X Y : Type} {xs : List X} {ys : List Y}
    {bad : X → Prop} {fails : Y → X → Prop} {N : Nat}
    (cause : ∀ x ∈ xs, bad x → ∃ y ∈ ys, fails y x)
    (bound : ∀ y ∈ ys, count xs (fails y)*N ≤ xs.length) :
    count xs bad*N ≤ ys.length*xs.length := by
  apply Nat.le_trans (weighted (w := fun x => mass ys (fun y => Sample.bit (fails y x))*N) ?_)
  · rw [mscale,swapMass xs ys (fun x y => Sample.bit (fails y x)),← mscale,← mconst]
    exact mono bound
  · intro x hx h
    obtain ⟨y,hy,hf⟩ := cause x hx h
    have hs := summand hy (fun y => Sample.bit (fails y x))
    rw [Sample.yes hf] at hs
    exact Nat.le_mul_of_pos_left _ hs

variable [DecidableEq E]

structure Options (virt : A → V × V) (phys : E → V × V)
    (links : List A) (G : List E) (L C : Nat) (seeds : List I) (paths : A → I → List E) : Prop where
  positive : 0 < seeds.length
  legal : ∀ a ∈ links, ∀ i ∈ seeds, Connects phys G L (virt a) (paths a i)
  simple : ∀ a ∈ links, ∀ i ∈ seeds, (paths a i).Nodup
  mean : ∀ e ∈ G, total links (fun a i => mass (paths a i) (hit e)) seeds ≤ C*seeds.length

def pick (paths : A → I → List E) (f : A → I) (a : A) := paths a (f a)

variable [DecidableEq A]
theorem rounded (sub : G ⊆ pool) (nd : links.Nodup) (hc : 0 < C) (hj : 400*j ≤ C)
    (opt : Options virt phys links G L C seeds paths) :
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
    · exact tail nd (fun a ha i hi => oneHit (opt.simple a ha i hi) e)
        opt.positive hc (opt.mean e h) hj
    · refine Nat.le_trans (weighted (w := fun _ => 0) ?_) (by simp [mconst])
      intro f hf hb
      have hz : value links (w e) f = 0 := by
        rw [value, list_congr (g := fun _ => 0) (fun a ha => no_hit (fun he =>
          h ((opt.legal a ha _ (valid hf a ha)).2.2 _ he))),mconst,Nat.mul_zero]
      omega

theorem consequence {good : (A → I) → Prop} (sub : G ⊆ pool) (nd : links.Nodup) (hc : 0 < C) (hj : 400*j ≤ C)
    (opt : Options virt phys links G L C seeds paths)
    (ok : ∀ f, Embeds virt phys links G L (11*C/10) (pick paths f) → good f) :
    count (draw d seeds links) (fun f => ¬ good f)*2^j ≤ pool.length*(draw d seeds links).length := by
  apply Nat.le_trans _ (rounded sub nd hc hj opt)
  conv => rhs; rw [count,← mscale]
  apply weighted
  intro f _ h
  simp [show ¬ Embeds virt phys links G L (11*C/10) (pick paths f) from fun he => h (ok _ he)]
end Rounding

import LowDegree
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}

variable {l : List P}

theorem sumSub (n : l.Nodup) (m : l ⊆ ps) (f : P → Nat) :
    total l f ≤ total ps f := by
  induction l generalizing ps with
  | nil => simp
  | cons a l ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp n
    obtain ⟨u,v,e⟩ := List.append_of_mem (m (List.mem_cons_self ..))
    subst ps
    have fit : l ⊆ u++v := by
      intro z p
      have b := m (List.mem_cons_of_mem a p)
      have ne : z ≠ a := fun h => na (h ▸ p)
      simpa [ne] using b
    have h := ih nd fit
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at h ⊢
    omega

theorem coverCost (n : l.Nodup) (m : l ⊆ ps) (G U W : P → Prop)
    (f : ∀ t ∈ l, ¬ U t → ¬ W t → G t) :
    l.length ≤ count ps G + count ps U + count ps W := by
  have z := sumSub n m (fun t => flag (G t)+flag (U t)+flag (W t))
  conv at z => rhs; rw [add,add,flags,flags,flags]
  apply Nat.le_trans _ z
  rw [← Nat.mul_one l.length,← Dye.const]
  apply mon; intro t w
  by_cases a : U t
  · simp [flag,a]; omega
  by_cases b : W t
  · simp [flag,b]
  simp [flag,f _ w a b,a,b]

theorem oneCost (n : l.Nodup) (m : l ⊆ ps) (G U : P → Prop)
    (f : ∀ t ∈ l, ¬ U t → G t) : l.length ≤ count ps G + count ps U := by
  have z := coverCost n m G U (fun _ => False) (fun t p h _ => f t p h)
  have w : count ps (fun _ => False) = 0 := by
    rw [← flags]; exact Trace.zeroSum (fun _ _ => by simp [flag])
  simpa [w] using z

theorem bridgeGood (o : Strict A) (qa : A q a) (at' : A a t)
    (mq : inc s q x) (ma : inc s a x) (mt : inc s t x)
    (f : ¬bad F x q t) (g : ¬bad F x a t) : good F x q a t :=
  ⟨qa,at',⟨mq,ma⟩,⟨mq,mt⟩,
    Classical.byContradiction fun e => f ⟨o.trans _ _ _ qa at',⟨mq,mt⟩,e⟩,
    Classical.byContradiction fun e => g ⟨at',⟨ma,mt⟩,e⟩⟩

theorem lowInfo (m : t ∈ low F ps x d) :
    t ∈ ps ∧ inc s t x ∧ count ps (bad F x t)<d ∧ count ps (fun a => bad F x a t)<d := by
  obtain ⟨n,h⟩ := sel.mp m
  unfold toll at h
  exact ⟨(sel.mp n).1,(sel.mp n).2,by omega,by omega⟩

theorem exitCost (o : Strict A) (qa : A q t) (mq : q ∈ low F ps x d)
    (mt : t ∈ low F ps x d) (n : l.Nodup) (fit : l ⊆ low F ps x d)
    (later : ∀ r ∈ l, A t r) (G : P → Prop) (f : ∀ r ∈ l, good F x q t r → G r) :
    l.length < count ps G + 2*d := by
  obtain ⟨_,a,b,_⟩ := lowInfo mq
  obtain ⟨_,c,e,_⟩ := lowInfo mt
  have z := coverCost n (show l ⊆ ps from fun _ m => (lowInfo (fit m)).1) G
    (bad F x q) (bad F x t) (fun r m u v =>
      f _ m (bridgeGood o qa (later _ m) a c (lowInfo (fit m)).2.1 u v))
  omega

end Bridge.Clean.Time.Nest.Scale

import ShortcutComm.Upper

/-! A uniform public choice after a deterministic prefix can equivalently
be made by drawing a single finite public seed before the inputs arrive.
At each binary node prepare independent seeds for its two children. -/

namespace ShortcutComm
open Chance Protocol
noncomputable section

theorem Public.realize {A B Y Ω H : Type}
    (space : Y → Finset Ω) (hspace : ∀ y, (space y).Nonempty)
    (post : Y → Ω → Protocol A B H) (pre : Protocol A B Y) :
    ∃ (S : Type) (s : Finset S), s.Nonempty ∧ ∃ q : S → Protocol A B H, ∀ a b,
      (∀ i ∈ s, ∃ ω ∈ space (pre.out a b),
        (q i).out a b = (pre.bind fun y => post y ω).out a b ∧
        (q i).cost a b = (pre.bind fun y => post y ω).cost a b) ∧
      (∀ (R : H → Prop) (x d : ℕ),
        Bound (space (pre.out a b)) (fun ω => R ((pre.bind fun y => post y ω).out a b)) x d →
        Bound s (fun i => R ((q i).out a b)) x d) := by
  induction pre with
  | done y =>
    exact ⟨Ω,space y,hspace y,post y,fun _ _ =>
      ⟨fun i hi => ⟨i,hi,rfl,rfl⟩,fun _ _ _ h => h⟩⟩
  | alice bit next ih =>
    obtain ⟨S,u,hu,q,hq⟩ := ih false
    obtain ⟨T,v,hv,r,hr⟩ := ih true
    refine ⟨S × T,u ×ˢ v,hu.product hv,fun i =>
      .alice bit fun x => if x then r i.2 else q i.1,?_⟩
    intro a b
    cases hb : bit a
    · simp only [Protocol.bind,Protocol.cost,Protocol.out,hb,Bool.false_eq_true,
        ↓reduceIte,Nat.add_right_cancel_iff]
      exact ⟨fun i hi => (hq a b).1 i.1 (Finset.mem_product.mp hi).1,
        fun R x d h => ((hq a b).2 R x d h).left v⟩
    · simp only [Protocol.bind,Protocol.cost,Protocol.out,hb,↓reduceIte,Nat.add_right_cancel_iff]
      exact ⟨fun i hi => (hr a b).1 i.2 (Finset.mem_product.mp hi).2,
        fun R x d h => ((hr a b).2 R x d h).right u⟩
  | bob bit next ih =>
    obtain ⟨S,u,hu,q,hq⟩ := ih false
    obtain ⟨T,v,hv,r,hr⟩ := ih true
    refine ⟨S × T,u ×ˢ v,hu.product hv,fun i =>
      .bob bit fun x => if x then r i.2 else q i.1,?_⟩
    intro a b
    cases hb : bit b
    · simp only [Protocol.bind,Protocol.cost,Protocol.out,hb,Bool.false_eq_true,
        ↓reduceIte,Nat.add_right_cancel_iff]
      exact ⟨fun i hi => (hq a b).1 i.1 (Finset.mem_product.mp hi).1,
        fun R x d h => ((hq a b).2 R x d h).left v⟩
    · simp only [Protocol.bind,Protocol.cost,Protocol.out,hb,↓reduceIte,Nat.add_right_cancel_iff]
      exact ⟨fun i hi => (hr a b).1 i.2 (Finset.mem_product.mp hi).2,
        fun R x d h => ((hr a b).2 R x d h).right u⟩

/-- Theorem 3 with a single input-independent finite uniform sample.
Each sample specifies a complete binary protocol with common output. -/
theorem upper_shared (t : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n D : ℕ, 1 ≤ D → D^3 ≤ n →
      ∃ (S : Type) (s : Finset S), s.Nonempty ∧
      ∃ q : S → Protocol (Input n) (Input n) (Edges (Fin n)), ∀ A B,
        (∀ i ∈ s, rel ((q i).out A B) ≤ Ahead (A ⊔ B) ∧
          ((q i).out A B).card * D^3 ≤ C * (Upper.width n + 1)^2 * n^2 ∧
          (q i).cost A B * D^2 ≤ C * (Upper.width n + 1)^2 * n^2) ∧
        Bound s (fun i => Valid (A ⊔ B) (rel ((q i).out A B)) D) 1 (n^t) := by
  obtain ⟨C,hC,hw⟩ := upper t
  refine ⟨C,hC,?_⟩
  intro n D hD hn
  obtain ⟨Y,Ω,p,hp⟩ := hw n D hD hn
  obtain ⟨S,s,hs,q,hq⟩ := Public.realize p.space p.nonempty p.post p.pre
  refine ⟨S,s,hs,q,?_⟩
  intro A B
  obtain ⟨ha,hb⟩ := hq A B
  refine ⟨?_,hb (fun E => Valid (A ⊔ B) (rel E) D) 1 (n^t) (hp A B).2⟩
  intro i hi
  obtain ⟨ω,hω,ho,hc⟩ := ha i hi
  rw [ho,hc]
  exact (hp A B).1 ω hω

end
end ShortcutComm

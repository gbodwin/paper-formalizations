import SubsetFT.IntactPatch
import SubsetFT.OffPathLoss
namespace SubsetFT.OnPath
open Scale Review Select Uniform Rect
variable {n : Nat} {s t x u v a b : Fin n} {G H : Rel n} {d : Bool}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A] {w : Cost n A}
variable {l S T : Hit.V n}

/-- Both the two-terminal subset S=T=[s,t] and the rectangle [s]×[t]
are covered. The same graph and tie-breaker work for both choices.
For undirected graphs the literal union takes both edge orientations.
The DAG version concerns carrying the same formula over to 34. -/
theorem omittedIntact (n : Nat) (hn : 5 ≤ n) (d : Bool) :
    ∃ (s t x a : Fin n) (B : Type) (_ : Zero B) (_ : Add B)
      (_ : LE B) (_ : Scale B) (W : Cost n B),
      let J := graph s t x d
      Shape s t x ∧ Regime d J (unit n) ∧ Positive J W ∧ projects J (unit n) W ∧
      Unique J W ∧ (∀ H, Sub H J → Consistent (Pick H W)) ∧
      ∀ S T : Hit.V n, S ⊆ [s,t] → T ⊆ [s,t] → s ∈ S → t ∈ T →
        let K := literal s t x d W S T
        K = cut J (.vertex x) ∧ Best J (unit n) s t 2 ∧ Best K (unit n) s t (n-2) ∧
        Pick J W s t [x,t] ∧ a ∉ [s,x,t] ∧
        Walk (cut J (.vertex a)) (unit n) s t 2 ∧
        (∀ c, ¬Within (cut K (.vertex a)) (unit n) s t c) ∧
        (¬Preserves J K (unit n) (productPairs S T) (single d true)) ∧
        Preserves J (close d (patched J W S T)) (unit n) (productPairs S T) (single d true) := by
  let s : Fin n := ⟨0,by omega⟩
  let t : Fin n := ⟨n-2,by omega⟩
  let x : Fin n := ⟨n-1,by omega⟩
  let a : Fin n := ⟨1,by omega⟩
  have h : Shape s t x := ⟨rfl,by simp [t];omega,by simp [x,t];omega,by simp [x];omega⟩
  have md := mode h d
  obtain ⟨B,z,ad,le,sc,W,pos,_,pr,un,cons⟩ := theorem11 (positive (graph s t x d))
  refine ⟨s,t,x,a,B,z,ad,le,sc,W,h,md,pos,pr,un,cons,?_⟩
  intro S T hs ht ms mt K
  obtain ⟨orig,long⟩ := costs h pos pr hs ht ms mt
  obtain ⟨path,miss,r,blocked⟩ := offPath (a := a) h rfl pos pr hs ht
  exact ⟨exactBypass h pos pr hs ht ms mt,orig,long,path,miss,r,blocked,
    intactFails h pos pr hs ht ms mt,restore pos un pr (fun e => (md.2 e).2.1) S T⟩

end SubsetFT.OnPath

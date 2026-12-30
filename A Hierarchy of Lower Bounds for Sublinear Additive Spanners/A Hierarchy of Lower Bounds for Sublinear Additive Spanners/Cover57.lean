import Private57
set_option autoImplicit false
open Finset
open scoped Classical
namespace Private57
variable {E Q : Type} {γ : ℕ}

/-- Keep one witnessing pair per edge before applying the light-edge argument.
The selected pairs form a set, so a witness used repeatedly counts only once. -/
theorem thin (edges : Finset E) (pairs : Finset Q) (path : Q → Finset E)
    (allHit : ∀ e ∈ edges, ∃ q ∈ pairs, e ∈ path q) :
    ∃ U : Finset Q, U ⊆ pairs ∧ U.card ≤ edges.card ∧
      ∀ e ∈ edges, ∃ q ∈ U, e ∈ path q := by
  choose f ok using fun e : ↥edges => allHit _ e.property
  refine ⟨edges.attach.image f,?_,card_image_le.trans card_attach.le,?_⟩
  · intro q h
    obtain ⟨e,_,rfl⟩ := mem_image.mp h
    exact (ok e).1
  intro e h
  exact ⟨f ⟨e,h⟩,mem_image.mpr ⟨⟨e,h⟩,mem_attach ..,rfl⟩,(ok ⟨e,h⟩).2⟩

theorem unrestricted (edges : Finset E) (pairs : Finset Q) (path : Q → Finset E)
    (hg : 0<γ) (len : ∀ q ∈ pairs, (path q).card ≤ γ)
    (allHit : ∀ e ∈ edges, ∃ q ∈ pairs, e ∈ path q) :
    ∃ S : Finset Q, S ⊆ pairs ∧ edges.card ≤ 4*S.card*γ^3 ∧
      ∀ q ∈ S, ∃ e ∈ path q, ∀ r ∈ S, e ∈ path r → r=q := by
  obtain ⟨U,sub,b,h⟩ := thin edges pairs path allHit
  have avg : U.card*γ ≤ γ*edges.card := by
    rw [Nat.mul_comm γ]
    exact Nat.mul_le_mul_right _ b
  obtain ⟨S,s,t,p⟩ := lemma57 edges U path (fun q w => len q (sub w)) hg avg h
  exact ⟨S,Subset.trans s sub,t.trans_eq (by rw [show (4:ℕ)=2*2 by decide,show γ^3=γ*γ*γ by simp [pow_succ]];ac_rfl),p⟩
end Private57

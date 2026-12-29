import Directed.RoutePick
namespace Directed.Routes
open Finset Potential
variable {V : Type} [Fintype V] [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
    {U : Finset V} {a b : V} {B : ℚ} {f : V × V → ℚ} {R : ℚ} {x : V → ℚ}

def trim (G : V → V → Prop) [DecidableRel G] (a b : V) :
    List V → Finset V → Finset V
  | [],S => S
  | i::l,S => trim G a b l (if Emit.reach G a b (S.erase i) then S.erase i else S)

theorem trimmed (l : List V) {S : Finset V} (c : Can G S a b) :
    let T := trim G a b l S
    T ⊆ S ∧ Can G T a b ∧ ∀ j ∈ l, j ∈ T → ¬ Can G (T.erase j) a b := by
  induction l generalizing S with
  | nil => exact ⟨Subset.rfl,c,by simp⟩
  | cons i l ih =>
    rw [trim]
    split
    · next h =>
        obtain ⟨sub,m,n⟩ := ih ((Emit.reach_iff ..).mp h)
        refine ⟨sub.trans (erase_subset ..),m,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|e
        · exact fun hi => ((mem_erase.mp (sub hi)).1 rfl).elim
        exact n j e
    next h =>
      obtain ⟨sub,m,n⟩ := ih c
      refine ⟨sub,m,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|e
      · exact fun _ p => h ((Emit.reach_iff ..).mpr (p.mono (erase_subset_erase _ sub)))
      exact n j e

theorem label {l : List V} (p : Can G l.toFinset a b) (sub : l.toFinset ⊆ U) :
    let S := trim G a b l l.toFinset
    S ⊆ l.toFinset ∧ S ∈ Poly.rowSet G U a b := by
  obtain ⟨t,c,q⟩ := trimmed l p
  refine ⟨t,(Emit.mask_iff ..).mp ?_⟩
  simp only [Emit.validMask,Bool.and_eq_true,decide_eq_true_eq,ne_eq,Emit.reach_iff]
  exact ⟨⟨t.trans sub,c⟩,fun j hj => q j (List.mem_toFinset.mp (t hj)) hj⟩
end Directed.Routes

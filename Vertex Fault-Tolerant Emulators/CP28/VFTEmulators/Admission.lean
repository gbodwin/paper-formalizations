import VFTEmulators.Families
namespace VFTEmulators
open Finset
noncomputable section
variable {V B : Type*} {J : Graph B} {π : B → V} {ρ : Sym2 B → ℕ}
  {F : Sym2 B → Finset V} {pref : Sym2 B → Ledger V}
  {k j τ d : ℕ} {sel : List (Sym2 B) → Prop} {p : List (Sym2 B)}
  {e : Sym2 B} {uv : V × V}

def gate (J : Graph B) (π : B → V) (ρ : Sym2 B → ℕ) (pref : Sym2 B → Ledger V)
    (k d τ : ℕ) (p : List (Sym2 B)) :=
  2 ≤ p.length → ∀ e ∈ p, (∀ a ∈ p, ρ a ≤ ρ e) → ∀ uv, endsAt J π p uv →
    2*(pref e).2 uv < τ^(p.length/2)*d^(k-p.length)

def Funded (J : Graph B) (π : B → V) (ρ : Sym2 B → ℕ) (pref : Sym2 B → Ledger V)
    (k d : ℕ) :=
  ∀ e ∈ J, ∀ j, 0 < j → j ≤ k → ∀ uv, ∀ A : Finset (List (Sym2 B)),
    (∀ p ∈ A, endsAt J π p uv) → (∀ p ∈ A, p.length = j) →
    (∀ p ∈ A, ∀ a ∈ p, ρ a < ρ e) → A.card*d^(k-j) ≤ (pref e).2 uv

theorem Dispersed.birth (dp : Dispersed ρ sel p) (ne : p ≠ []) :
    sel p ∧ ∃ a ∈ p, Born ρ sel a p ∧ ∀ u ∈ p, ρ u ≤ ρ a := by
  cases dp with
  | nil => contradiction
  | @branch l r a top dl dr ok =>
    exact ⟨ok,a,by simp,⟨l,r,rfl,top,dl,dr⟩,top⟩

theorem half_batch (hj : 2 ≤ j) (large : 4*j ≤ τ) :
    2*(2*j*τ^(j/2-1)) ≤ τ^(j/2) := by
  calc
    _ = 4*j*τ^(j/2-1) := by ring
    _ ≤ τ*τ^(j/2-1) := Nat.mul_le_mul_right _ large
    _ = _ := by rw [← pow_succ',show j/2-1+1 = j/2 by omega]

variable [DecidableEq B] [DecidableEq V] [Fintype B]
local notation "rule" => gate J π ρ pref k d τ

theorem per_pair (hw : Set.InjOn ρ ↑J) (unique : Set.InjOn (projectEdge π) ↑J)
    (money : Funded J π ρ pref k d) (hd : 0 < d) (large : 4*k ≤ τ)
    (j : ℕ) (uv : V × V) :
    (family J π ρ F k rule j uv).card ≤ τ^(j/2) := by
  classical
  induction j using Nat.strong_induction_on generalizing uv with
  | h j ih =>
    by_cases low : j ≤ 1
    · exact small_family unique low
    let A := family J π ρ F k rule j uv
    change A.card ≤ _
    by_cases ex : A.Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp ex]; simp
    obtain ⟨q,mq⟩ := ex
    have len := (family_mem.mp mq).1
    have le : j ≤ k := len.ge.trans (family_mem.mp mq).2.1.info.1
    let E := A.biUnion List.toFinset
    have ne : E.Nonempty := by
      cases q with
      | nil => simp at len; omega
      | cons x q => exact ⟨x,mem_biUnion.mpr ⟨_,mq,by simp⟩⟩
    obtain ⟨e,me,hi⟩ := E.exists_max_image ρ ne
    obtain ⟨p,mp,pe⟩ := mem_biUnion.mp me
    have maxE : ∀ r ∈ A, ∀ a ∈ r, ρ a ≤ ρ e :=
      fun r mr a ma => hi a (mem_biUnion.mpr ⟨_,mr,List.mem_toFinset.mpr ma⟩)
    have inA : ∀ r ∈ A, ∀ a ∈ r, a ∈ J :=
      fun _ m => (family_mem.mp m).2.1.info.2.2.2.2.1
    have he := List.mem_toFinset.mp pe
    have ej := inA p mp e he
    obtain ⟨lp,_,dp,ep⟩ := family_mem.mp mp
    have ok := (dp.birth (by intro eq; rw [eq] at lp; simp at lp; omega)).1
    have limit := ok (by omega) e he (maxE p mp) uv ep
    rw [lp] at limit
    let old := A.filter fun r => ∀ a ∈ r, ρ a < ρ e
    let now := births J π ρ F k rule j uv e
    have inclusion : A ⊆ old ∪ now := by
      intro r mr
      obtain ⟨lr,can,dr,ends⟩ := family_mem.mp mr
      obtain ⟨_,a,ma,birth,top⟩ := dr.birth (by intro eq; rw [eq] at lr; simp at lr; omega)
      rcases (maxE r mr a ma).lt_or_eq with lt|eq
      · exact mem_union_left _ (mem_filter.mpr ⟨mr,fun b mb => (top b mb).trans_lt lt⟩)
      have same := hw (inA r mr a ma) ej eq
      subst a
      exact mem_union_right _ (births_mem.mpr ⟨lr,can,birth,ends⟩)
    have left := money e ej j (by omega) le uv old
      (fun _ h => (family_mem.mp (mem_filter.mp h).1).2.2.2)
      (fun _ h => (family_mem.mp (mem_filter.mp h).1).1)
      (fun _ h => (mem_filter.mp h).2)
    have a : 2*old.card ≤ τ^(j/2) := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hd (k-j))
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left 2 left).trans limit.le
    have b : 2*now.card ≤ τ^(j/2) :=
      (Nat.mul_le_mul_left 2 (births_bound (by omega : 2 ≤ j) ih (uv := uv) (e := e))).trans
        (half_batch (by omega) (by omega))
    have total := (card_le_card inclusion).trans (card_union_le old now)
    omega

end
end VFTEmulators

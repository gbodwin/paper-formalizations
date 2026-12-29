import VFTEmulators.CheckpointEighteen
namespace VFTEmulators.Gadget
open Finset N FilterFan
open scoped Classical ENNReal
noncomputable section
variable {m p d b : ℕ} (J : Net m) (R : Finset (Coin (N m p)))

variable {D : Type} [DecidableEq D]
def word (q : Coin D) : List D :=
  match q.2.2.2 with
  | none => [q.1,q.2.2.1,q.2.1]
  | some j => [q.1,q.2.2.1,j,q.2.1]

omit [DecidableEq D] in
theorem wordInj : Function.Injective (word (D := D)) := by
  rintro ⟨i,j,l,_|g⟩ ⟨a1,b1,c1,_|d1⟩ <;> simp [word] <;> tauto
theorem wordLegs (q : Coin D) : (chainEdges (word q)).toFinset = legs q := by
  obtain ⟨i,j,l,_|g⟩ := q <;> simp [chainEdges,word,legs]
theorem edgeChain {G : Graph D} (simple : ∀ i j, s(i,j) ∈ G → i ≠ j) (q : Coin D) :
    (word q).IsChain (Adj G) ↔ legs q ⊆ G := by
  have a (i j : D) : Adj G i j ↔ s(i,j) ∈ G := ⟨And.right,fun g => ⟨simple i j g,g⟩⟩
  obtain ⟨i,j,l,_|g⟩ := q <;>
    simp [word,legs,List.isChain_cons_cons,a,insert_subset_iff]
theorem legMax (r : Sym2 D → ℕ) (q : Coin D) :
    ∃ e ∈ legs q, ∀ i ∈ legs q, r i ≤ r e :=
  exists_max_image _ r (by unfold legs;split <;> simp)
def lastOf (r : Sym2 D → ℕ) (q : Coin D) := (legMax r q).choose
theorem lastEq {r : Sym2 D → ℕ} {q : Coin D} {e : Sym2 D} {S : Graph D}
    (earlier : ∀ i ∈ S, r i < r e) (mem : e ∈ legs q) (sub : legs q ⊆ insert e S) :
    lastOf r q = e := by
  obtain ⟨g,h⟩ := (legMax r q).choose_spec
  exact (mem_insert.mp (sub g)).resolve_right fun t1 => (h e mem).not_gt (earlier _ t1)

def winsAt (r : Sym2 D → ℕ) (c : PathCoins D d) (q : Coin D) :=
  (c (lastOf r q) (word q)).val = 0
def draws [Fintype D] (r : Sym2 D → ℕ) (c : PathCoins D d) := univ.filter (winsAt r c)

theorem casesList {l : List D} {e : Sym2 D} {h : List (Sym2 D)} {i j : D}
    (ok : completed b 3 h e l i j) :
    s(i,j) = e ∨ ∃ q, l = word q ∧ i = q.1 ∧ j = q.2.1 := by
  obtain ⟨a,z,n,g,_⟩ := ok
  match l with
  | [] | [_] => simp [chainEdges] at g
  | [i1,j1] =>
    simp [chainEdges] at a z g
    subst_vars;exact .inl rfl
  | [i1,k,j1] =>
    simp at a z;subst_vars;exact .inr ⟨(i1,j1,k,none),rfl,rfl,rfl⟩
  | [i1,k,l1,j1] =>
    simp at a z;subst_vars;exact .inr ⟨(i1,j1,k,some l1),rfl,rfl,rfl⟩
  | _::_::_::_::_::_ => simp at n;omega

end
end VFTEmulators.Gadget

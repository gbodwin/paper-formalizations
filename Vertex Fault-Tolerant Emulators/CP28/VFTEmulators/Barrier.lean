import VFTEmulators.QuotaTie
namespace VFTEmulators.Inter
open Finset Live
open scoped Classical
noncomputable section
variable {V B : Type} {S : Graph V} {k : ℕ}
  (D : View B S k) {u j : ℕ} {p l r : Word B} {e : Sym2 B} {a : Tag S k}
variable [DecidableEq V] [DecidableEq B] [Fintype B]
  {K : Word B → Prop} {uv : V × V} {s : Finset (Tag S k)} {f R L : ℕ}
local notation "A" => scale k R L


def Later (f R L : ℕ) (a : Sym2 B) (uv : V × V) (u : ℕ) (T : Finset (Word B)) :=
  T.Nonempty ∧ Record.Spread (Record.cost f R L) (8*k) T (marks D u) ∧
    ∀ p ∈ T, Base D u p ∧ 2 ≤ p.length ∧ endsAt D.G D.π p uv ∧
      ∃ e, Top D p e ∧ D.rank a < D.rank e

def Barrier (K : Word B → Prop) (f R L : ℕ) :=
  ∀ u p, Seg D K u p → 2 ≤ p.length → ∀ uv, endsAt D.G D.π p uv →
    ∀ e, Top D p e → ∀ v T, ¬ Later D f R L e uv v T

theorem overlap (pk : 0 < k) (pr : 0 < R) (pl : 0 < L) (hf : 0 < f)
    (block : Barrier D K f R L) (j : ℕ) : Bound D K f R L j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro u uv s
    by_cases ne : s.Nonempty
    · exact fixedGap D ih ne
    rw [not_nonempty_iff_eq_empty.mp ne]
    simp only [density,card_empty,pow_zero,prod_empty,mul_one,one_mul]
    have pos : 0 < Q A f u j := by unfold Q scale Record.rate; positivity
    by_cases small : j ≤ 1
    · exact (singletons D small).trans (by omega)
    let T := group D K u j uv ∅
    change T.card ≤ _
    by_cases ex : T.Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp ex];simp
    have has : ∀ p ∈ T, ∃ a, Top D p a := by
      intro p h
      have l := ((group_iff D).mp h).1
      exact maximum D _ (by intro eq;rw [eq] at l;simp at l;omega)
    obtain ⟨p0,h0⟩ := ex
    obtain ⟨a0,_⟩ := has p0 h0
    let : Nonempty (Sym2 B) := ⟨a0⟩
    choose! a ha using has
    obtain ⟨p,hp,first⟩ := T.exists_min_image (fun x => D.rank (a x)) ⟨p0,h0⟩
    obtain ⟨len,g,t,_⟩ := (group_iff D).mp hp
    have eg := (info D g).2.2.1 _ (ha p hp).1
    let U := T.filter fun q => D.rank (a p) < D.rank (a q)
    have few : U.card < Q A f u j := by
      by_contra! big
      apply block u p g (by omega) uv t (a p) (ha p hp) u U
      refine ⟨card_pos.mp (pos.trans_le big),spreadOf D ih (filter_subset ..) big,?_⟩
      intro q hq
      obtain ⟨m,lt⟩ := mem_filter.mp hq
      obtain ⟨sz,c,w,_⟩ := (group_iff D).mp m
      exact ⟨forget D c,by omega,w,a q,ha q m,lt⟩
    have sub : T ⊆ (T.filter fun q => a p ∈ q) ∪ U := by
      intro q m
      rcases (first q m).eq_or_lt with eq|lt
      · have aq := (info D ((group_iff D).mp m).2.1).2.2.1 _ (ha q m).1
        exact mem_union_left _ (mem_filter.mpr ⟨m,(D.inj eg aq eq).symm ▸ (ha q m).1⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨m,lt⟩)
    rw [two_mul]
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add
      (ties D ih pk pr pl hf eg) few.le))

variable [Fintype V]
theorem capacity (pk : 0 < k) (pr : 0 < R) (pl : 0 < L) (hf : 0 < f)
    (block : Barrier D K f R L) (T : Finset (Word B))
    (all : ∀ p ∈ T, SALA D.G D.π D.rank D.F k p ∧ K p) :
    T.card ≤ Fintype.card V*(Fintype.card V*(2*(A^k*f^(k/2)))) := by
  let fam := fun uv => group D K 0 k uv ∅
  have inc : T ⊆ univ.biUnion fam := by
    intro p hp
    obtain ⟨sal,h⟩ := all p hp
    obtain ⟨e,x,t⟩ := sal.1
    obtain ⟨y,path⟩ := from_alternating t
    have g : Seg D K 0 p := ⟨[],[],rfl,by simpa,by simpa⟩
    exact mem_biUnion.mpr ⟨(D.π x,D.π y),mem_univ _,(group_iff D).mpr
      ⟨(alternating_info t).1,g,⟨x,y,path,rfl⟩,empty_subset _⟩⟩
  have bound (uv) : (fam uv).card ≤ 2*(A^k*f^(k/2)) := by
    simpa [density,Q,fam] using overlap D pk pr pl hf block k 0 uv ∅
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  simpa [Fintype.card_prod,mul_assoc] using sum_le_sum (s := univ) (fun uv _ => bound uv)
end
end VFTEmulators.Inter

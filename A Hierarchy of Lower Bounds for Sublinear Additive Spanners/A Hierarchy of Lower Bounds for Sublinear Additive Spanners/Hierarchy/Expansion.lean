import Hierarchy.Corrections
import Hierarchy.UpperTheorem
set_option autoImplicit false
namespace Hierarchy.Upper
open scoped Classical
open Finset
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {x y : V} {γ t i : ℕ} {W : Finset V}

def Girth (G : Graph V) (γ : ℕ) := ↑(2*γ+1 : ℕ) ≤ G.simple.egirth

omit [Fintype V] in
theorem unique (h : Girth G γ) {p q : G.simple.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (l : p.length + q.length ≤ 2*γ) : p = q := by
  by_contra e
  obtain ⟨u,_,_,c,hc,cl⟩ := hp.exists_isCycle_length_le_add_of_ne hq e
  have : 2*γ+1 ≤ c.length := by exact_mod_cast le_trans h hc.egirth_le_length
  omega

def nbr (G : Graph V) (W : Finset V) (x : V) := W.filter fun y => G.adj x y

def front (G : Graph V) (W : Finset V) (x : V) (i : ℕ) :=
  W.filter fun y => ∃ p : G.simple.Walk y x, p.IsPath ∧ p.length = i

omit [Fintype V] in
theorem expand (h : Girth G γ) (hi : i < γ)
    (deg : ∀ y ∈ W, t+γ ≤ (nbr G W y).card) (x : V) :
    (front G W x i).card*t ≤ (front G W x (i+1)).card := by
  let A := front G W x i
  have get (y : A) : ∃ p : G.simple.Walk y.val x, p.IsPath ∧ p.length=i :=
    (mem_filter.mp y.property).2
  choose p hp lp using get
  let kids (y : A) := nbr G W y.val \ (p y).support.toFinset
  have size (y : A) : t ≤ (kids y).card := by
    have u := deg _ (mem_filter.mp y.property).1
    have v := List.toFinset_card_le (l := (p y).support)
    rw [SimpleGraph.Walk.length_support,lp] at v
    unfold kids
    have h' : (nbr G W y.val).card ≤ (nbr G W y.val \ (p y).support.toFinset).card + (p y).support.toFinset.card := card_le_card_sdiff_add_card
    omega
  have extend (y : A) (z : V) (hz : z ∈ kids y) :
      ∃ q : G.simple.Walk z x, q.IsPath ∧ q.length=i+1 ∧ q.getVert 1=y.val := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hz
    have a : G.simple.Adj z y.val := G.symm (mem_filter.mp m).2
    exact ⟨.cons a (p y),(hp y).cons (by simpa using n),by simp [lp],
      by simp [SimpleGraph.Walk.getVert_cons_succ]⟩
  have dis : Set.PairwiseDisjoint (↑(univ : Finset A)) kids := by
    intro y _ z _ e
    apply Finset.disjoint_left.mpr
    intro v a b
    obtain ⟨q,hq,lq,uq⟩ := extend _ _ a
    obtain ⟨r,hr,lr,ur⟩ := extend _ _ b
    have eq := unique h hq hr (by omega)
    rw [eq] at uq
    exact e (Subtype.ext (uq.symm.trans ur))
  have inc : univ.biUnion kids ⊆ front G W x (i+1) := by
    intro v hv
    obtain ⟨y,_,a⟩ := mem_biUnion.mp hv
    obtain ⟨q,hq,lq,_⟩ := extend _ _ a
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp a).1).1,q,hq,lq⟩
  apply le_trans _ (card_le_card inc)
  rw [card_biUnion dis]
  simpa [A] using (sum_le_sum (s := (univ : Finset A)) (fun y _ => size y))

omit [Fintype V] in
theorem volume (h : Girth G γ) (deg : ∀ y ∈ W, t+γ ≤ (nbr G W y).card)
    (x : V) (hi : i < γ) :
    (nbr G W x).card*t^i ≤ (front G W x (i+1)).card := by
  induction i with
  | zero =>
    rw [pow_zero,mul_one]
    apply card_le_card
    intro y a
    obtain ⟨m,n⟩ := mem_filter.mp a
    have e : G.simple.Adj y x := G.symm n
    exact mem_filter.mpr ⟨m,e.toWalk,by simp [e.ne],rfl⟩
  | succ i ih =>
    rw [pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (expand h hi deg x)
end
end Hierarchy.Upper

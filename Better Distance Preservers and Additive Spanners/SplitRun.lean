import Hits
import LocalSize
namespace Better.Greedy
open Finset Delete
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {π : Table G} {P : Arcs V} {k : ℕ}

structure Batch (π : Table G) (P : Arcs V) (k : ℕ) where
  S : Finset V
  Q : Arcs V
  c : V × V → V
  sz : S.card = k
  dia : Diameter (arcs G) S 2
  sub : Q ⊆ P
  sq : Q.card = k^2
  hit : ∀ p ∈ Q, c p ∈ S ∧ ∃ i ≤ (π p).n, (π p).atV i = c p ∧
    (0 < (π p).n ∨ G.Reachable p.1 p.2)

theorem select (large : 4 * Fintype.card V * k < (rest π P).edgeSet.ncard) :
    ∃ b : Batch π P k, Heavy (used π P) b.S k := by
  classical
  obtain ⟨S,Q,sz,hd,nb,sub,sq,hit⟩ := hits π P k large
  let c := fun p => if h : p ∈ Q then (π p).atV (Classical.choose (hit p h)) else p.1
  refine ⟨⟨S,Q,c,sz,hd,sub,sq,?_⟩,nb⟩
  intro p hp
  simp only [c,dite_eq_left hp]
  obtain ⟨hi,s,t⟩ := Classical.choose_spec (hit p hp)
  exact ⟨s,_,hi,rfl,Or.inl t⟩

namespace Batch
def splitPairs (b : Batch π P k) : Arcs V :=
  b.Q.image (fun p => (b.c p,p.1)) ∪ b.Q.image (fun p => (b.c p,p.2))

theorem count (b : Batch π P k) : b.splitPairs.card ≤ 2*k^2 := by
  rw [← b.sq,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem sources (b : Batch π P k) : Sources b.splitPairs b.S := by
  intro d hd
  rcases mem_union.mp hd with h|h <;>
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h <;> exact (b.hit p hp).1

def buy (b : Batch π P k) (es : List (Sym2 V)) : SimpleGraph V :=
  graph (output es b.splitPairs)

/-- Restart from the original graph on every call, in any edge order. -/
theorem bought (b : Batch π P k) {es : List (Sym2 V)} (order : graph es.toFinset = G) :
    Exact G (b.buy es) b.Q ∧
    (b.buy es).edgeSet.ncard^2 ≤ Fintype.card V * (10*k^3 + (b.buy es).edgeSet.ncard) := by
  have h : Final G (b.buy es) b.splitPairs := by
    have e := execute es b.splitPairs
    rw [order] at e
    exact e
  refine ⟨⟨h.1,(paths_iff h.1 b.Q).mpr ?_⟩,?_⟩
  · intro p hp _
    obtain ⟨i,hi,eq,live⟩ := (b.hit p hp).2
    let r := (π p).route live
    have hs : Symm (arcs G) := fun _ _ a => mem_arcs.mpr (mem_arcs.mp a).symm
    have ht : Symm (arcs (b.buy es)) := fun _ _ a => mem_arcs.mpr (mem_arcs.mp a).symm
    have u : Walk (arcs G) (b.c p) p.1 i := eq ▸ (r.w.pre i hi).rev hs
    have v : Walk (arcs G) (b.c p) p.2 (r.n-i) := eq ▸ r.w.post i hi
    have get (q : V × V) (hq : q ∈ b.splitPairs) {m : ℕ} (w : Walk (arcs G) q.1 q.2 m) :
        ∃ l ≤ m, Nonempty (Walk (arcs (b.buy es)) q.1 q.2 l) := by
      have d := walk_bound (H := G) (fun _ _ a => mem_arcs.mp a) w
      rw [← h.2.1 q hq] at d
      obtain ⟨j,e,l⟩ := ENat.le_natCast_iff.mp d
      exact ⟨j,l,Balls.walk_of_edist e⟩
    obtain ⟨l,hl,⟨a⟩⟩ := get (b.c p,p.1) (mem_union_left _ (mem_image_of_mem _ hp)) u
    obtain ⟨j,hj,⟨d⟩⟩ := get (b.c p,p.2) (mem_union_right _ (mem_image_of_mem _ hp)) v
    have lt := Nat.add_le_add hl hj
    rw [Nat.add_sub_of_le (show i ≤ r.n from hi)] at lt
    exact ⟨⟨l+j,(a.rev ht).join d,fun _ w => lt.trans (r.sh w)⟩⟩
  have z := h.quadratic b.sources b.dia
  rw [b.sz] at z
  exact z.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    ((Nat.mul_le_mul_right _ b.count).trans (by ring_nf; exact le_rfl)) _))
end Batch
end Better.Greedy

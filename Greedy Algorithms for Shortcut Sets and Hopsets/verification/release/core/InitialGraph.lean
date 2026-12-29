import Walks
namespace ShortcutRAM.Pre
open GreedyShortcuts DirectedPaths ChainFirst Cache FiniteDistanceDP
open LinearDistancePreservers.ConsistentTiebreaking
variable {c : Config} {m : Mem} {l : ℕ} {T : ChainDistance.Context (Fin c.n) (Fin l)}
variable {H : Finset (Fin c.n × Fin c.n)}


theorem sorted (ok : Valid c) (hn : 8 ≤ c.n) : WellIndexed c (start c) := by
  let f : Fin c.n → Fin c.n := fun x => ⟨pos c x.val,pos_lt x.isLt⟩
  have hi : Function.Injective f := fun a b e => Fin.ext (inj a.isLt b.isLt (congrArg Fin.val e))
  intro j hj
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi (⟨j,hj⟩ : Fin c.n)
  have eq : pos c x.val = j := congrArg Fin.val hx
  rw [← eq,(prepared (space c) ok hn).2.1 _ x.isLt]
  exact x.isLt

theorem rank_strict (T : ChainDistance.Context (Fin c.n) (Fin l))
    (hs : T.G = graph c) (a b : Fin c.n) (hne : a ≠ b) (hr : Reachable T.G a b) :
    pos c a.val < pos c b.val := by
  have no : ¬ Reachable T.G b a := fun hb =>
    hne ((CanonicalSegments.acyclic_iff_reachable_antisymm _).mp T.acyclic _ _ hr hb)
  rw [hs,← walk_iff] at hr no
  exact ordered a.isLt b.isLt hr no

theorem initial_model (ok : Valid c) (L : Layout c T (start c) H) :
    Model c T (start c) H :=
  ⟨L,bit_start (space c),fun u v => by
    rw [L.source]; exact edge_start (space c) ok u.isLt v.isLt⟩

theorem initial (ok : Valid c) (hn : 8 ≤ c.n) (L : Layout c T (start c) H) :
    Initial c (start c) (pos c) := by
  have h := space c
  have p := prepared h ok hn
  have M := initial_model ok L
  refine ⟨⟨?_,?_,?_,?_⟩,?_,M.bits⟩
  · intro s hs
    refine ⟨sorted ok hn,fun _ hu => pos_lt hu,p.2.1,?_⟩
    intro u hu v hv e
    have he := M.reach (((M.mask ⟨s,hs⟩ ⟨u,hu⟩ ⟨v,hv⟩).mp e).1)
    exact rank_strict T L.source _ _ he.1 he.2
  · intro i hi j hj him
    let s : Fin c.n := ⟨i,hi⟩
    let t : Fin c.n := ⟨j,hj⟩
    have hr := (T.important_spec ((L.demands s t).mp him)).1
    obtain ⟨p,hp⟩ := T.reachable_graph H hr
    exact ⟨_,M.forward (reachable_refl _ s) p hp⟩
  · intro i hi j hj him
    have hr := (T.important_spec ((L.demands ⟨i,hi⟩ ⟨j,hj⟩).mp him)).1
    rw [L.source,← walk_iff] at hr
    exact (p.1 i hi j hj).mpr hr
  · have b := best_spec c.n c.n
    have := b.2.2 2 (by omega) (by omega)
    rw [p.2.2.2,h.fits (by have := b.1;omega : best c.n c.n ≤ _+4*c.n*c.n*c.n)]
    omega
  · intro i hi j hj he
    apply rank_strict T L.source ⟨i,hi⟩ ⟨j,hj⟩ (fun eq => he.1 (congrArg Fin.val eq))
    rw [L.source,← walk_iff]
    exact (p.1 i hi j hj).mp he.2

theorem candidate (ok : Valid c) (hn : 8 ≤ c.n)
    (L : Layout c T (start c) H) (k : ℕ) (u v : Fin c.n) :
    Eligible c (tested c k) u.val v.val ↔ (u,v) ∈ candidates T.G := by
  rw [mem_candidates,L.source,← walk_iff,← (prepared (space c) ok hn).1 _ u.isLt _ v.isLt]
  unfold Eligible tested snapshot before setReg mark
  rw [frame _ _ _ (by decide +kernel),frame _ _ _ (by decide +kernel),
    read_other (by decide : 0%256 ≠ 2%256),frozen _ _ _ _ (by unfold Frozen; decide)]
  simp [Fin.ext_iff]

end ShortcutRAM.Pre

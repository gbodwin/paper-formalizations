import WalkCodec
namespace ShortcutRAM.Components
open GreedyShortcuts ChainCoverFlow ChainCoverFlow.SparseInput DirectedPaths CanonicalSegments ChainUnion ChainCover
open LinearDistancePreservers.ConsistentTiebreaking
variable {n ell a b : ℕ} {es ds : List (ℕ × ℕ)} {s t : Fin n} {xs : List ℕ}

variable (p : Lines (Rel es) (Rel ds))

theorem native_acyclic (w : Lines (Rel es) (Rel ds)) : Acyclic (Native n ds) := by
  apply (acyclic_iff_reachable_antisymm _).mpr
  exact fun _ _ h k => Fin.ext (w.acyclic (compile_reach h) (compile_reach k))

def liftChain (p : Lines (Rel es) (Rel ds)) (hr : InRange n es) (C : Chain (Native n ds)) :
    Chain (Native n es) where
  length := C.length
  node := C.node
  injective := C.injective
  forward i j ij := by
    obtain ⟨_,w⟩ := compile_reach (C.forward i j ij)
    exact convert_reach hr (p.simulate w)

theorem transfer (w : Lines (Rel es) (Rel ds)) (hr : InRange n es) (hd : InRange n ds)
    {out : DecodedCover} (h : out.Realizes ds n ell) : out.Realizes es n ell := by
  obtain ⟨lim,C,dis,lst,cov⟩ := h
  refine ⟨lim,(fun i => liftChain w hr (C i)),dis,lst,?_⟩
  intro s t q ok
  obtain ⟨_,p,hit⟩ := pack_walk q ok
  obtain ⟨ys,P,H⟩ := w.expand p
  obtain ⟨_,first⟩ := (w.startInside s.val).2
  obtain ⟨hf,_⟩ := unpack_walk hr first s.isLt
  obtain ⟨_,z,zok,mem⟩ := unpack_walk hd P hf
  refine Nat.le_trans (Finset.card_le_card ?_) (cov _ _ z zok)
  intro v hv
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hv
  exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr
    (mem v (H v.val (hit v (List.mem_toFinset.mp a)) v.val rfl)),b⟩

end ShortcutRAM.Components

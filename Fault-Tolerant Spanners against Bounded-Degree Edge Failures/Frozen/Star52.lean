prelude
import Solve52
namespace Repair52
open JointCover Coordinate Event38 Select49 Host
variable {J V : Type} [DecidableEq V] {G : List (V × V)}
  {js : List J} {ts : J → List V} {W h k m q Q : Nat} {vs : List V}

def star (G : List (V × V)) (x : V) :=
  G.filter fun e => decide (mark x e.1 ≠ mark x e.2)

theorem trim (hv : ∀ v, v ∈ vs) (hm : 0<m) (hk : 0<k) (sz : vs.length≤m^k)
    (hh : 0<h) (pw : 0<W) (pq : 0<Q) (nd : G.Nodup) {x y : V} (edge : (x,y) ∈ G)
    (ne : x≠y) {Z : List V} (small : Z.length<W) (inside : ∀ z, Adj G x z → z ∈ Z) :
    Pay id G (star G x) vs h k m (Q*W) := by
  have size : (star G x).length ≤ Z.length+Z.length := by
    let l := Z.map (Prod.mk x) ++ Z.map (fun y => (y,x))
    have sub : star G x ⊆ l := by
      rintro ⟨a,b⟩ t
      obtain ⟨e,w⟩ := List.mem_filter.mp t
      by_cases a' : a=x
      · subst a;exact List.mem_append_left _ (List.mem_map.mpr ⟨b,inside _ (.inl e),rfl⟩)
      have b' : b=x := by
        apply Classical.byContradiction
        intro nb
        simp [mark,a',nb] at w
      subst b;exact List.mem_append_right _ (List.mem_map.mpr ⟨a,inside _ (.inr e),rfl⟩)
    have clean : (star G x).Nodup := nd.filter _
    simpa [l] using clean.length_le_of_subset sub
  apply pay (D:=List.replicate W (x,y)) (g:=id) hv hm hk sz List.filter_sublist.subset
  · intro z hz;obtain ⟨_,rfl⟩ := List.mem_replicate.mp hz;exact ne
  · intro v
    rw [load,PairLaw.rep]
    unfold incident;split
    · rw [Nat.mul_one];exact Nat.le_mul_of_pos_left _ pq
    · simp
  · intro z hz;obtain ⟨_,rfl⟩ := List.mem_replicate.mp hz
    exact ⟨[(x,y)],.step _,hh,by simpa⟩
  · intro z hz
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hz
    rintro ⟨l,p,_,sub⟩
    obtain ⟨e,he,t⟩ := crosses_trail (side:=mark x) p (by simp [mark,Ne.symm ne])
    obtain ⟨e',n⟩ := avoid_iff.mp (sub e he)
    exact n (List.mem_filter.mpr ⟨e',decide_eq_true t⟩)
  · simpa
  · rw [List.length_replicate,Host.span,Nat.mul_add]
    have := Nat.le_mul_of_pos_right W (Nat.mul_pos hk hh)
    unfold star at size
    omega

theorem geo (pad : Padded G js ts q) (ok : ∀ e ∈ G, ∃ i ∈ chosen js ts W 1,
      e.1 ∈ ts i ∧ e.2 ∈ ts i)
    (diam : Short G ts (chosen js ts W 1) h) :
    ClusterLaw.Geometry (n:=order ts) id G (chosen js ts W 1) (vert ts) (reg ts) q h 1 := by
  refine ⟨pad.clean.filter _,?_,?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩ he
    obtain ⟨i,a,u,m⟩ := ok _ he
    exact ⟨i,a,by simp [inside,reg,u,m]⟩
  · intro z
    simp only [present,reg,decide_eq_true_eq]
    exact Nat.le_trans (filter_mass _ _ _) (pad.overlap z)
  · intro i m u v
    exact diam i m _ (List.get_mem _ u) _ (List.get_mem _ v)
  · intro i a
    have pos : 0<order ts i := Nat.le_trans (Nat.succ_pos _) (of_decide_eq_true (List.mem_filter.mp a).2)
    refine ⟨fun z => if e : z ∈ ts i then
      ⟨_,List.idxOf_lt_length_of_mem e⟩ else ⟨0,pos⟩,?_⟩
    intro z t
    have m := of_decide_eq_true t
    simp only [m,↓reduceDIte]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem m)
  · intro i a z
    rw [show mass (LocalGraph.vs (order ts i)) (fun x => hit z (vert ts i x)) =
      mass (ts i) (hit z) from WalkMix.enumerate _ _]
    by_cases u : z ∈ ts i
    · simpa [reg,present,u] using Fabric.oneHit (pad.distinct i (List.mem_filter.mp a).1) z
    · apply Nat.le_trans (mono (z:=fun _=>0) ?_)
      · simp [mconst]
      · intro x hx
        have n : z ≠ x := by intro e;exact u (e.symm ▸ hx)
        simp [hit,Ne.symm n]
end Repair52


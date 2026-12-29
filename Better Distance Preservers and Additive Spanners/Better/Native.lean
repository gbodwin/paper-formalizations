import Better.RealBounds
namespace Better.Fidelity
open Better
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} {n : ℕ}

theorem bridge (w : Walk (arcs G) x y n) :
    ∃ p : G.Walk x y, p.length = n ∧ ∀ i ≤ n, p.getVert i = w.atV i := by
  induction n generalizing x with
  | zero =>
    have e : x = y := w.first.symm.trans w.last
    subst y
    refine ⟨.nil,rfl,?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact w.first.symm
  | succ n ih =>
    have h : G.Adj x (w.atV 1) := by have t := mem_arcs.mp (w.step 0 (by omega)); rwa [w.first] at t
    obtain ⟨p,l,eq⟩ := ih (w.post 1 (by omega))
    refine ⟨.cons h p,by simp [l],?_⟩
    rintro (_|i) hi
    · exact w.first.symm
    rw [SimpleGraph.Walk.getVert_cons_succ,eq i (by omega)]
    change w.atV (1 + i) = w.atV (i + 1)
    exact congrArg w.atV (add_comm 1 i)

omit [Fintype V] in
theorem idx {x y z : V} (w : G.Walk x y) (h : z ∈ w.support) :
    ∃ a ≤ w.length, z = w.getVert a := by
  obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp h
  refine ⟨a,?_,w.support_getElem_eq_getVert ha⟩
  rw [w.length_support] at ha
  omega

/-- When two vertices on a chosen path occur in another chosen path,
every edge between them occurs in that other path as well. The test is
quantified in both orders and uses mathlib's undirected edges. -/
theorem lower (N : ℕ) :
    ∃ n > N, ∀ p ≤ n^2,
      ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V) (P : Finset (V × V))
        (π : (d : V × V) → G.Walk d.1 d.2),
        Fintype.card V = n ∧ P.card = p ∧ H ≤ G ∧
        (∀ d, (π d).IsPath ∧ ((π d).length : ℕ∞) = G.edist d.1 d.2) ∧
        (∀ d e i j k, i ≤ k → k < j → j ≤ (π d).length →
          (π d).getVert i ∈ (π e).support → (π d).getVert j ∈ (π e).support →
          s((π d).getVert k,(π d).getVert (k+1)) ∈ (π e).edges) ∧
        (∀ e, e ∈ H.edgeSet ↔ ∃ d ∈ P, e ∈ (π d).edges) ∧
        (∀ d ∈ P, H.edist d.1 d.2 = G.edist d.1 d.2) ∧
        min ((n:ℝ)+Real.sqrt n*p) ((n:ℝ)*Real.sqrt p) ≤ 16*H.edgeSet.ncard := by
  obtain ⟨n,hn,h⟩ := lower_real N
  refine ⟨n,hn,?_⟩
  intro p hp
  obtain ⟨V,inst,G,P,r,H,nv,pv,c,o,su,pres,large⟩ := h p hp
  choose π len eq using fun d => bridge (r d).w
  refine ⟨V,inst,G,H,P,π,nv,pv,su,?_,?_,?_,pres,large⟩
  · intro d
    have hr : G.Reachable d.1 d.2 := ⟨π d⟩
    have hs : ((π d).length : ℕ∞) = G.edist d.1 d.2 := by
      apply le_antisymm _ (π d).edist_le
      obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_edist
      rw [len,← hq]
      exact ENat.natCast_le_natCast.mpr ((r d).sh (m := q.length)
        ⟨q.getVert,q.getVert_zero,q.getVert_length,fun _ h => mem_arcs.mpr (q.adj_getVert_succ h)⟩)
    exact ⟨(π d).isPath_of_length_eq_dist
      (ENat.natCast_inj.mp (hs.trans hr.coe_dist_eq_edist.symm)),hs⟩
  · intro d e i j k ik kj jl h₁ h₂
    obtain ⟨a,ha,ea⟩ := idx _ h₁
    obtain ⟨b,hb,eb⟩ := idx _ h₂
    rw [len] at jl ha hb
    rw [eq d i (by omega),eq e a ha] at ea
    rw [eq d j jl,eq e b hb] at eb
    rw [SimpleGraph.Walk.mk_mem_edges_iff_exists,len,eq d k (by omega),eq d (k+1) (by omega)]
    rcases c d e i j a b (by omega) jl ha hb ea eb with ⟨_,gap,mid⟩|⟨_,gap,mid⟩
    · have all (l : ℕ) (lo : i ≤ l) (hi : l ≤ j) :
          (r d).w.atV l = (r e).w.atV (a+(l-i)) := by
        rcases lo.eq_or_lt with rfl|lo
        · simpa using ea
        rcases hi.eq_or_lt with rfl|hi
        · rwa [show a+(l-i)=b by omega]
        exact mid _ lo hi
      refine ⟨a+(k-i),by omega,?_⟩
      rw [eq e _ (by omega),eq e _ (by omega),all k ik kj.le,
        all (k+1) (by omega) kj,show a+(k+1-i)=a+(k-i)+1 by omega]
    · have all (l : ℕ) (lo : i ≤ l) (hi : l ≤ j) :
          (r d).w.atV l = (r e).w.atV (a-(l-i)) := by
        rcases lo.eq_or_lt with rfl|lo
        · simpa using ea
        rcases hi.eq_or_lt with rfl|hi
        · rwa [show a-(l-i)=b by omega]
        exact mid _ lo hi
      refine ⟨a-(k+1-i),by omega,?_⟩
      rw [eq e _ (by omega),eq e _ (by omega),all k ik kj.le,
        all (k+1) (by omega) kj,show a-(k+1-i)+1=a-(k-i) by omega,Sym2.eq_swap]
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [o]
      constructor
      · rintro ⟨d,hd,i,hi,he⟩
        refine ⟨d,hd,(π d).mk_mem_edges_iff_exists.mpr ⟨i,by rwa [len],?_⟩⟩
        rw [eq d _ hi.le,eq d _ hi,he]
      · rintro ⟨d,hd,he⟩
        obtain ⟨i,hi,h⟩ := (π d).mk_mem_edges_iff_exists.mp he
        rw [len] at hi
        rw [eq d _ hi.le,eq d _ hi] at h
        exact ⟨d,hd,i,hi,h.symm⟩
end Better.Fidelity

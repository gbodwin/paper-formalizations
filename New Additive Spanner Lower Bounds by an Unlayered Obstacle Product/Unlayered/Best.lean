import Unlayered.Spanners
namespace Unlayered.Preserver
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : SimpleGraph V} {x y z : V} {E F : Finset (Sym2 V)}

def price (E : Finset (Sym2 V)) (p : G.Walk x y) :=
  (p.edges.filter (fun e => decide (e ∉ E))).length

theorem price_append (E : Finset (Sym2 V)) (p : G.Walk x y) (q : G.Walk y z) :
    price E (p.append q) = price E p + price E q := by
  simp [price,Walk.edges_append,List.filter_append]

theorem price_cons (E : Finset (Sym2 V)) (e : G.Adj x y) (p : G.Walk y z) :
    price E (.cons e p) = price E p + if s(x,y) ∈ E then 0 else 1 := by
  by_cases h : s(x,y) ∈ E <;> simp [price,h]

theorem free {p : G.Walk x y} : price E p = 0 ↔ ∀ e ∈ p.edges, e ∈ E := by
  simp [price,List.filter_eq_nil_iff]

theorem enlarge (E : Finset (Sym2 V)) (p : G.Walk x y) :
    (E ∪ p.edges.toFinset).card ≤ E.card + price E p := by
  induction p with
  | nil => simp [price]
  | @cons x y z e p ih =>
    rw [price_cons,Walk.edges_cons,List.toFinset_cons,union_insert]
    by_cases h : s(x,y) ∈ E
    · rw [insert_eq_of_mem (mem_union_left _ h),ite_eq_left h,add_zero];exact ih
    · rw [ite_eq_right h,← add_assoc]
      exact (card_insert_le ..).trans (Nat.add_le_add_right ih _)

/-- Among shortest walks, choose one using the fewest new edges. -/
def Best (E : Finset (Sym2 V)) (p : G.Walk x y) :=
  ∀ q : G.Walk x y, p.length ≤ q.length ∧ (q.length ≤ p.length → price E p ≤ price E q)

theorem select (E : Finset (Sym2 V)) (h : G.Reachable x y) :
    ∃ p : G.Walk x y, Best E p := by
  have he : ∃ k, ∃ q : G.Walk x y, q.length = G.dist x y ∧ price E q = k := by
    obtain ⟨q,hq⟩ := h.exists_walk_length_eq_dist
    exact ⟨_,q,hq,rfl⟩
  obtain ⟨p,hp,hc⟩ := Nat.find_spec he
  refine ⟨p,fun q => ⟨hp.le.trans (dist_le q),fun hq => ?_⟩⟩
  rw [hc]
  exact Nat.find_min' he ⟨q,le_antisymm (hq.trans_eq hp) (dist_le q),rfl⟩

theorem bestPrefix {p : G.Walk x y} {q : G.Walk y z} (h : Best E (p.append q)) : Best E p := by
  intro r
  have hh := h (r.append q)
  rw [Walk.length_append,Walk.length_append,price_append,price_append] at hh
  omega

theorem suffix {e : G.Adj x y} {q : G.Walk y z} (h : Best E (.cons e q)) : Best E q := by
  intro r
  have hh := h (.cons e r)
  rw [Walk.length_cons,Walk.length_cons,price_cons,price_cons] at hh
  omega

def Kept (G : SimpleGraph V) (E : Finset (Sym2 V)) (x y : V) :=
  ∀ q : G.Walk x y, ∃ p : G.Walk x y, p.length ≤ q.length ∧ price E p = 0

def Covers (G : SimpleGraph V) (E : Finset (Sym2 V)) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, Kept G E x y

theorem kept_mono (h : Kept G E x y) (he : E ⊆ F) : Kept G F x y := by
  intro q
  obtain ⟨p,hp,hc⟩ := h q
  exact ⟨p,hp,free.mpr fun e hm => he (free.mp hc _ hm)⟩

theorem kept_symm (h : Kept G E x y) : Kept G E y x := by
  intro q
  obtain ⟨p,hp,hc⟩ := h q.reverse
  exact ⟨p.reverse,by simpa using hp,free.mpr fun e hm => free.mp hc _ (by simpa using hm)⟩

theorem along {p : G.Walk x y} (h : Best E p) (hf : price F p = 0) (hz : z ∈ p.support) :
    Kept G F x z := by
  let a := p.takeUntil z hz
  let b := p.dropUntil z hz
  have he : a.append b = p := p.take_spec hz
  rw [← he] at h hf
  rw [price_append] at hf
  intro q
  exact ⟨a,(bestPrefix h q).1,by omega⟩

theorem covers_support {p : G.Walk x y} (h : Best E p) (hf : price F p = 0) :
    Covers G F p.support.toFinset := by
  induction p with
  | nil =>
    intro u hu v hv
    simp at hu hv
    subst u v
    exact along h hf (by simp)
  | @cons x y z e p ih =>
    have hh := price_cons F e p
    have hc : price F p = 0 := by omega
    intro u hu v hv
    by_cases hx : u = x
    · subst u; exact along h hf (List.mem_toFinset.mp hv)
    by_cases hy : v = x
    · subst v; exact kept_symm (along h hf (List.mem_toFinset.mp hu))
    simp only [Walk.support_cons,List.toFinset_cons,mem_insert] at hu hv
    exact ih (suffix h) hc u (hu.resolve_left hx) v (hv.resolve_left hy)

theorem cannot_revisit {e : G.Adj x y} {p : G.Walk y z}
    (h : Best E (.cons e p)) (he : s(x,y) ∉ E)
    {v : V} (hv : v ∈ p.support) (hk : Kept G E x v) : False := by
  let a := p.takeUntil v hv
  let b := p.dropUntil v hv
  have ha : Best E ((Walk.cons e a).append b) := by
    rw [Walk.cons_append,show a.append b = p from p.take_spec hv]
    exact h
  obtain ⟨q,hq,hc⟩ := hk (Walk.cons e a)
  have hb := (bestPrefix ha q).2 hq
  rw [price_cons,ite_eq_right he,hc] at hb
  omega

end
end Unlayered.Preserver

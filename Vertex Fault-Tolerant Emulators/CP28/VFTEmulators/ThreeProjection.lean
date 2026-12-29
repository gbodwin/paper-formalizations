import VFTEmulators.Blowup

namespace VFTEmulators
open Finset
open scoped ENNReal
noncomputable section
variable {V : Type*} [DecidableEq V] {G : Graph V} {m n f : ℕ}
  {H : Graph (Copies V m)} {S F : Finset (Copies V m)} {x y u v : Copies V m}

def indices (h : Sym2 (Copies V m)) : Finset (Fin m) :=
  {(orientation h).1.2,(orientation h).2.2}

omit [DecidableEq V] in
theorem indices_mem (u v : Copies V m) : u.2 ∈ indices s(u,v) ∧ v.2 ∈ indices s(u,v) := by
  rcases Sym2.eq_iff.mp (orient_eq s(u,v)) with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [indices,a,b]

def tagged (E : Graph (Copies V m)) (i j : Fin m) :=
  E.filter fun h => i ∈ indices h ∨ j ∈ indices h

theorem hop_small {A : Graph V} {a b : V} {U : Finset V}
    (p : Trace (hop A) a b n U) (hn : n ≤ 1) : (n = 0 ∧ a = b) ∨ (n = 1 ∧ Adj A a b) := by
  cases p with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons x y z i j _ _ h q =>
    have hi := h.2.1
    cases q with
    | nil => exact .inr ⟨by omega,h.1⟩
    | cons r _ => have := r.2.1; omega

theorem hop_pos {A : Graph V} {a b : V} {U : Finset V}
    (p : Trace (hop A) a b n U) (h : a ≠ b) : 0 < n := by
  by_contra! hn
  rcases hop_small p (by omega) with ⟨_,e⟩ | ⟨e,_⟩
  · exact h e
  · omega

variable [Fintype V]

theorem end_of_zero (p : Trace (leg (blowup G m) H) u v n S) (hn : n = 0) : u = v := by
  cases p with
  | nil => rfl
  | cons q _ => have := hop_pos q.2 q.1.1; omega

theorem project_three (p : Trace (leg (blowup G m) H) u v n S)
    (hn : n ≤ 3) (left : u = x ∨ n ≤ 2) (right : v = y) (hd : Disjoint S F)
    (clone : ∀ a : Copies V m, a ∉ F → a.1 = x.1 → a = x)
    (absent : ∀ a b, a ≠ b → a ∉ F → b ∉ F →
      s(a,b) ∉ tagged (guards G 3 H s(x.1,y.1)) x.2 y.2) :
    dist (G.erase s(x.1,y.1)) unitW ∅ u.1 v.1 ≤ n := by
  induction p with
  | nil => simp [self _ _ (notMem_empty _)]
  | @cons a b c i j U T e q ih =>
    have pos := hop_pos e.2 e.1.1
    obtain ⟨hs,ht⟩ := disjoint_union_left.mp hd
    obtain ⟨ha,hb,_⟩ := hop_info e.2
    have af := disjoint_left.mp hs ha
    have bf := disjoint_left.mp hs hb
    have step : dist (G.erase s(x.1,y.1)) unitW ∅ a.1 b.1 ≤ i := by
      by_cases touch : x.2 ∈ indices s(a,b) ∨ y.2 ∈ indices s(a,b)
      · have sub : record G 3 s(a,b) ⊆ G.erase s(x.1,y.1) := by
          intro r hr
          refine mem_erase.mpr ⟨?_, (record_size ..).1 hr⟩
          intro he
          exact absent a b e.1.1 af bf (mem_filter.mpr
            ⟨mem_filter.mpr ⟨e.1.2,he ▸ hr⟩,touch⟩)
        exact (antitone sub _ _ _ _).trans
          (record_path (x := a) (y := b) (by omega) (project_hops e.2))
      · have h1 : a ≠ x := fun h => touch (.inl (h ▸ (indices_mem a b).1))
        have h2 : b ≠ y := fun h => touch (.inr (h ▸ (indices_mem a b).2))
        have hj : j ≠ 0 := fun h => h2 ((end_of_zero q h).trans right)
        have hleft := left.resolve_left h1
        rcases hop_small e.2 (by omega) with ⟨_,_⟩ | ⟨hi,adj⟩
        · omega
        have g := blowup_adj.mp adj
        have ne : s(a.1,b.1) ≠ s(x.1,y.1) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨aa,_⟩ | ⟨_,bb⟩
          · exact h1 (clone a af aa)
          · exact touch (.inl (by rw [← clone b bf bb]; exact (indices_mem a b).2))
        rw [hi,Nat.cast_one]
        exact edge unitW (notMem_empty _) (notMem_empty _) ⟨g.1,mem_erase.mpr ⟨ne,g.2⟩⟩
    rw [Nat.cast_add]
    exact (tri _ _ _ a.1 b.1 c.1).trans
      (add_le_add step (ih (by omega) (.inr (by omega)) right ht))

end
end VFTEmulators

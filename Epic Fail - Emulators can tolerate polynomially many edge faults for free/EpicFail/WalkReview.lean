import EpicFail.Five

open scoped ENNReal
noncomputable section
namespace EpicFail.Review
variable {V : Type*} {E : Edges V} {x y : V}

def simpleGraph (E : Edges V) (h : ∀ x, s(x,x) ∉ E) : SimpleGraph V where
  Adj u v := s(u,v) ∈ E
  symm := by constructor; intro u v hv; rw [Sym2.eq_swap]; exact hv
  loopless := ⟨h⟩

def length (w : Weight V) {G : SimpleGraph V} (p : G.Walk x y) :=
  (p.edges.map w).sum

def distance (G : SimpleGraph V) (w : Weight V) (x y : V) :=
  ⨅ p : G.Walk x y, length w p

theorem metric_check (hs : ∀ x, s(x,x) ∉ E) (w : Weight V) :
    dist E w x y = distance (simpleGraph E hs) w x y := by
  apply le_antisymm
  · apply le_iInf
    intro p
    induction p with
    | nil => simp [length]
    | @cons u v t h p ih =>
      rw [length,SimpleGraph.Walk.edges_cons,List.map_cons,List.sum_cons]
      exact (triangle E w u v t).trans (add_le_add (direct h) ih)
  · have realize : ∀ a b c, Route E w a b c →
        ∃ p : (simpleGraph E hs).Walk a b, length w p = c := by
      intro a b c r
      induction r with
      | nil => exact ⟨.nil,rfl⟩
      | @step u v z _ h _ ih =>
        obtain ⟨p,rfl⟩ := ih
        change (simpleGraph E hs).Adj u v at h
        exact ⟨.cons h p,by rw [length,SimpleGraph.Walk.edges_cons,List.map_cons,List.sum_cons]; rfl⟩
    apply le_dist
    intro c r
    obtain ⟨p,rfl⟩ := realize x y c r
    exact iInf_le _ p


theorem weight_check (hs : ∀ x, s(x,x) ∉ E) (w : Weight V) (u v : V) :
    update E w s(u,v) = distance (simpleGraph E hs) w u v :=
  metric_check hs w

variable [DecidableEq V] [Fintype V]

/-- A restatement without the custom distance, sampling, blocking or budget predicates.
Every distance is the infimum of the edge-weight sum over ordinary mathlib walks. -/
theorem statement_check (E : Edges V) (hs : ∀ x, s(x,x) ∉ E) (w : Weight V) (f : ℕ) :
    let n := Fintype.card V
    ∃ H ⊆ E, ∃ hH : ∀ x, s(x,x) ∉ H,
      (H.card^3 ≤ 96^3*n^4 ∨ H.card^5 ≤ 96^5*(n^6*f^3) ∨ H.card ≤ 96*n*f) ∧
      ∀ F : Edges V, F ⊆ E → F.card ≤ f →
        let G' := simpleGraph (E \ F) (fun x h => hs x (Finset.mem_sdiff.mp h).1)
        ∃ w' : Weight V, (∀ x y, w' s(x,y) = distance G' w x y) ∧
          ∀ x y, distance G' w x y ≤ distance (simpleGraph H hH) w' x y ∧
            distance (simpleGraph H hH) w' x y ≤ 5 * distance G' w x y := by
  obtain ⟨H,sub,eft,size⟩ := Three.five_emulator E w hs f
  refine ⟨H,sub,fun x h => hs x (sub h),size,?_⟩
  intro F hF hc
  refine ⟨update (E \ F) w,weight_check _ _,?_⟩
  intro a b
  simp only [← metric_check]
  simpa using eft F hF hc a b

end EpicFail.Review

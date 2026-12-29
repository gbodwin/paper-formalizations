import Unlayered.Segments

namespace Unlayered.Product.Config
open Grid SimpleGraph Finset Moves
open scoped Classical
noncomputable section
variable (C : Config) {u v w : C.Node} {A B L : C.Record}

def Forward (u v : C.Node) (L : C.Record) :=
  ∃ w A B, L = A ++ B ∧ C.Internal u w A ∧ C.Across w v B

def Backward (u v : C.Node) (L : C.Record) :=
  ∃ w A B, L = A ++ B ∧ C.Across w u A ∧ C.Internal w v B

def Zigzag (u v : C.Node) (L : C.Record) :=
  ∃ s t A B D, L = A ++ (B ++ D) ∧ C.Across s u A ∧ C.Internal s t B ∧ C.Across t v D

def Regular (u v : C.Node) (L : C.Record) := C.Internal u v L ∨ C.Forward u v L

def Classified (u v : C.Node) (L : C.Record) :=
  C.Regular u v L ∨ ∃ w A B, L = A ++ B ∧ C.Across w u A ∧ C.Regular w v B

theorem prepend (h : C.Internal u v A) (h' : C.Regular v w B) : C.Regular u w (A++B) := by
  rcases h' with h'|⟨t,D,F,rfl,hd,hf⟩
  · exact .inl (C.join h h')
  · exact .inr ⟨t,A++D,F,(List.append_assoc ..).symm,C.join h hd,hf⟩

theorem unmarked (p : C.product.Walk u v)
    (h : C.Classified u v p.edges)
    (hs : ∀ x ∈ p.support.dropLast, ¬ C.Mark x) : C.Regular u v p.edges := by
  rcases h with h|⟨w,A,B,he,hb,_⟩
  · exact h
  have hm := C.across_end hb
  cases p with
  | nil =>
    obtain ⟨_,_,_,_,_,_,hl⟩ := hb
    simp at he
    rw [he.1,List.length_nil] at hl
    omega
  | cons e p =>
    exact (hs _ (by rw [Walk.support_cons,List.dropLast_cons_of_ne_nil p.support_ne_nil]
                    exact List.mem_cons_self) hm).elim

theorem classify {u : C.Node} (p : C.product.Walk u v) (hu : C.Core u) (hv : C.Core v) (hp : p.IsPath)
    (hs : ∀ x ∈ p.support.dropLast.tail, ¬ C.Mark x) : C.Classified u v p.edges := by
  cases p with
  | nil => exact .inl (.inl (C.within_nil hu))
  | @cons u x v e p =>
    obtain ⟨w,hw,a,b,he,ha⟩ := Moves.first p hv
    have hlt : b.length < (Walk.cons e p).length := by
      rw [← he,Walk.length_cons,Walk.length_append];omega
    rw [← he,← Walk.cons_append] at hp
    rw [← he,Walk.support_cons,List.dropLast_cons_of_ne_nil (a.append b).support_ne_nil,
      List.tail_cons,Walk.support_append_eq_support_dropLast_append,
      List.dropLast_append_of_ne_nil b.support_ne_nil] at hs
    have hb : ∀ y ∈ b.support.dropLast, ¬ C.Mark y :=
      fun y hy => hs y (List.mem_append_right _ hy)
    have hq := classify b hw hv hp.of_append_right (fun y hy => hb y (List.mem_of_mem_tail hy))
    have hr := C.unmarked b hq hb
    have hseg : IsMove C.Core (Walk.cons e a) := by
      refine ⟨hu,hw,by simp,?_⟩
      rw [Walk.support_cons,List.dropLast_cons_of_ne_nil a.support_ne_nil,List.tail_cons]
      exact ha
    rw [← he,← Walk.cons_append,Walk.edges_append]
    rcases C.segment _ hp.of_append_left hseg with h|h|h
    · exact .inl (C.prepend h hr)
    · have hm := C.across_end h
      cases b with
      | nil =>
        rw [Walk.edges_nil,List.append_nil]
        exact .inl (.inr ⟨_,[],_,rfl,C.within_nil hu,h⟩)
      | cons e' q =>
        exact (hb _ (by rw [Walk.support_cons,List.dropLast_cons_of_ne_nil q.support_ne_nil]
                        exact List.mem_cons_self) hm).elim
    · exact .inr ⟨w,_,_,rfl,h,hr⟩
termination_by p.length

/-- The four alternatives for a simple nonempty move between input ports.
Stationary segments here have no connector edges. -/
theorem four (p : C.product.Walk u v) (h : IsMove C.Mark p) (hp : p.IsPath) :
    C.Internal u v p.edges ∨ C.Forward u v p.edges ∨
      C.Backward u v p.edges ∨ C.Zigzag u v p.edges := by
  rcases C.classify p (C.mark_core h.1) (C.mark_core h.2.1) hp h.2.2.2 with
    (h|h)|⟨w,A,B,he,hb,h'|⟨t,D,F,rfl,hd,hf⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨w,A,B,he,hb,h'⟩))
  · exact .inr (.inr (.inr ⟨w,t,A,D,F,he,hb,hd,hf⟩))

end
end Unlayered.Product.Config

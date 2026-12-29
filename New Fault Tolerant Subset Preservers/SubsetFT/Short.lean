import SubsetFT.Ties

namespace SubsetFT
open Std Scale
variable {n : Nat} {s t : Fin n} {f : Fault n}
variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {G T R : Rel n} {w : Cost n A}

theorem dagEasy (pos : Positive G w) (out : Out G T w s) (back : InTree G R w t)
    (ord : Forward G) {v} (h : Hard G T R w s t f v) : False := by
  obtain ⟨x,rfl⟩ := hardVertex pos out back (fun _ e => Nat.lt_irrefl _ (ord e))
    (d := true) ⟨fun _ => ord,by simp⟩ h
  have eq := dagMark pos out back ord h (vertexMark x)
  subst v
  obtain ⟨_,q⟩ := h.2.1
  cases q with
  | nil => exact h.2.2.2.1 ⟨0,⟨.nil,fun _ r => r.ge pos⟩,.nil⟩
  | step _ e => exact e.2.2 rfl

theorem dagBridge (pos : Positive G w) (out : Out G T w s) (back : InTree G R w t)
    (ord : Forward G) {B : Edges n}
    (ct : ∀ x y, T x y → (x,y) ∈ B) (cr : ∀ x y, R x y → (x,y) ∈ B)
    (f : Fault n) : ∃ e, Supports G w s t f (e::B) := by
  by_cases h : Relevant G T w s t f
  · obtain ⟨p,hp⟩ := makeTree (G := cut G f) (w := w) (fun _ _ e => pos e.1) s
    exact repair out back pos ct cr h (p := p) (fun _ k => False.elim (dagEasy pos out back ord k)) hp
  · refine ⟨(s,s),?_⟩
    rintro b ⟨d,z,k⟩
    have via : Via G T w s t f := Classical.byContradiction (fun hn => h ⟨⟨_,z⟩,hn⟩)
    obtain ⟨c,r,hc⟩ := via.route z out.1 (L := (s,s)::B)
      (fun x y e => List.mem_cons_of_mem _ (ct x y e))
    exact ⟨_,r,le_trans hc k⟩

/-- A short route certificate only needs a list of the edges used.
Every walk of at most L hops admits such a certificate. -/
def Cheap (G : Rel n) (w : Cost n A) (s t : Fin n) (L : Nat) (f : Fault n) (a : A) :=
  Best (cut G f) w s t a ∧ ∃ D : Edges n, D.length ≤ L ∧ Walk (keep (cut G f) D) w s t a

def risks (D : Edges n) :=
  D.flatMap fun e => [Fault.vertex e.1, Fault.vertex e.2, Fault.edge e.1 e.2]

theorem riskLength (D : Edges n) : (risks D).length = 3*D.length := by
  induction D with
  | nil => rfl
  | cons a D ih =>
    unfold risks at *
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp; omega

theorem outside {D : Edges n} (hf : General true f) (h : f ∉ risks D)
    {a b} (e : (a,b) ∈ D) : live f a b := by
  have ok : f ∉ [Fault.vertex a,Fault.vertex b,Fault.edge a b] :=
    fun k => h (List.mem_flatMap.mpr ⟨_,e,k⟩)
  cases f <;> simp [General,single,live] at * <;> grind

/-- Theorem 33, short replacement stage. Any original outgoing and incoming
trees can be reused. The extra list is linear in the hop cutoff, independent of n. -/
theorem short_stage (pos : Positive G w) (out : Out G T w s) (back : InTree G R w t)
    (ord : Forward G) {B : Edges n}
    (ct : ∀ x y, T x y → (x,y) ∈ B) (cr : ∀ x y, R x y → (x,y) ∈ B)
    (L : Nat) (fs : List (Fault n)) :
    ∃ M : Edges n, M.length ≤ 4*L ∧ ∀ f, f ∈ fs → General true f →
      (∃ a, Cheap G w s t L f a) → Supports G w s t f (M ++ B) := by
  classical
  by_cases any : ∃ f, f ∈ fs ∧ ∃ a, Cheap G w s t L f a
  · obtain ⟨g,_,a,⟨_,D,len,q⟩,least⟩ := minimum fs (Cheap G w s t L)
      (fun _ _ c h => ⟨c,h,fun _ k => h.1.2 k.1.1⟩) any
    let add := fun f => Classical.choose (dagBridge pos out back ord ct cr f)
    refine ⟨D ++ (risks D).map add,?_,?_⟩
    · rw [List.length_append,List.length_map,riskLength]; omega
    rintro f mem hf ⟨b,h⟩
    by_cases hit : f ∈ risks D
    · apply (Classical.choose_spec (dagBridge pos out back ord ct cr f)).more
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨f,hit,rfl⟩))
      · exact List.mem_append_right _ he
    · rintro c ⟨d,r,k⟩
      exact ⟨a,q.mono (fun _ _ e =>
        ⟨⟨e.1.1,List.mem_append_left _ (List.mem_append_left _ e.2)⟩,outside hf hit e.2⟩),
        le_trans (least f mem b h) (le_trans (h.1.2 r) k)⟩
  · exact ⟨[],Nat.zero_le _,fun f mem _ h => False.elim (any ⟨f,mem,h⟩)⟩

/- Extract an actual supporting edge list from a hop-refined walk. -/
omit [Scale A] [LE A] in
theorem support {a} (p : Walk G (refineCost w) s t a) :
    ∃ D : Edges n, D.length = a.hops ∧ Walk (keep G D) (refineCost w) s t a := by
  induction p with
  | nil => exact ⟨[],rfl,.nil⟩
  | @step u v a _ e ih =>
    obtain ⟨D,h,q⟩ := ih
    refine ⟨(u,v)::D,by rw [List.length_cons,h]; rfl,?_⟩
    exact .step (q.mono (fun _ _ k => ⟨k.1,List.mem_cons_of_mem _ k.2⟩)) ⟨e,List.mem_cons_self⟩
end SubsetFT

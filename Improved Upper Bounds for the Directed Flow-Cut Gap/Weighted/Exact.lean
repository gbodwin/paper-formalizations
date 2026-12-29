import Weighted.Rows
namespace Directed.Weighted
open Finset
variable {V E I J Z K : Type} [Fintype V] [LinearOrder V] [Fintype E] [LinearOrder E]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : V → V → Prop) [DecidableRel G]
  (g : Edge.Graph V E) (D : Finset (V × V))

def Exact (M : Index I J Z → Row I J Z) (R : Finset (Finset I)) (K : Type) [Field K] [LinearOrder K] :=
  ∀ w : I → K, (∃ d, Holds M w d) ↔ Box w ∧ Covers R w

def vertexRows : Index V ↥D V → Row V ↥D V :=
  matrix G some (fun j => j.val.1) (fun j => j.val.2)

theorem vertex_exact : Exact (vertexRows G D) (rows G D) K := by
  intro w
  unfold vertexRows
  rw [project,covers_iff]
  have e : lift some w = w := rfl
  rw [e]
  exact and_congr_right fun _ => ⟨fun f a ha => f ⟨a,ha⟩,fun f j => f _ j.property⟩

def split : Edge.Ports g E := ⟨id,g.src,fun _ => rfl⟩
def slot : V ⊕ E → Option E := Sum.elim (fun _ => none) some

@[instance_reducible]
def splitDec : DecidableRel (split g).arc :=
  fun x y => by cases x <;> simp only [Edge.Ports.arc] <;> infer_instance

@[instance_reducible]
def splitOrder (V E : Type) [Fintype V] [LinearOrder V] [Fintype E] [LinearOrder E] :
    LinearOrder (V ⊕ E) :=
  LinearOrder.lift' (Sum.elim (fun x => 2*idx x) (fun y => 2*idx y+1)) (by
    rintro (x|x) (y|y) e <;> simp only [Sum.elim_inl,Sum.elim_inr] at e
    · exact congrArg Sum.inl (inj (by omega))
    · omega
    · omega
    exact congrArg Sum.inr (inj (by omega)))

def edgeRows : Index E ↥D (V ⊕ E) → Row E ↥D (V ⊕ E) :=
  @matrix E ↥D (V ⊕ E) (splitOrder V E).toDecidableEq (split g).arc (splitDec g) slot
    (fun j => .inl j.val.1) (fun j => .inl j.val.2)

theorem exact_far (w : E → K) (a b : V) :
    Far (split g).arc (lift slot w) (.inl a) (.inl b) ↔ Edge.Far g w a b := by
  classical
  let p := split g
  constructor
  · intro h S hs
    have ne : a ≠ b := by
      rintro rfl
      exact one_pos.not_ge (by simpa only [sum_empty] using h ∅ (.refl _) : (1:K) ≤ 0)
    have q := h _ (p.lift hs (T:=S.image p.port) (fun _ ht => mem_image_of_mem _ ht) ne)
    rw [sum_image (show Set.InjOn p.port ↑S from fun _ _ _ _ e => Sum.inr.inj e)] at q
    exact q
  intro h T hs
  have q := h _ (p.project hs (by simp))
  rw [p.payment] at q
  have e : p.price w = lift (slot (V:=V)) w := by
    funext j
    cases j <;> simp [Edge.Ports.price,Edge.Ports.port,p,split,slot,lift,sum_filter]
  rwa [e] at q

theorem edge_exact : Exact (edgeRows g D) (Edge.rows g D) K := by
  intro w
  let _ := splitOrder V E
  let _ := splitDec g
  unfold edgeRows
  rw [Edge.covers_iff]
  have e := project (split g).arc slot (fun j : ↥D => .inl j.val.1) (fun j => .inl j.val.2) w
  refine e.trans ?_
  simp only [exact_far]
  exact and_congr_right fun _ => ⟨fun f a ha => f ⟨a,ha⟩,fun f j => f _ j.property⟩
end Directed.Weighted

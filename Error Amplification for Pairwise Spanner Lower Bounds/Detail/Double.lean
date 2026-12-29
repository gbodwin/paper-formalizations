import Amplification
open SimpleGraph Finset Amplification Amplification.Double
open scoped Classical
namespace Detail
noncomputable section
variable {V : Type} {G : SimpleGraph V}

def other (i : Fin 2) : Fin 2 := ⟨1-i.val,by omega⟩
lemma invert (x : Fin 2) : other (other x) = x := by revert x; decide
lemma distinct (x : Fin 2) : x ≠ other x := by revert x; decide
lemma forced (x y : Fin 2) (h : x ≠ y) : other x = y := by revert x y; decide

def up (G : SimpleGraph V) (p : G.edgeSet × Fin 2) : (graph G).edgeSet :=
  ⟨s((p.1.val.out.1,p.2),(p.1.val.out.2,other p.2)),by
    have h : G.Adj p.1.val.out.1 p.1.val.out.2 := by
      change s(p.1.val.out.1,p.1.val.out.2) ∈ G.edgeSet
      rw [show s(p.1.val.out.1,p.1.val.out.2) = p.1.val from Quot.out_eq _]
      exact p.1.property
    exact ⟨h,distinct _⟩⟩

lemma project (p : G.edgeSet × Fin 2) :
    Sym2.map Prod.fst (up G p).val = p.1.val := Quot.out_eq _

lemma up_bijective (G : SimpleGraph V) : Function.Bijective (up G) := by
  constructor
  · rintro ⟨e,i⟩ ⟨f,j⟩ h
    have eq : e = f := Subtype.ext ((project (e,i)).symm.trans
      ((congrArg (fun p => Sym2.map Prod.fst p.val) h).trans (project (f,j))))
    subst f
    have b := congrArg Subtype.val h
    simp only [up,Sym2.eq_iff,Prod.mk.injEq] at b
    rcases b with ⟨⟨_,rfl⟩,_⟩|⟨⟨a,_⟩,_⟩
    · rfl
    · have ne : G.Adj e.val.out.1 e.val.out.2 := by
        change s(e.val.out.1,e.val.out.2) ∈ G.edgeSet
        rw [show s(e.val.out.1,e.val.out.2) = e.val from Quot.out_eq _]
        exact e.property
      exact (ne.ne a).elim
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have adj : (graph G).Adj x y := he
      let a : G.edgeSet := ⟨s(x.1,y.1),adj.1⟩
      have eq : s(a.val.out.1,a.val.out.2) = s(x.1,y.1) := Quot.out_eq a.val
      rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact ⟨(a,x.2),Subtype.ext (by simp only [up,h₁,h₂,forced _ _ adj.2])⟩
      · exact ⟨(a,y.2),Subtype.ext (by simp only [up,h₁,h₂,forced _ _ adj.2.symm]; exact Sym2.eq_swap)⟩

theorem twice [Fintype V] (G : SimpleGraph V) :
    Fintype.card (V × Fin 2) = Fintype.card V*2 ∧
    (graph G).edgeFinset.card = G.edgeFinset.card*2 := by
  refine ⟨by simp,?_⟩
  have h := Fintype.card_congr (Equiv.ofBijective _ (up_bijective G))
  rw [Fintype.card_prod,Fintype.card_fin] at h
  simpa only [edgeFinset,Set.toFinset_card] using h.symm

def twist (i : Fin 2) (x : V × Fin 2) : V × Fin 2 :=
  if i = 0 then x else (x.1,other x.2)
lemma undo (i : Fin 2) : Function.Involutive (twist (V := V) i) := by
  intro x
  by_cases h : i = 0 <;> simp [twist,h,invert]

def pair (G : SimpleGraph V) (p : (V × V) × Fin 2) :=
  (twist p.2 (tag G p.1.2 p.1.1),(p.1.2,p.2))
def demands (G : SimpleGraph V) (P : Finset (V × V)) :=
  (P ×ˢ (univ : Finset (Fin 2))).image (pair G)

lemma pair_fst (G : SimpleGraph V) (p : (V × V) × Fin 2) :
    (pair G p).1.1 = p.1.1 := by simp [pair,twist,tag]; split <;> rfl

lemma pair_inj (G : SimpleGraph V) : Function.Injective (pair G) := by
  intro p q h
  exact Prod.ext (Prod.ext ((pair_fst G p).symm.trans
    ((congrArg (fun r => r.1.1) h).trans (pair_fst G q)))
    (congrArg (fun r => r.2.1) h)) (congrArg (fun r => r.2.2) h)

lemma twist_onto (x : V) (a b : Fin 2) : ∃ i, twist i (x,a) = (x,b) := by
  by_cases h : a = b
  · exact ⟨0,by simp [twist,h]⟩
  · exact ⟨1,by simp [twist,forced _ _ h]⟩

lemma terminal_iff {W : Type} {x : W} {P : Finset (W × W)} :
    x ∈ terminals P ↔ (∃ p ∈ P, p.1 = x) ∨ (∃ p ∈ P, p.2 = x) := by
  simp only [terminals,mem_union,mem_image]

theorem doubled (G : SimpleGraph V) (P : Finset (V × V)) :
    (demands G P).card = P.card*2 ∧
    (terminals (demands G P)).card = (terminals P).card*2 := by
  have eq : terminals (demands G P) = terminals P ×ˢ (univ : Finset (Fin 2)) := by
    ext x
    constructor
    · intro h
      refine mem_product.mpr ⟨?_,mem_univ _⟩
      rcases terminal_iff.mp h with h|h
      · obtain ⟨p,hp,rfl⟩ := h
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
        rw [pair_fst]
        exact mem_union_left _ (mem_image_of_mem _ (mem_product.mp hq).1)
      · obtain ⟨p,hp,rfl⟩ := h
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
        exact mem_union_right _ (mem_image_of_mem Prod.snd (mem_product.mp hq).1)
    · rcases x with ⟨x,b⟩
      intro h
      rcases mem_union.mp (mem_product.mp h).1 with h|h
      · obtain ⟨⟨u,v⟩,hp,eq⟩ := mem_image.mp h
        change u = x at eq
        subst x
        obtain ⟨i,hi⟩ := twist_onto u (tag G v u).2 b
        exact terminal_iff.mpr (.inl ⟨pair G ((u,v),i),
          mem_image_of_mem _ (mem_product.mpr ⟨hp,mem_univ _⟩),hi⟩)
      · obtain ⟨⟨u,v⟩,hp,eq⟩ := mem_image.mp h
        change v = x at eq
        subst x
        exact terminal_iff.mpr (.inr ⟨pair G ((u,v),b),
          mem_image_of_mem _ (mem_product.mpr ⟨hp,mem_univ _⟩),rfl⟩)
  rw [eq]
  simp [demands,card_image_of_injective _ (pair_inj G)]
def swapHom (G : SimpleGraph V) (i : Fin 2) : graph G →g graph G :=
  ⟨twist i,fun {x y} h => by
    by_cases hi : i = 0
    · simpa only [twist,hi,ite_true]
    · simp only [twist,hi,ite_false]
      exact ⟨h.1,fun e => h.2 ((show Function.Involutive other from invert).injective e)⟩⟩

lemma swapped {x y : V × Fin 2} {e : Sym2 (V × Fin 2)}
    (h : Requires (graph G) x y e) (i : Fin 2) :
    Requires (graph G) (twist i x) (twist i y) (Sym2.map (twist i) e) := by
  obtain ⟨p,hp⟩ := h.1.exists_walk_length_eq_dist
  let F := swapHom G i
  have up : (graph G).dist (twist i x) (twist i y) ≤ (graph G).dist x y :=
    (dist_le (p.map F)).trans_eq ((Walk.length_map ..).trans hp)
  refine ⟨(p.map F).reachable,?_⟩
  intro w hw
  have a : F (twist i x) = x := undo i x
  have b : F (twist i y) = y := undo i y
  have aux {z t : V × Fin 2} (q : (graph G).Walk z t) (hz : z = x) (ht : t = y)
      (hq : q.length ≤ (graph G).dist x y) : e ∈ q.edges := by
    subst z; subst t
    exact h.2 q (le_antisymm hq (dist_le q))
  have he := aux (w.map F) a b ((Walk.length_map ..).trans_le (hw.trans_le up))
  rw [Walk.edges_map] at he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  rw [Sym2.map_map]
  have eq : twist i ∘ ⇑F = id := funext (undo i)
  rw [eq,Sym2.map_id]
  exact hf

theorem both {u v : V} {e : Sym2 V} (h : Requires G u v e) (i : Fin 2) :
    Requires (graph G) (pair G ((u,v),i)).1 (pair G ((u,v),i)).2
      (Sym2.map (twist i) (Sym2.map (tag G v) e)) := by
  have eq : twist i (v,0) = (v,i) := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl <;> rfl
  have a := swapped (Double.required h).1 i
  rw [eq] at a
  exact a
end
end Detail

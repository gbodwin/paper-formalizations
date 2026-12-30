import OriginSplice
set_option autoImplicit false
namespace Bridge.Clean.Origin
open Dye
variable {P V X : Type} {s t : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs xs : List V} {p n T k h D : Nat} {x y z : P × V}

variable {f : P × V → P × Nat} {g : P × V → V × Nat}
  {B : P × Nat → P × Nat → Prop}

/-- Only jumps inside a single proposed fragment on surviving vertices. -/
def Across (E : Edge P V) (f : P × V → P × Nat) (t : Rows P V) (x y : V) :=
  ∃ q, E q x y ∧ inc t q x ∧ inc t q y ∧ f (q,x)=f (q,y)

def Guard (E : Edge P V) (f : P × V → P × Nat) (t : Rows P V) (k : Nat) :=
  ∀ ⦃q x y⦄, E q y x → inc t q x → inc t q y → f (q,x)≠f (q,y) →
    ∀ (l : Nat) (v : Nat → V), l+3≤k → v 0=x → v l=y →
      (∀ i, i<l → Across E f t (v i) (v (i+1))) → False

theorem Guard.thin (a : Guard E f s k) (h : t.Sublist s) : Guard E f t k := by
  intro q x y e i j ne m v b c d w
  apply a e (h.subset i) (h.subset j) ne m v b c d
  intro r z
  obtain ⟨l,p,u,o,y⟩ := w r z
  exact ⟨l,p,h.subset u,h.subset o,y⟩

theorem project (o : Orders E) (free : Free E A k) (h : Lifted f g)
    (guard : Guard E f t k)
    (ref : Refinement E A (induced E (t.map (pair f g))) B Prod.fst Prod.fst) :
    Free (induced E (t.map (pair f g))) B k := by
  intro r m v e limit w
  have all : ∀ i, i<m → Across E f t (v i).1 (v (i+1)).1 := by
    intro i a
    have u := w.step i a
    obtain ⟨p,b,_⟩ := h.decode u.1
    obtain ⟨q,c,_⟩ := h.decode u.2.1
    exact ⟨_,ref.maps u,p,q,b.trans c.symm⟩
  have forbid : ∀ (i j : Nat) (a b : P × Nat), i ≤ j → j ≤ m → j-i+3≤k →
      inc (t.map (pair f g)) a (v i) → inc (t.map (pair f g)) b (v j) →
      a.1=b.1 → a≠b → E b.1 (v j).1 (v i).1 → False := by
    intro i j a b ij jm size ai bj eq ne back
    obtain ⟨p,c,_⟩ := h.decode ai
    obtain ⟨q,d,_⟩ := h.decode bj
    rw [eq] at p c
    apply guard back p q (by rw [c,d];exact ne) (j-i) (fun l => (v (i+l)).1) size rfl
      (by rw [show i+(j-i)=j by omega])
    exact fun l u => all _ (by omega)
  have diff : ∀ i, i<m → (e i).1≠r.1 := by
    intro i a eq
    have ne := w.diff i a
    have b := w.step i a
    rcases ref.blocks ne eq b w.river with l|l
    · have j : i+1≠m := by
        intro same
        have u := b.2.1
        rw [same] at u
        have z := (h.decode u).2.1
        rw [eq] at z
        exact ne (z.symm.trans (h.decode w.river.2.1).2.1)
      apply forbid 0 i r (e i) (by omega) (by omega) (by omega) w.river.1 b.1 eq.symm ne.symm
      rw [eq]
      exact o.trans (ref.maps b |> fun u => eq ▸ u) l
    have j : i≠0 := by
      intro same
      subst i
      have u := b.1
      have z := (h.decode u).2.1
      rw [eq] at z
      exact ne (z.symm.trans (h.decode w.river.1).2.1)
    apply forbid (i+1) m (e i) r (by omega) (by omega) (by omega) b.2.1 w.river.2.1 eq ne
    exact o.trans l (eq ▸ ref.maps b)
  have walk : Walk E A r.1 m (fun i => (v i).1) (fun i => (e i).1) :=
    ⟨w.pos,ref.maps w.river,fun i a => ref.maps (w.step i a),
      fun i a => ref.order (w.prior i a) (diff i a),diff⟩
  apply eliminate o free walk _ limit
  intro i j lt jm eq
  change (e i).1=(e j).1 at eq
  have a := w.step i (by omega)
  have b := w.step j jm
  have ne := w.paths i j lt jm
  rcases ref.blocks ne eq a b with l|l
  · change E (e i).1 (v i).1 (v j).1
    exact o.trans (ref.maps a) (by rw [eq];exact l)
  exact False.elim (forbid (i+1) j (e i) (e j) lt (by omega) (by omega) a.2.1 b.1 eq ne
    (o.trans (ref.maps b) (o.trans l (eq ▸ ref.maps a))))

end Bridge.Clean.Origin

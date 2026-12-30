import OffShortcut
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}

variable {G : List (V × V)} {x y z : V} {r : P} {w : List (V × V)}

def Simple (G : List (V × V)) (x y : V) (w : List (V × V)) :=
  Path G x y w ∧ (x::w.map Prod.snd).Nodup

/-- Consequence of Definition 16 when all ordered pairs are demanded.
Uniqueness lets us test disjointness against any two simple answers. -/
structure IndependentAll (G : List (V × V)) (vs : List V) : Prop where
  serve : ∀ x∈vs, ∀ y∈vs, ∃ w, Simple G x y w
  unique : ∀ x∈vs, ∀ y∈vs, ∀ w u, Simple G x y w → Simple G x y u → w=u
  separate : ∀ x∈vs, ∀ y∈vs, ∀ a∈vs, ∀ b∈vs, (x,y)≠(a,b) →
    ∀ w u, Simple G x y w → Simple G a b u → ∀ e∈w, e∉u

theorem edgeSimple (m : (x,y)∈G) (ne : x≠y) : Simple G x y [(x,y)] :=
  ⟨.step m (.nil _),by simp [ne]⟩

theorem complete (i : IndependentAll G vs) (v : Within G vs)
    (a : x∈vs) (b : y∈vs) (ne : x≠y) : (x,y)∈G := by
  obtain ⟨w,p',nd⟩ := i.serve x a y b
  cases p' with
  | nil => contradiction
  | @step x z y w m t =>
    by_cases eq : y=z
    · subst z;exact m
    have diff : x≠z :=
      fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl e))
    exact False.elim (i.separate x a y b x a z (v _ m).2
      (fun h => eq (Prod.mk.inj h).2) _ _ ⟨.step m t,nd⟩ (edgeSimple m diff)
      _ List.mem_cons_self List.mem_cons_self)

theorem lemma38Counter (hn : 3≤n) {H : Arcs} (v : Within H (List.range n)) :
    ¬IndependentAll H (List.range n) := by
  intro i
  have a := List.mem_range.mpr (show 0<n by omega)
  have b := List.mem_range.mpr (show 1<n by omega)
  have c := List.mem_range.mpr (show 2<n by omega)
  have e := complete i v a b (by decide)
  have g := complete i v b c (by decide)
  have t := complete i v a c (by decide)
  have eq := i.unique _ a _ c _ _ (edgeSimple t (by decide))
    ⟨.step e (.step g (.nil _)),by decide⟩
  contradiction

/-- Every answer path, and not just some answer, encodes every retained
interior incidence in the oracle construction. -/
theorem visits (d : Data E s ps vs) (u : Absolute E) (g : DAG E) (i : inc s r x)
    (j : inc s r y) (w' : Path G x y w)
    (inside : ∀ e∈G, unionNet E e.1 e.2) :
    ∀ z, z∈x::w.map Prod.snd ↔ inc s r z ∧
      ix E s r x ≤ ix E s r z ∧ ix E s r z ≤ ix E s r y := by
  have lift : ∀ {a b l}, Path G a b l → Travel (jumps E) a b l.length := by
    intro a b l route
    induction route with
    | nil => exact .nil _
    | step e _ ih =>
      obtain ⟨q,h⟩ := inside _ e
      exact .step ⟨_,h.1⟩ ih
  induction w' with
  | nil =>
    intro z
    simp only [List.map_nil,List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨i,Nat.le_refl _,Nat.le_refl _⟩
    rintro ⟨h,a,b⟩
    exact (d.compareIx h i b).resolve_right (fun p' => Nat.not_le_of_lt (d.rise p') a)
  | @step x z y l m t ih =>
    obtain ⟨q,h⟩ := inside _ m
    have eq := canonical d u g i j h.1 (lift t)
    subst q
    have k' := (d.sys.support h.1).2
    have step := Hop.unit d h
    change ix E s r z = ix E s r x + 1 at step
    have zy : ix E s r z ≤ ix E s r y := by
      have f : ∀ {b c n}, Travel (E r) b c n → ix E s r b ≤ ix E s r c := by
        intro b c n a
        induction a with
        | nil => exact Nat.le_refl _
        | step e _ t => exact Nat.le_trans (Nat.le_of_lt (d.rise e)) t
      exact f (follow d u g k' j (lift t))
    intro a
    rw [List.mem_cons,List.map_cons]
    change a=x ∨ a∈z::l.map Prod.snd ↔ _
    rw [ih k' j]
    constructor
    · rintro (rfl|⟨e,b,c⟩)
      · exact ⟨i,by omega,by omega⟩
      exact ⟨e,by omega,c⟩
    rintro ⟨e,b,c⟩
    rcases d.compareIx i e b with eq|p'
    · exact .inl eq.symm
    have := d.rise p'
    exact .inr ⟨e,by omega,c⟩
end Bridge.Clean.Offline

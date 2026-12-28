import Folklore
import Exact
namespace BH
open Sample
variable {V : Type} {E : V → V → Prop} {G : Graph V} {h : V → ℕ}

structure Priced (G : Graph V) (E : V → V → Prop) (P : V → ℤ) : Prop where
  edge : ∀ {u v c}, G u v c → E u v ∧ P v = P u + c
  cost : ∀ {u v}, E u v → ∃ c, G u v c

variable {P : V → ℤ} {u v : V} {m : ℕ} {w : ℤ}

theorem telescopes (b : Priced G E P) (p : Walk G u v w m) :
    Directed E u v m ∧ P v = P u + w := by
  induction p with
  | nil => exact ⟨.nil _,by simp⟩
  | cons e _ ih =>
    have he := b.edge e
    exact ⟨.cons he.1 ih.1,by omega⟩

theorem path_cost (b : Priced G E P) (p : Directed E u v m) :
    ∃ w, Walk G u v w m ∧ P v = P u + w := by
  induction p with
  | nil => exact ⟨0,.nil _,by simp⟩
  | cons e _ ih =>
    obtain ⟨c,he⟩ := b.cost e
    obtain ⟨w,hw,hw'⟩ := ih
    have := (b.edge he).2
    exact ⟨_,.cons he hw,by omega⟩

theorem shortest_price (b : Priced G E P) (p : Directed E u v m) :
    ∃ w, Shortest G u v w ∧ P v = P u + w := by
  obtain ⟨w,a,hp⟩ := path_cost b p
  exact ⟨w,⟨⟨m,a⟩,fun c _ q => by have := (telescopes b q).2; omega⟩,hp⟩

theorem priced_shortcuts (b : Priced G E P) {H D} (sol : Shortcut E H D) :
    Exact G H D := by
  constructor
  · intro e he
    obtain ⟨n,a⟩ := sol.1 _ he
    obtain ⟨c,hc,_⟩ := shortest_price b a
    exact ⟨c,hc⟩
  intro x y c a
  obtain ⟨m,p⟩ := a.1
  obtain ⟨dir,hc⟩ := telescopes b p
  obtain ⟨l,hl,q⟩ := sol.2 x y ⟨_,dir⟩
  have aux {u v k} (r : Directed (fun a b => E a b ∨ (a,b) ∈ H) u v k) :
      ∃ w, Walk (Aug G H) u v w k ∧ P v = P u + w := by
    induction r with
    | nil => exact ⟨0,.nil _,by simp⟩
    | @cons i j t k e _ ih =>
      obtain ⟨w,hp,ht⟩ := ih
      rcases e with e|e
      · obtain ⟨d,hd⟩ := b.cost e
        have := (b.edge hd).2
        exact ⟨_,.cons (.inl hd) hp,by omega⟩
      · obtain ⟨_,hij⟩ := sol.1 _ e
        obtain ⟨d,hd,eq⟩ := shortest_price b hij
        change P j = P i + d at eq
        exact ⟨_,.cons (.inr ⟨(i,j),e,Or.inl ⟨rfl,rfl⟩,hd⟩) hp,by omega⟩
  obtain ⟨w,hw,hw'⟩ := aux q
  rw [show c = w by omega]
  exact ⟨l,hl,hw⟩

def unit (E : V → V → Prop) : Graph V := fun u v w => (E u v ∨ E v u) ∧ w=1

def Layered (E : V → V → Prop) (h : V → ℕ) : Prop := ∀ ⦃u v⦄, E u v → h v = h u + 1

theorem unit_walk (lay : Layered E h) (p : Walk (unit E) u v w m) :
    (h v : ℤ) ≤ h u + w ∧ ((h v : ℤ) = h u + w → Directed E u v m) := by
  induction p with
  | nil => exact ⟨by simp,fun _ => .nil _⟩
  | cons e _ ih =>
    rcases e with ⟨e|e,rfl⟩
    · have := lay e
      exact ⟨by omega,fun _ => .cons e (ih.2 (by omega))⟩
    · have := lay e
      exact ⟨by omega,by intro; omega⟩

theorem unit_min (lay : Layered E h) (p : Directed E u v m) :
    Shortest (unit E) u v m ∧ h v = h u + m := by
  have a : Walk (unit E) u v m m ∧ h v = h u + m := by
    induction p with
    | nil => exact ⟨.nil _,rfl⟩
    | cons e _ ih =>
      have := lay e
      rw [Nat.cast_add,Nat.cast_one,add_comm (_:ℤ) 1]
      exact ⟨.cons ⟨.inl e,rfl⟩ ih.1,by omega⟩
  exact ⟨⟨⟨m,a.1⟩,fun _ _ q => by have := (unit_walk lay q).1; omega⟩,a.2⟩

theorem unit_transfer (lay : Layered E h) {H D} (sol : Exact (unit E) H D) :
    ∃ K : Finset (V × V), K.card ≤ 2*H.card ∧ Shortcut E K D := by
  classical
  let K := (H ∪ H.image Prod.swap).filter fun e => ∃ m, Directed E e.1 e.2 m
  refine ⟨K,?_,fun _ he => (Finset.mem_filter.mp he).2,?_⟩
  · apply (Finset.card_filter_le _ _).trans
    exact (Finset.card_union_le _ _).trans (by have : (H.image Prod.swap).card ≤ H.card := Finset.card_image_le; omega)
  have aux {u v w m} (a : Walk (Aug (unit E) H) u v w m) :
      (h v : ℤ) ≤ h u + w ∧ ((h v : ℤ) = h u + w →
        Directed (fun x y => E x y ∨ (x,y) ∈ K) u v m) := by
    induction a with
    | nil => exact ⟨by simp,fun _ => .nil _⟩
    | @cons i j t w c m e _ ih =>
      rcases e with ⟨he|he,rfl⟩|⟨e,hx,hor,⟨⟨_,p⟩,_⟩⟩
      · have := lay he
        exact ⟨by omega,fun _ => .cons (.inl he) (ih.2 (by omega))⟩
      · have := lay he
        exact ⟨by omega,by intro; omega⟩
      · have hu := unit_walk lay p
        refine ⟨by omega,fun eq => .cons (.inr ?_) (ih.2 (by omega))⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_,_,hu.2 (by omega)⟩
        rcases hor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inl hx
        · exact .inr (Finset.mem_image.mpr ⟨e,hx,rfl⟩)
  rintro s t ⟨m,pm⟩
  obtain ⟨sh,ht⟩ := unit_min lay pm
  obtain ⟨k,hk,q⟩ := sol.2 _ _ _ sh
  exact ⟨k,hk,(aux q).2 (by omega)⟩
end BH
#print axioms BH.priced_shortcuts
#print axioms BH.unit_transfer

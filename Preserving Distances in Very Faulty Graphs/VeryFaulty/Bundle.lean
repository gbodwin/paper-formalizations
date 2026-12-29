import VeryFaulty.Matching
set_option synthInstance.maxSize 4096
namespace VeryFaulty.Unit
open Finset Sum Corridor

structure Rich {V R : Type} (E : Edges V) (x y : R → V) (l g k : ℕ) : Prop where
  clean : Clean E
  sep : Separated E x y l
  route : ∀ r, Walk E one (x r) (y r) l
  cost : ∀ H ⊆ E, H.card < k → ∃ r, Far H (x r) (y r) (l+g)

namespace Bundle
variable {V R C U : Type} {l g k : ℕ} (M : Matching C R U)
    (E : Edges V) (x y : R → V)
abbrev Place (U C V : Type) := (U ⊕ U) ⊕ C × V
abbrev Link (C R : Type) := Bool × C × R
abbrev N (U C V R : Type) (g : ℕ) := Node (Place U C V) (Link C R) g
abbrev left (i : U) : N U C V R g := inl (inl (inl i))
abbrev right (j : U) : N U C V R g := inl (inl (inr j))
abbrev inside (c : C) (v : V) : N U C V R g := inl (inr (c,v))

def layer : Links (Place U C V) (Link C R) where
  src
    | (false,c,r) => inl (inl (M.left c r))
    | (true,c,r) => inr (c,y r)
  dst
    | (false,c,r) => inr (c,x r)
    | (true,c,r) => inl (inr (M.right c r))
  useD _ := True
  turn
    | inr (c,v), inr (d,w) => c = d ∧ (v,w) ∈ E
    | _,_ => False

variable [Fintype U] [Fintype C] [Fintype R] [Fintype V]
noncomputable abbrev graph (g : ℕ) := Corridor.graph (layer M E x y) g

theorem short (hg : 0 < g) (c : C) (r : R) (p : Walk E one (x r) (y r) l) :
    Walk (graph M E x y g) one (left (M.left c r)) (right (M.right c r)) (g+1+l+(g+1)) := by
  let B := layer M E x y
  have middle : Walk (graph M E x y g) one (inside c (x r)) (inside c (y r)) l := by
    apply walk_map p (inside c)
    intro v w e
    exact (mem B).mpr ⟨rfl,e⟩
  exact ((along B hg (false,c,r) trivial).append middle).append (along B hg (true,c,r) trivial)

variable [DecidableEq V] [DecidableEq R] [DecidableEq U] [DecidableEq C]
def portion (H : Edges (N U C V R g)) (c : C) := restrict (inside c) H E

omit [Fintype R] [Fintype V] [DecidableEq V] [DecidableEq R] [DecidableEq U] [DecidableEq C] in
theorem lower (sep : Separated E x y l) (r : R) :
    ∃ p, Feasible E one p ∧ (∀ i, p (x i) = 0) ∧ (∀ i, p (y i) = l) := by
  obtain ⟨p,hp,_,_,a,b,d⟩ := core_potential (g := 0) sep r r (by simpa [Far] using sep r r)
  exact ⟨p,hp,fun i => Nat.eq_zero_of_le_zero (a i),fun i => by
    have := d (y i); have := b i; omega⟩

omit [DecidableEq V] [DecidableEq R] [DecidableEq U] [DecidableEq C] in
theorem sep_out (sep : Separated E x y l) (r : R) :
    Separated (graph M E x y g) left right (g+1+l+(g+1)) := by
  obtain ⟨p,hp,a,b⟩ := lower E x y sep r
  let z : Place U C V → ℕ := Sum.elim (Sum.elim (fun _ => 0) (fun _ => g+1+l+(g+1)))
    (fun v => g+1+p v.2)
  have h : Feasible (graph M E x y g) one (interpolate (layer M E x y) z) := by
    apply Corridor.extend
    · rintro (_|⟨c,v⟩) (_|⟨d,w⟩) he <;> simp only [layer] at he
      have := hp he.2
      simp only [one] at this; simp only [z,Sum.elim_inr]; omega
    · rintro ⟨_|_,c,i⟩ _ <;> simp [layer,z,a,b]; omega
  intro i j d w
  simpa [left,right,interpolate,z] using potential h w

omit [Fintype U] [Fintype V] [Fintype R] in
theorem small (H : Edges (N U C V R g)) (hc : H.card < Fintype.card C * k) :
    ∃ c, (portion E H c).card < k := by
  by_contra! bad
  have ex (c : C) : Nonempty (Fin k ↪ ↥(portion E H c)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using bad c)
  let f (c) := Classical.choice (ex c)
  let u (p : C × Fin k) := ((inside p.1 (f p.1 p.2).val.1,inside p.1 (f p.1 p.2).val.2) :
    N U C V R g × N U C V R g)
  have hi : Function.Injective u := by
    rintro ⟨c,i⟩ ⟨d,j⟩ e
    simp only [u,inside,inl.injEq,inr.injEq,Prod.mk.injEq] at e
    obtain ⟨⟨rfl,a⟩,_,b⟩ := e
    exact congrArg (Prod.mk c) ((f c).injective (Subtype.ext (Prod.ext a b)))
  have hs : univ.image u ⊆ H := by
    intro a h
    obtain ⟨⟨c,i⟩,_,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp (f c i).property).2
  have := card_le_card hs
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_prod,Fintype.card_fin] at this
  omega

theorem shield (sep : Separated E x y l) (H : Edges (N U C V R g))
    (sub : H ⊆ graph M E x y g) (c : C) (r : R)
    (far : Far (portion E H c) (x r) (y r) (l+g)) :
    Far H (left (M.left c r)) (right (M.right c r)) (g+1+l+(g+1)+g) := by
  classical
  obtain ⟨p,hp,a,b⟩ := lower E x y sep r
  have sep' : Separated (portion E H c) x y l :=
    fun i j d w => sep i j d (w.mono (filter_subset _ _))
  obtain ⟨q,hq,hx,hy,hl,hr,hcap⟩ := core_potential sep' r r far
  let A := fun i => if M.left c r = i then 0 else g
  let B := fun j => if M.right c r = j then g else 0
  let offset := fun d => if ∃ i, M.left c r = M.left d i then 0 else g
  let f := fun d v => if d = c then q v else p v + offset d
  have bound (d : C) (i : R) :
      f d (x i) ≤ A (M.left d i) ∧ A (M.left d i) ≤ g ∧
      l + B (M.right d i) ≤ f d (y i) ∧ f d (y i) ≤ l+g := by
    by_cases e : d = c
    · subst d
      have al := hl i; have ar := hr i; have cap := hcap (y i)
      simp only [f,A,B,ite_true]
      by_cases eq : r = i
      · subst i; simp [hx,hy]
      have no : M.left c r ≠ M.left c i := fun h => eq (M.induced c r c i r h rfl).2.1.symm
      have no' : M.right c r ≠ M.right c i := fun h => eq (M.induced c r c r i rfl h).2.2.symm
      simp only [ite_eq_right no,ite_eq_right no']; omega
    simp only [f,ite_eq_right e,a,b,A,B,offset]
    by_cases has : ∃ j, M.left c r = M.left d j
    · obtain ⟨j,h⟩ := has
      have no : M.right c r ≠ M.right d i := fun u => e (M.induced c r d j i h u).1
      rw [ite_eq_left (show ∃ j, M.left c r = M.left d j from ⟨j,h⟩),ite_eq_right no]
      split <;> omega
    have no : M.left c r ≠ M.left d i := fun u => has ⟨i,u⟩
    rw [ite_eq_right no,ite_eq_right has]
    split <;> omega
  let z : Place U C V → ℕ := Sum.elim (Sum.elim A (fun j => g+1+l+(g+1)+B j))
    (fun v => g+1+f v.1 v.2)
  let D := layer M E x y
  let K : Links (Place U C V) (Link C R) :=
    {D with turn := fun v w => D.turn v w ∧ (inl v,inl w) ∈ H}
  have incl : H ⊆ Corridor.graph K g := by
    rintro ⟨v|v,w|w⟩ e <;> have h := sub e <;> rw [graph,mem] at h <;> rw [mem]
    · exact ⟨h,e⟩
    all_goals exact h
  have hf : Feasible (Corridor.graph K g) one (interpolate K z) := by
    apply Corridor.extend
    · rintro (_|⟨d,v⟩) (_|⟨d',w⟩) he <;> simp only [K,D,layer] at he <;> try exact (False.elim he.1)
      obtain ⟨⟨rfl,h⟩,hh⟩ := he
      simp only [z,Sum.elim_inr,f]
      split
      next e =>
        subst d
        have := hq (show (v,w) ∈ portion E H c from mem_filter.mpr ⟨h,hh⟩)
        simp only [one] at this; omega
      have := hp h; simp only [one] at this; omega
    · rintro ⟨_|_,d,i⟩ _ <;> have := bound d i <;>
        simp only [K,D,layer,z,Sum.elim_inl,Sum.elim_inr] <;> omega
  intro d w
  simpa [left,right,interpolate,z,A,B] using potential hf (w.mono incl)

theorem inner (rich : Rich E x y l g k) (r : R) (hg : 0 < g) :
    Inner (graph M E x y g) left right (g+1+l+(g+1)) (g) (Fintype.card C * k) := by
  refine ⟨?_,sep_out M E x y rich.sep r,?_⟩
  · apply Corridor.clean
    · rintro (_|⟨d,v⟩) (_|⟨d',w⟩) a b <;> simp only [layer] at a b
      exact rich.clean a.2 b.2
    · rintro ⟨_|_,d,i⟩ _ <;> simp [layer]
  intro H sub hc
  obtain ⟨c,hs⟩ := small E H hc
  obtain ⟨i,far⟩ := rich.cost _ (filter_subset _ _) hs
  exact ⟨_,_,short M E x y hg c i (rich.route i),shield M E x y rich.sep H sub c i far⟩
end Bundle
end VeryFaulty.Unit

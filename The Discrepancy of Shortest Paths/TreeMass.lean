import HalfMass
import PathDiscrepancy.ArcPaths
import PathDiscrepancy.TreeLower
import PathDiscrepancy.LeafScores

/- A rooted star with one new pendant per old vertex. The endpoint
   involution pairs each original vertex with its pendant. -/
namespace PathDiscrepancy.HalfMass
open Ordered Leaves PathDiscrepancy.Tree Shortcuts
variable {X : Type*}

def star (r i j : X) := i ≠ j ∧ (i = r ∨ j = r)

theorem rootStar (r : X) : ∃ b, Rooted (star r) r b := by
  classical
  apply rooted (fun _ _ h => ⟨h.1.symm,h.2.symm⟩)
  intro i
  by_cases e : i = r
  · subst i
    exact ⟨[r],⟨⟨rfl,rfl,.singleton _⟩,by simp⟩,fun _ hp => single hp.1 hp.2⟩
  refine ⟨[i,r],⟨⟨rfl,rfl,List.isChain_cons_cons.mpr ⟨⟨e,.inr rfl⟩,.singleton _⟩⟩,
    by simp [e]⟩,?_⟩
  rintro p ⟨h,nd⟩
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h.1
  cases t with
  | nil => exact (e (Option.some.inj h.2.1)).elim
  | cons j t =>
    obtain ⟨adj,chain⟩ := List.isChain_cons_cons.mp h.2.2
    have eq := adj.2.resolve_left e
    subst j
    have rest : route (star r) r r (r::t) := ⟨rfl,by simpa using h.2.1,chain⟩
    rw [single rest nd.tail]

theorem rootLink {a : X → X → Prop} {r : X} {b : X → List X} (g : Rooted a r b) :
    ∃ c, Rooted (link a) (core r) c := by
  have first (x : X) : ∃! p, route (link a) (core x) (core r) p ∧ p.Nodup := by
    refine ⟨(b x).map core,⟨push (g.path x),(g.simple x).map
      (fun _ _ e => congrArg Prod.fst e)⟩,?_⟩
    rintro q ⟨hq,nq⟩
    obtain ⟨p,hp,rfl⟩ := only_core hq nq
    rw [g.only x p hp (List.Nodup.of_map _ nq)]
  apply rooted (symmetric g.sym)
  rintro ⟨x,_|_⟩
  · exact first x
  change ∃! p, route (link a) (tip x) (core r) p ∧ p.Nodup
  obtain ⟨p,⟨hp,np⟩,uni⟩ := first x
  obtain ⟨t,et⟩ := List.head?_eq_some_iff.mp hp.1
  have fresh : tip x ∉ p := by
    obtain ⟨q,_,eq⟩ := only_core hp np
    rw [← eq]
    simp [tip,core]
  refine ⟨tip x :: p,⟨?_,List.nodup_cons.mpr ⟨fresh,np⟩⟩,?_⟩
  · rw [et] at hp ⊢
    exact ⟨rfl,by rw [List.getLast?_cons_cons]; exact hp.2.1,
      List.isChain_cons_cons.mpr ⟨rfl,hp.2.2⟩⟩
  rintro z ⟨hz,nz⟩
  obtain ⟨q,rfl,hq⟩ := from_tip (by simp [tip,core]) hz
  rw [uni q ⟨hq,nz.tail⟩]

variable [DecidableEq X]

def colour (r : X) (x : X × Bool) : Bool := if x.1 = r then x.2 else !x.2

theorem bip (r : X) (x y : X × Bool) (h : link (star r) x y) : colour r x ≠ colour r y := by
  rcases x with ⟨x,_|_⟩ <;> rcases y with ⟨y,_|_⟩ <;> simp [link,core,star] at h
  · rcases h with ⟨ne,rfl|rfl⟩
    · simp [colour,Ne.symm ne]
    · simp [colour,ne]
  · subst x; simp [colour]
  · subst y; simp [colour]

def toggle (X : Type*) : X × Bool ≃ X × Bool where
  toFun x := (x.1,!x.2)
  invFun x := (x.1,!x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem family [Fintype X] (r : X) (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    let a := link (star r)
    (∃ b, Rooted a (core r) b) ∧ (∀ x y, a x y → colour r x ≠ colour r y) ∧
    ∃ (w : X × Bool → X × Bool → R) (T : X × Bool → X × Bool → List (X × Bool)),
      System a w T ∧ Mass T ∧
      ∀ x y, Directed.UniqueShortest (Directed.oriented a) (fun e => w e.1 e.2)
        x (pairs (T x y)) y ∧ Directed.vertices (pairs (T x y)) y = T x y := by
  obtain ⟨_,h⟩ := rootStar r
  obtain ⟨b,g⟩ := rootLink h
  have reach (x y : X × Bool) : Reach (link (star r)) x y :=
    Reach.trans ⟨_,g.path x⟩ ⟨_,route_reverse g.sym (g.path y)⟩
  obtain ⟨w,hw,T,H,_⟩ := tie_break (a := link (star r)) (w := fun _ _ => (1:R))
    (fun _ _ _ => zero_lt_one) (fun _ _ => rfl) reach
  have opp (x : X × Bool) : colour r x ≠ colour r (toggle X x) := by
    simp only [colour,toggle,Equiv.coe_fn_mk]
    by_cases e : x.1 = r <;> simp [e]
  exact ⟨⟨b,g⟩,bip r,w,T,⟨g.sym,hw.sym,hw.pos,H⟩,
    balanced _ (bip r) _ opp T (fun x y => (H x y).1) (fun x y => (H x y).2.1),
    fun x y => ⟨Directed.shortest_arcs hw.pos (H x y),(Directed.to_arcs (H x y).1).2⟩⟩

end PathDiscrepancy.HalfMass

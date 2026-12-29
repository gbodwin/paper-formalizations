import ReachabilityPreservers.Dominators
import ReachabilityPreservers.Condensation

namespace ReachabilityPreservers.Jump
open Finset
variable {α : Type*} [DecidableEq α]

/-- Paint a chain only until a previously painted label, then reuse its tail.
The second component counts label visits including the final pointer test. -/
def paint (M : Finset α) : List α → Finset α × ℕ
  | [] => (M,1)
  | a :: t =>
    if a ∈ M then (M,1)
    else let u := paint M t; (insert a u.1,u.2+1)

def Closed (p : α → List α) (M : Finset α) : Prop :=
  ∀ a ∈ M, ∀ z ∈ p a, z ∈ M

variable {p : α → List α} {M : Finset α}
omit [DecidableEq α] in
theorem tail_excludes (a : α) (t : List α) (v : Valid p (a::t)) : a ∉ t := by
  intro h
  obtain ⟨l,w,eq⟩ := List.mem_iff_append.mp h
  have eq1 := v [] a t rfl
  have eq2 := v (a::l) a w (by simp [eq])
  have z := congrArg List.length (eq1.trans eq2.symm)
  rw [eq,List.length_append,List.length_cons] at z
  omega

theorem paint_spec (c : Closed p M) (x : List α) (vx : Valid p x) :
    Closed p (paint M x).1 ∧ (∀ a, a ∈ (paint M x).1 ↔ a ∈ M ∨ a ∈ x) ∧
    (paint M x).2 + M.card = (paint M x).1.card + 1 := by
  induction x with
  | nil => exact ⟨c,by simp [paint],by simp [paint,add_comm]⟩
  | cons a t ih =>
    have eq := vx [] a t rfl
    obtain ⟨closed,mem,card⟩ := ih (vx.drop 1)
    rw [paint]
    split
    next h =>
      refine ⟨c,fun b => ⟨fun y => .inl y,?_⟩,by simp [add_comm]⟩
      rintro (r|r)
      · exact r
      rcases List.mem_cons.mp r with rfl|y
      · exact h
      exact c _ h _ (eq ▸ y)
    next h =>
      have abs : a ∉ (paint M t).1 := by
        rw [mem]
        exact not_or.mpr ⟨h,tail_excludes _ _ vx⟩
      simp only
      refine ⟨?_,fun b => by rw [mem_insert,mem,List.mem_cons]; tauto,?_⟩
      · intro b hb z hz
        rcases mem_insert.mp hb with rfl|y
        · exact mem_insert_of_mem ((mem _).mpr (.inr (eq.symm ▸ hz)))
        exact mem_insert_of_mem (closed b y z hz)
      · rw [card_insert_of_notMem abs]; omega

def mark : Finset α → List (List α) → Finset α × ℕ
  | M, [] => (M,0)
  | M, x::xs =>
    let u := paint M x
    let z := mark u.1 xs
    (z.1,u.2+z.2)

theorem mark_spec (c : Closed p M) (L : List (List α)) (h : ∀ x ∈ L, Valid p x) :
    (∀ a, a ∈ (mark M L).1 ↔ a ∈ M ∨ ∃ x ∈ L, a ∈ x) ∧
    (mark M L).2 + M.card = (mark M L).1.card + L.length := by
  induction L generalizing M with
  | nil => simp [mark]
  | cons x xs ih =>
    obtain ⟨u,v,w⟩ := paint_spec c x (h _ (by simp))
    obtain ⟨z,b⟩ := ih u (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    simp only [mark,List.length_cons]
    refine ⟨fun a => ?_,by omega⟩
    rw [z,v]
    simp [or_assoc]

variable {V : Type*} [DecidableEq V] {rank : V → ℕ} {G P : Graph V} {b : ℕ}

noncomputable def marked (G P : Graph V) (rank : V → ℕ) (b : ℕ) (s : V) :=
  mark ∅ ((P.filter (fun z => z.1 = s)).toList.map (fun z => chain G s rank b z.2))

theorem marked_spec (dag : Ranked G rank) (width : ∀ v, rank v < 2^b) (s : V) :
    (∀ e, e ∈ (marked G P rank b s).1 ↔ ∃ z ∈ P, z.1 = s ∧ Requires G z e) ∧
    (marked G P rank b s).2 ≤ G.card + (P.filter (fun z => z.1 = s)).card := by
  let L := (P.filter (fun z => z.1 = s)).toList.map (fun z => chain G s rank b z.2)
  have u (x) (hx : x ∈ L) : Valid (fun e : V × V => chain G s rank b e.1) x := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact (chain_spec dag width s _).1
  obtain ⟨h,t⟩ := mark_spec (M := ∅) (by intro a ha; simp at ha) L u
  have eq (e) : e ∈ (mark ∅ L).1 ↔ ∃ z ∈ P, z.1 = s ∧ Requires G z e := by
    rw [h]
    simp only [notMem_empty,false_or]
    constructor
    · rintro ⟨x,hx,r⟩
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      obtain ⟨p,q⟩ := mem_filter.mp (mem_toList.mp hz)
      exact ⟨z,p,q,by simpa only [← q] using ((chain_spec dag width s z.2).2.2 e).mp r⟩
    · rintro ⟨z,p,q,r⟩
      refine ⟨_,List.mem_map.mpr ⟨z,mem_toList.mpr (mem_filter.mpr ⟨p,q⟩),rfl⟩,?_⟩
      rw [(chain_spec dag width s z.2).2.2,← q]
      exact r
  have sub : (mark ∅ L).1 ⊆ G := by
    intro e he
    obtain ⟨_,_,_,r⟩ := (eq e).mp he
    exact r.parts.2.1
  refine ⟨eq,?_⟩
  change (mark ∅ L).2 ≤ _
  simp only [card_empty,add_zero] at t
  rw [t]
  apply Nat.add_le_add (card_le_card sub)
  simp [L]

noncomputable def detect (G P : Graph V) (rank : V → ℕ) (b : ℕ) (S : Finset V) :=
  S.biUnion fun s => (marked G P rank b s).1

theorem detect_spec (dag : Ranked G rank) (width : ∀ v, rank v < 2^b)
    (S : Finset V) (src : ∀ z ∈ P, z.1 ∈ S) :
    detect G P rank b S = blocked G P ∧
    ∑ s ∈ S, (marked G P rank b s).2 ≤ S.card * G.card + P.card := by
  constructor
  · ext e
    rw [detect,mem_biUnion,mem_blocked]
    constructor
    · rintro ⟨s,_,h⟩
      obtain ⟨z,hz,_,r⟩ := ((marked_spec dag width s).1 e).mp h
      exact ⟨r.parts.2.1,fun p => r.2 (p.2 z hz r.1)⟩
    · rintro ⟨_,n⟩
      by_contra hn
      apply n
      refine ⟨erase_subset _ _,fun z hz r => ?_⟩
      exact Classical.byContradiction fun t => hn ⟨z.1,src z hz,
        ((marked_spec dag width z.1).1 e).mpr ⟨z,hz,rfl,r,t⟩⟩
  apply (sum_le_sum (s := S) (fun s _ => (marked_spec (P := P) dag width s).2)).trans
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    ← card_eq_sum_card_fiberwise (f := Prod.fst) (s := P) (t := S) (fun z hz => src z hz)]

end ReachabilityPreservers.Jump

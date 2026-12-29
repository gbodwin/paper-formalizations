import Unlayered.Product
import Unlayered.Preservers
namespace Unlayered.Subdivision
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ} {u v s t : V}
abbrev E (G : SimpleGraph V) := ↥(edges G)
abbrev Node (G : SimpleGraph V) (k : ℕ) := V ⊕ (E G × Fin k)

def slot (k : ℕ) (e : E G) : ℕ → Node G k
  | 0 => .inl e.val.out.1
  | j+1 => if h : j < k then .inr (e,⟨j,h⟩) else .inl e.val.out.2

def link (k : ℕ) (e : E G) (j : ℕ) := s(slot k e j,slot k e (j+1))
def Rel (G : SimpleGraph V) (k : ℕ) (x y : Node G k) :=
  ∃ e : E G, ∃ j ≤ k, x = slot k e j ∧ y = slot k e (j+1)
def subdiv (G : SimpleGraph V) (k : ℕ) := fromRel (Rel G k)

theorem ends (e : E G) : s(e.val.out.1,e.val.out.2) = e.val := by rw [Sym2.mk,e.val.out_eq]
theorem adj (e : E G) : G.Adj e.val.out.1 e.val.out.2 := by
  rw [← mem_edgeSet,ends];exact (in_edges G _).mp e.property

theorem step (k : ℕ) (h : G.Adj u v) :
    ∃ p : (subdiv G k).Walk (.inl u) (.inl v), p.length = k+1 := by
  let e : E G := ⟨s(u,v),(in_edges G _).mpr h⟩
  have path := Product.Config.trace_walk (G := subdiv G k) (slot k e) (k+1) (by
    intro j hj
    apply (fromRel_adj ..).mpr
    refine ⟨?_,.inl ⟨e,j,by omega,rfl,rfl⟩⟩
    cases j with
    | zero =>
      simp only [slot]
      split
      · simp
      · exact fun he => (adj e).ne (Sum.inl.inj he)
    | succ j =>
      rw [slot,slot,dite_eq_left (show j < k by omega)]
      split
      · intro he;have := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj he)).2;simp at this
      · simp)
  rw [slot,slot,dite_eq_right (lt_irrefl k)] at path
  rcases Sym2.eq_iff.mp (show s(e.val.out.1,e.val.out.2) = s(u,v) from ends e) with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [hx,hy] at path;exact path
  · rw [hx,hy] at path;obtain ⟨p,hp⟩ := path;exact ⟨p.reverse,by simpa using hp⟩

theorem expand (k : ℕ) (p : G.Walk s t) :
    ∃ q : (subdiv G k).Walk (.inl s) (.inl t), q.length = p.length*(k+1) := by
  induction p with
  | nil => exact ⟨.nil,by simp⟩
  | cons e _ ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨r,hr⟩ := step k e
    exact ⟨r.append q,by rw [Walk.length_append,hr,hq,Walk.length_cons,Nat.succ_mul,add_comm]⟩

variable (d : E G) (b : Fin (k+1)) (s : V)

def Reach (u : V) (n : ℕ) := ∃ p : G.Walk s u, d.val ∉ p.edges ∧ p.length*(k+1) ≤ n
  -- The cut index determines the extension length through its type.
def Side (e : E G) (j n : ℕ) :=
  (∃ p : G.Walk s e.val.out.1, d.val ∉ p.edges ∧ p.length*(k+1)+j ≤ n ∧ (e = d → j ≤ b.val)) ∨
  (∃ p : G.Walk s e.val.out.2, d.val ∉ p.edges ∧ p.length*(k+1)+(k+1-j) ≤ n ∧ (e = d → b.val < j))

def Lift : Node G k → ℕ → Prop
  | .inl u,n => Reach (k := k) d s u n
  | .inr (e,j),n => Side d b s e (j.val+1) n

theorem extend {x y : V} (e : G.Adj x y) (he : s(x,y) ≠ d.val) (n : ℕ)
    (p : G.Walk s x) (hp : d.val ∉ p.edges) (h : p.length*(k+1)+(k+1) ≤ n) :
    Reach (k := k) d s y n := by
  refine ⟨p.append e.toWalk,?_,?_⟩
  · simp [Adj.toWalk,hp,Ne.symm he]
  · simpa [Nat.succ_mul] using h

theorem slot_iff (e : E G) (j n : ℕ) (hj : j ≤ k+1) :
    Lift d b s (slot k e j) n ↔ Side d b s e j n := by
  cases j with
  | zero =>
    rw [slot,Lift]
    constructor
    · rintro ⟨p,hp,hn⟩;exact .inl ⟨p,hp,hn,fun _ => Nat.zero_le _⟩
    · rintro (⟨p,hp,hn,_⟩|⟨p,hp,hn,he⟩)
      · exact ⟨p,hp,hn⟩
      · apply extend d s (adj e).symm _ n p hp hn
        rw [Sym2.eq_swap,ends]
        exact fun h => Nat.not_lt_zero _ (he (Subtype.ext h))
  | succ j =>
    by_cases hh : j < k
    · rw [slot,dite_eq_left hh,Lift]
    have : j = k := by omega
    subst j
    rw [slot,dite_eq_right (lt_irrefl k),Lift]
    constructor
    · rintro ⟨p,hp,hn⟩;exact .inr ⟨p,hp,by omega,fun _ => b.isLt⟩
    · rintro (⟨p,hp,hn,he⟩|⟨p,hp,hn,_⟩)
      · apply extend d s (adj e) _ n p hp hn
        rw [ends]
        exact fun h => b.isLt.not_ge (he (Subtype.ext h))
      · exact ⟨p,hp,by omega⟩

theorem across (e : E G) {j n : ℕ} (hj : j ≤ k)
    (hne : link k e j ≠ link k d b.val) :
    (Lift d b s (slot k e j) n → Lift d b s (slot k e (j+1)) (n+1)) ∧
    (Lift d b s (slot k e (j+1)) n → Lift d b s (slot k e j) (n+1)) := by
  have h : e = d → j ≠ b.val := fun eq hj' => hne (by rw [eq,hj'])
  simp only [slot_iff d b s e j _ (by omega),slot_iff d b s e (j+1) _ (by omega)]
  constructor <;> rintro (⟨p,hp,ht,he⟩|⟨p,hp,ht,he⟩)
  · exact .inl ⟨p,hp,by omega,fun eq => by have := h eq;have := he eq;omega⟩
  · exact .inr ⟨p,hp,by omega,fun eq => by have := he eq;omega⟩
  · exact .inl ⟨p,hp,by omega,fun eq => by have := he eq;omega⟩
  · exact .inr ⟨p,hp,by omega,fun eq => by have := h eq;have := he eq;omega⟩

theorem track {x y : Node G k} (q : (subdiv G k).Walk x y)
    (h : link k d b.val ∉ q.edges) (n : ℕ) (hl : Lift d b s x n) :
    Lift d b s y (n+q.length) := by
  induction q generalizing n with
  | nil => exact hl
  | @cons x z y a q ih =>
    rw [Walk.edges_cons,List.mem_cons,not_or] at h
    rw [Walk.length_cons,← add_assoc,add_right_comm]
    apply ih h.2
    rcases ((fromRel_adj ..).mp a).2 with ⟨e,j,hj,rfl,rfl⟩|⟨e,j,hj,rfl,rfl⟩
    · exact (across d b s e hj (Ne.symm h.1)).1 hl
    · exact (across d b s e hj (by unfold link;rw [Sym2.eq_swap];exact Ne.symm h.1)).2 hl

theorem amplification (p : G.Walk s t)
    (hu : ∀ q : G.Walk s t, q.length ≤ p.length → q = p) (he : d.val ∈ p.edges)
    (q : (subdiv G k).Walk (.inl s) (.inl t)) (h : link k d b.val ∉ q.edges) :
    p.length*(k+1)+(k+1) ≤ q.length := by
  have hl : Lift d b s (.inl s) 0 := ⟨.nil,by simp,by simp⟩
  have ht := track d b s q h 0 hl
  rw [zero_add,Lift] at ht
  obtain ⟨r,hr,hn⟩ := ht
  have hh : p.length < r.length := lt_of_not_ge fun h' => hr ((hu r h').symm ▸ he)
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right _ hh).trans hn

theorem sparse (G : SimpleGraph V) (k : ℕ) (hk : 0 < k) :
    Fintype.card (Node G k) = Fintype.card V + (edges G).card*k ∧
    (edges (subdiv G k)).card ≤ (edges G).card*(k+1) ∧
    (edges (subdiv G k)).card ≤ 2*Fintype.card (Node G k) := by
  have he : Fintype.card (Node G k) = Fintype.card V + (edges G).card*k := by
    simp [Node,E,Fintype.card_sum,Fintype.card_prod]
  let f (a : E G × Fin (k+1)) := link k a.1 a.2.val
  have hsub : edges (subdiv G k) ⊆ univ.image f := by
    intro e hm
    induction e using Sym2.ind with
    | _ x y =>
      rw [in_edges,mem_edgeSet] at hm
      rcases ((fromRel_adj ..).mp hm).2 with ⟨a,j,hj,rfl,rfl⟩|⟨a,j,hj,rfl,rfl⟩
      · exact mem_image.mpr ⟨(a,⟨j,by omega⟩),mem_univ _,rfl⟩
      · exact mem_image.mpr ⟨(a,⟨j,by omega⟩),mem_univ _,Sym2.eq_swap ..⟩
  have h := (card_le_card hsub).trans card_image_le
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at h
  exact ⟨he,h,by rw [he];linarith [Nat.le_mul_of_pos_right (edges G).card hk]⟩
end
end Unlayered.Subdivision

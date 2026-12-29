import Restoration.Meter

/-! A measured min-plus expression for the constrained distance on page 16.
One register stores an optional real and one counts work done on the distance
queries. A fixed number of additions, comparisons and membership tests remains
outside this counter. -/

namespace Restoration.Ordered
open Finset
noncomputable section

abbrev Cost := Option ℝ × ℕ
abbrev Lengths := ℝ → Prop

def Exact (c : Cost) (P : Lengths) : Prop :=
  (∀ a, c.1 = some a → P a) ∧ ∀ a, P a → ∃ b, c.1 = some b ∧ b ≤ a

def choose (a b : Cost) : Cost :=
  ((match a.1, b.1 with
  | none, q => q
  | q, none => q
  | some u, some v => some (min u v)), a.2 + b.2)

def join (a : Cost) (w : ℝ) (b : Cost) : Cost :=
  ((match a.1, b.1 with
  | some u, some v => some (u + w + v)
  | _, _ => none), a.2 + b.2)

variable {a b : Cost} {P Q : Lengths}

theorem Exact.congr (h : Exact a P) (eq : ∀ d, P d ↔ Q d) : Exact a Q :=
  ⟨fun d e => (eq d).mp (h.1 d e),fun d q => h.2 d ((eq d).mpr q)⟩

theorem Exact.choose (ha : Exact a P) (hb : Exact b Q) :
    Exact (Ordered.choose a b) (fun d => P d ∨ Q d) := by
  constructor
  · intro d e
    simp only [Ordered.choose] at e
    cases h : a.1 with
    | none => rw [h] at e; exact .inr (hb.1 _ e)
    | some u =>
      rw [h] at e
      cases k : b.1 with
      | none => rw [k] at e; cases e; exact .inl (ha.1 _ h)
      | some v =>
        rw [k] at e
        change some (min u v) = some d at e
        rcases le_total u v with le | le
        · rw [min_eq_left le] at e; cases e; exact .inl (ha.1 _ h)
        · rw [min_eq_right le] at e; cases e; exact .inr (hb.1 _ k)
  · intro d h
    simp only [Ordered.choose]
    rcases h with hp | hq
    · obtain ⟨u,eq,l⟩ := ha.2 d hp
      rw [eq]
      cases b.1 with
      | none => exact ⟨_,rfl,l⟩
      | some v => exact ⟨_,rfl,(min_le_left _ _).trans l⟩
    · obtain ⟨v,eq,l⟩ := hb.2 d hq
      rw [eq]
      cases a.1 with
      | none => exact ⟨_,rfl,l⟩
      | some u => exact ⟨_,rfl,(min_le_right _ _).trans l⟩

theorem Exact.join (ha : Exact a P) (hb : Exact b Q) (w : ℝ) :
    Exact (Ordered.join a w b) (fun d => ∃ u v, P u ∧ Q v ∧ d = u + w + v) := by
  constructor
  · intro d e
    simp only [Ordered.join] at e
    cases h : a.1 with
    | none => rw [h] at e; contradiction
    | some u =>
      rw [h] at e
      cases k : b.1 with
      | none => rw [k] at e; contradiction
      | some v =>
        rw [k] at e
        exact ⟨u,v,ha.1 _ h,hb.1 _ k,(Option.some.inj e).symm⟩
  · rintro _ ⟨u,v,p,q,rfl⟩
    obtain ⟨s,h,l⟩ := ha.2 _ p
    obtain ⟨t,k,m⟩ := hb.2 _ q
    simp only [Ordered.join,h,k]
    exact ⟨_,rfl,add_le_add (add_le_add l le_rfl) m⟩

variable {V E : Type} {G : Graph V E} {x y : V} {e b₀ : E}
abbrev Table (V : Type) := V → V → Cost
abbrev Routes (V : Type) := V → V → Lengths

def via (G : Graph V E) (e : E) (L R : Table V) (x y : V) : Cost :=
  choose (join (L x (G.src e)) (G.w e) (R (G.dst e) y))
         (join (L x (G.dst e)) (G.w e) (R (G.src e) y))

def Splice (G : Graph V E) (e : E) (L R : Routes V) (x y : V) : Lengths :=
  fun d => ∃ u v, Step G e u v ∧ ∃ a c, L x u a ∧ R v y c ∧ d = a + G.w e + c

def Solves (T : Table V) (P : Routes V) := ∀ x y, Exact (T x y) (P x y)

theorem via_spec {L R : Table V} {U W : Routes V} (l : Solves L U) (r : Solves R W)
    (G : Graph V E) (e : E) : Solves (via G e L R) (Splice G e U W) := by
  intro x y
  unfold via
  apply (Exact.choose ((l _ _).join (r _ _) _) ((l _ _).join (r _ _) _)).congr
  intro d
  unfold Splice
  rw [orientations]

theorem via_work {L R : Table V} {s t : ℕ} (l : ∀ x y, (L x y).2 = s)
    (r : ∀ x y, (R x y).2 = t) (G : Graph V E) (e : E) (x y : V) :
    (via G e L R x y).2 = (s+t)+(s+t) := by
  simp only [via,choose,join,l,r]

variable [DecidableEq E] {F : Finset E}

def Free (G : Graph V E) (F : Finset E) (x y : V) : Lengths :=
  fun d => ∃ S, Walk G x y d S ∧ Disjoint S F

def Uses (G : Graph V E) (F : Finset E) (e : E) (x y : V) : Lengths :=
  fun d => ∃ S, Walk G x y d S ∧ Disjoint S F ∧ e ∈ S

theorem uses_iff (ok : e ∉ F) (d : ℝ) :
    Splice G e (Free G F) (Free G F) x y d ↔ Uses G F e x y d := by
  constructor
  · rintro ⟨u,v,s,a,c,⟨A,p,hp⟩,⟨B,q,hq⟩,rfl⟩
    refine ⟨_,(p.append s.single).append q,?_,by simp⟩
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hp,by simpa using ok⟩,hq⟩
  · rintro ⟨S,w,h,hit⟩
    obtain ⟨u,v,a,c,A,B,s,p,q,l,eq⟩ := w.split hit
    rw [eq,disjoint_union_left,disjoint_insert_left] at h
    exact ⟨u,v,s,a,c,⟨_,p,h.1⟩,⟨_,q,h.2.2⟩,l⟩

/-- Exact lengths of walks split at their first F-edge b. The generating
edge may occur anywhere, including both before and after that split. -/
def Forced (G : Graph V E) (F : Finset E) (x y : V) (e b : E) : Lengths :=
  fun d => b ∈ F ∧ ∃ u v a c P Q, Step G b u v ∧ Walk G x u a P ∧ Disjoint P F ∧
    Walk G v y c Q ∧ d = a + G.w b + c ∧ e ∈ P ∪ insert b Q

theorem same_case (hb : b₀ ∈ F) (d : ℝ) :
    Splice G b₀ (Free G F) (Free G ∅) x y d ↔ Forced G F x y b₀ b₀ d := by
  constructor
  · rintro ⟨u,v,s,a,c,⟨P,p,hp⟩,⟨Q,q,_⟩,eq⟩
    exact ⟨hb,u,v,a,c,P,Q,s,p,hp,q,eq,by simp⟩
  · rintro ⟨_,u,v,a,c,P,Q,s,p,hp,q,eq,_⟩
    exact ⟨u,v,s,a,c,⟨_,p,hp⟩,⟨_,q,by simp⟩,eq⟩

theorem orders (hb : b₀ ∈ F) (ne : b₀ ≠ e) (d : ℝ) :
    (Splice G b₀ (Free G F) (Uses G ∅ e) x y d ∨
      Splice G b₀ (Uses G F e) (Free G ∅) x y d) ↔ Forced G F x y e b₀ d := by
  constructor
  · rintro (⟨u,v,s,a,c,⟨P,p,hp⟩,⟨Q,q,_,hit⟩,eq⟩ | ⟨u,v,s,a,c,⟨P,p,hp,hit⟩,⟨Q,q,_⟩,eq⟩)
    · exact ⟨hb,u,v,a,c,P,Q,s,p,hp,q,eq,mem_union_right _ (mem_insert_of_mem hit)⟩
    · exact ⟨hb,u,v,a,c,P,Q,s,p,hp,q,eq,mem_union_left _ hit⟩
  · rintro ⟨_,u,v,a,c,P,Q,s,p,hp,q,eq,hit⟩
    rcases mem_union.mp hit with ep | er
    · exact .inr ⟨u,v,s,a,c,⟨_,p,hp,ep⟩,⟨_,q,by simp⟩,eq⟩
    exact .inl ⟨u,v,s,a,c,⟨_,p,hp⟩,⟨_,q,by simp,(mem_insert.mp er).resolve_left ne.symm⟩,eq⟩

theorem threshold (d : ℝ) :
    Base G F x y d e b₀ ↔ ∃ r, Forced G F x y e b₀ r ∧ r < d := by
  constructor
  · rintro ⟨hb,u,v,a,c,P,Q,s,p,hp,q,lt,hit⟩
    exact ⟨_,⟨hb,u,v,a,c,P,Q,s,p,hp,q,rfl,hit⟩,lt⟩
  · rintro ⟨_,⟨hb,u,v,a,c,P,Q,s,p,hp,q,rfl,hit⟩,lt⟩
    exact ⟨hb,u,v,a,c,P,Q,s,p,hp,q,lt,hit⟩

end
end Restoration.Ordered


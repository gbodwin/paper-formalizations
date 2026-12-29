import DynamicSpanners.Refresh
namespace DynamicSpanners

inductive Plan
  | base (d : ℕ)
  | layer (s t d : ℕ) (rest : Plan)

namespace Plan
variable {V : Type*} [LinearOrder V] [Fintype V]

def State (V : Type*) : Plan → Type _
  | base _ => Graph V
  | layer _ _ _ r => List (Graph V) × State V r

def start : (p : Plan) → State V p
  | base _ => (∅ : Graph V)
  | layer _ t _ r => (List.replicate t (∅ : Graph V), r.start)

def input : (p : Plan) → State V p → Graph V
  | base _ , g => g
  | layer _ _ _ _, (gs,_) => combine gs

def Fits : Plan → ℕ → Prop
  | base _, _ => True
  | layer s t d r, D => D ≤ t * s ∧ r.Fits (t*d)

def Valid : (p : Plan) → State V p → Prop
  | base _, _ => True
  | layer s t d r, (gs,q) =>
    Packed s gs ∧ gs.length = t ∧ r.Valid q ∧ r.input q = remnant d gs

noncomputable def update : (p : Plan) → State V p → Graph V → State V p
  | base _, _, g => g
  | layer s _ d r, (gs,q), g =>
    let hs := refresh s gs g
    (hs, r.update q (remnant d hs))

def Good (S : ℕ → Finset V) : (p : Plan) → State V p → Prop
  | base d, g => Hits g (S d) d
  | layer _ _ d r, (gs,q) => (∀ g ∈ gs, Hits g (S d) d) ∧ r.Good S q

def output (m b : Mode) (S : ℕ → Finset V) : (p : Plan) → State V p → Graph V
  | base d, g => bottom b d (S d) g
  | layer _ _ d r, (gs,q) => emitAll m (S d) gs ∪ r.output m b S q

def budget (m b : Mode) (n : ℕ) (z : ℕ → ℕ) : Plan → ℕ
  | base d => b.cost n (z d) + n*d
  | layer _ t d r => t * m.cost n (z d) + r.budget m b n z

/-- Total number of arc edits passed to all levels, including the bottom. -/
def traffic : (p : Plan) → State V p → State V p → ℕ
  | base _, g, h => edits g h
  | layer _ _ _ r, (gs,q), (hs,w) => edits (combine gs) (combine hs) + r.traffic q w

def factor : Plan → ℕ
  | base _ => 1
  | layer _ _ _ r => 1 + 4*r.factor

theorem initial (p : Plan) : p.Valid (p.start (V := V)) ∧ p.input (p.start (V := V)) = ∅ := by
  induction p with
  | base => exact ⟨trivial,rfl⟩
  | layer s t d r ih =>
    have h : Packed s (List.replicate t (∅ : Graph V)) ∧
        remnant d (List.replicate t (∅ : Graph V)) = ∅ ∧
        combine (List.replicate t (∅ : Graph V)) = ∅ := by
      induction t with
      | zero => exact ⟨trivial,rfl,rfl⟩
      | succ t ht =>
        have de : Degree (∅ : Graph V) s := by intro x; simp [out]
        have be : B d (∅ : Graph V) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          rintro ⟨x,y⟩ e
          have := B_sub d (∅ : Graph V) (u := x) (v := y) (.inl e)
          simp [Adj] at this
        rw [List.replicate_succ, Packed, combine]
        refine ⟨⟨de,by simp,ht.1⟩,?_,by simp [ht.2.2]⟩
        change B d (∅ : Graph V) ∪ remnant d _ = ∅
        rw [be, ht.2.1, Finset.empty_union]
    exact ⟨⟨h.1,List.length_replicate,ih.1,ih.2.trans h.2.1.symm⟩,h.2.2⟩

theorem remnant_degree (d : ℕ) (gs : List (Graph V)) :
    Degree (remnant d gs) (gs.length * d) := by
  induction gs with
  | nil => intro x; simp [remnant, combine, out]
  | cons g gs ih =>
    intro x
    have eq : out (remnant d (g :: gs)) x = out (B d g) x ∪ out (remnant d gs) x := by
      change out (B d g ∪ remnant d gs) x = _
      ext; simp [out]
    rw [eq, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add (B_degree d g x) (ih x))

theorem advance {p : Plan} {q : State V p} {D : ℕ} (fit : p.Fits D)
    (valid : p.Valid q) (g : Graph V) (deg : Degree g D) :
    p.Valid (p.update q g) ∧ p.input (p.update q g) = g ∧
    p.traffic q (p.update q g) ≤ p.factor * edits (p.input q) g := by
  induction p generalizing D g with
  | base => exact ⟨trivial,rfl,by simp [traffic,update,input,factor]⟩
  | layer s t d r ih =>
    obtain ⟨gs,w⟩ := q
    obtain ⟨cap,fit⟩ := fit
    obtain ⟨pack,len,v,eq⟩ := valid
    obtain ⟨a,l,c,b⟩ := refresh_spec g pack (by
      rw [len]; exact fun x => (deg x).trans cap) d
    have small := remnant_degree d (refresh s gs g)
    rw [l,len] at small
    obtain ⟨vv,ee,bb⟩ := ih fit v _ small
    refine ⟨⟨a,l.trans len,vv,ee⟩,c,?_⟩
    rw [eq] at bb
    simp only [traffic,update,input,factor,c,Nat.add_mul,Nat.one_mul]
    apply Nat.add_le_add_left
    apply bb.trans
    rw [Nat.mul_comm 4 r.factor, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ b

theorem correctness {p : Plan} {q : State V p} (m b : Mode) (mb : b.k ≤ m.k)
    {S : ℕ → Finset V} (v : p.Valid q) (h : p.Good S q) :
    Sub (p.output m b S q) (p.input q) ∧ Covers m.k (p.input q) (p.output m b S q) ∧
    (p.output m b S q).card ≤ p.budget m b (Fintype.card V) (fun d => (S d).card) := by
  induction p with
  | base d =>
    obtain ⟨s,c,a⟩ := bottom_spec b d (S d) q h
    refine ⟨s,?_,a⟩
    intro x y e
    obtain ⟨i,le,w⟩ := c e
    exact ⟨i,le.trans mb,w⟩
  | layer s t d r ih =>
    obtain ⟨gs,w⟩ := q
    obtain ⟨_,len,v,eq⟩ := v
    obtain ⟨h,h'⟩ := h
    obtain ⟨a,c,z⟩ := ih v h'
    rw [eq] at a c
    have u := grouped m d (S d) h
    rw [len] at u
    exact ⟨sub_union u.left (a.trans u.right),splice u.cover c,
      (Finset.card_union_le ..).trans (Nat.add_le_add u.size z)⟩

theorem dynamic {p : Plan} {q : State V p} (fit : p.Fits (Fintype.card V))
    (v : p.Valid q) (g : Graph V) (m b : Mode) (mb : b.k ≤ m.k)
    {S : ℕ → Finset V} (h : p.Good S (p.update q g)) :
    p.Valid (p.update q g) ∧ p.input (p.update q g) = g ∧
    p.traffic q (p.update q g) ≤ p.factor * edits (p.input q) g ∧
    Spanner m.k g (p.output m b S (p.update q g)) ∧
    (p.output m b S (p.update q g)).card ≤
      p.budget m b (Fintype.card V) (fun d => (S d).card) := by
  obtain ⟨a,e,t⟩ := advance fit v g (fun _ => Finset.card_le_univ _)
  obtain ⟨s,c,z⟩ := correctness m b mb a h
  rw [e] at s c
  exact ⟨a,e,t,adjacency s c,z⟩

end Plan
end DynamicSpanners

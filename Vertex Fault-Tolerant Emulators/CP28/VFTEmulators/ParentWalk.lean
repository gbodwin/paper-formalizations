import VFTEmulators.RecordedRoute
namespace VFTEmulators.Inter
open Finset Live
open scoped Classical
noncomputable section
variable {V B : Type} {S : Graph V} {k : ℕ}
  (D : View B S k) {u j : ℕ} {p l r : Word B} {e : Sym2 B} {a : Tag S k}

variable [DecidableEq V] [DecidableEq B] {x y : B}

theorem supportMap (π : B → V) (p : Word B) :
    support id (p.map (projectEdge π)) = support π p := by
  induction p with
  | nil => simp [support]
  | cons e p ih =>
    have z : parents id (projectEdge π e) = parents π e := by
      rw [projectEdge,parents_pair]
      rfl
    unfold support at *
    rw [List.map_cons,List.toFinset_cons,List.toFinset_cons,biUnion_insert,biUnion_insert,z,ih]

omit [DecidableEq V] [DecidableEq B] in
theorem follow (t : Travel D.G x p y) :
    ∃ l : List V, l.length = p.length ∧ (D.π x :: l).getLast? = some (D.π y) ∧
      chainEdges (D.π x :: l) = p.map (projectEdge D.π) := by
  induction t with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | @cons x z y p _ _ ih =>
    obtain ⟨l,len,last,eq⟩ := ih
    refine ⟨D.π z :: l,by simp [len],?_,?_⟩
    · simpa using last
    rw [List.map_cons,proj_pair,← eq]
    rfl

def Local (b : ℕ) (g : List (Sym2 V)) :=
  ∀ a ∈ D.G, ∀ e ∈ D.G, ∀ x ∈ a, x ∈ e →
    bucket b g (D.π x) (projectEdge D.π a) = bucket b g (D.π x) (projectEdge D.π e)

omit [DecidableEq B] in
theorem locality {b : ℕ} {g h : List (Sym2 V)} (pre : h <+: g) (loc : Local D b g)
    (t : Travel D.G x p y) (sub : ∀ e ∈ p, projectEdge D.π e ∈ h)
    {l : List V} (eq : chainEdges (D.π x :: l) = p.map (projectEdge D.π)) :
    localAt b h (D.π x :: l) := by
  induction t generalizing l with
  | nil =>
    cases l with
    | nil => intro a c u v w z; have len := congrArg List.length z; simp at len; omega
    | cons => simp [chainEdges] at eq
  | @cons x z y p adj path ih =>
    rw [List.map_cons,proj_pair] at eq
    cases l with
    | nil => simp [chainEdges] at eq
    | cons v l =>
      obtain ⟨edge,tail⟩ := List.cons.inj (show s(D.π x,v)::chainEdges (v::l) = _ from eq)
      have same : v = D.π z := by
        rcases Sym2.eq_iff.mp edge with t|t
        · exact t.2
        exact t.2.trans t.1
      subst v
      have rest := ih (fun a m => sub a (List.mem_cons_of_mem _ m)) tail
      intro a c i j k hq
      cases a with
      | cons => exact rest _ _ _ _ _ (List.cons.inj hq).2
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at hq
        obtain ⟨rfl,rfl,rfl⟩ := hq
        cases p with
        | nil => simp [chainEdges] at tail
        | cons e p =>
          obtain ⟨w,rfl,m,_⟩ := path.front
          rw [List.map_cons,proj_pair] at tail
          have ee := (List.cons.inj
            (show s(D.π z,k)::chainEdges (k::c) = _ from tail)).1
          rw [ee,← proj_pair,← proj_pair]
          have a := sub s(x,z) (by simp)
          have q := sub s(z,w) (by simp)
          rw [← bucket_stable pre a (by rw [proj_pair];simp),
              ← bucket_stable pre q (by rw [proj_pair];simp)]
          exact loc _ adj.2 _ m.2 z (by simp) (by simp)

omit [DecidableEq B] in
theorem chain {h : List (Sym2 V)} {l : List V}
    (m : ∀ a ∈ chainEdges l, a ∈ h) (no : ∀ x, s(x,x) ∉ chainEdges l) :
    l.IsChain (Adj h.toFinset) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      have front : s(x,y) ∈ chainEdges (x::y::l) := List.mem_cons_self
      have tail : ∀ a ∈ chainEdges (y::l), a ∈ chainEdges (x::y::l) :=
        fun _ h => List.mem_cons_of_mem _ h
      exact List.isChain_cons_cons.mpr ⟨⟨fun eq => no x (by rw [← eq] at front ⊢;exact front),
        List.mem_toFinset.mpr (m _ front)⟩,ih (fun a h => m _ (tail _ h))
          (fun z h => no z (tail _ h))⟩
end
end VFTEmulators.Inter

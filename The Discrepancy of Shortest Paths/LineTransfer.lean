import PathDiscrepancy.Keys
import PathDiscrepancy.Upper
import PathDiscrepancy.Shatter
import Mathlib.Data.List.Chain

namespace PathDiscrepancy.LineTransfer
open Finset Edges
universe u
variable {V : Type u} [DecidableEq V] {P : Finset (List V)} {p q : List V}

omit [DecidableEq V] in
theorem snoc (x y : V) (s : List V) :
    edges (s ++ [x,y]) = edges (s ++ [x]) ++ [s(x,y)] := by
  induction s with
  | nil => simp [edges,key,pairs]
  | cons z s ih =>
    cases s with
    | nil => simp [edges,key,pairs]
    | cons a t =>
      change key (z,a) :: edges ((a::t) ++ [x,y]) =
        (key (z,a) :: edges ((a::t) ++ [x])) ++ _
      rw [ih]
      rfl

omit [DecidableEq V] in
theorem reverse_edges (p : List V) : edges p.reverse = (edges p).reverse := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases p with
    | nil => simp [edges,pairs]
    | cons y t =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc]
      change edges (t.reverse ++ [y,x]) = (key (x,y) :: edges (y::t)).reverse
      rw [snoc,List.reverse_cons]
      rw [List.reverse_cons] at ih
      simp [ih,key]

theorem intersection (h : Undirected P) (hp : p ∈ P) (hq : q ∈ P) :
    retain (edges q).toFinset (edges p) = edges (retain q.toFinset p) := by
  let a := edges (retain q.toFinset p)
  let b := retain (edges q).toFinset (edges p)
  have sub : a <:+: edges p := (pairs_infix (h.1.segment p hp q hq)).map key
  have incl : a ⊆ edges q := by
    have s : edges (retain p.toFinset q) <:+: edges q :=
      (pairs_infix (h.1.segment q hq p hp)).map key
    unfold a
    rcases h.2 p hp q hq with e|e
    · rw [e]; exact s.subset
    · rw [e,reverse_edges]; exact fun _ m => s.subset (List.mem_reverse.mp m)
  have ab : a <:+: b := by
    have u := retain_infix (edges q).toFinset sub
    have eq : retain (edges q).toFinset a = a := List.filter_eq_self.mpr
      (fun _ m => decide_eq_true (List.mem_toFinset.mpr (incl m)))
    rw [eq] at u
    exact u
  have back : b.toFinset ⊆ a.toFinset := by
    intro e he
    obtain ⟨t,u⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp t
    obtain ⟨l,r⟩ := uses_ends ((mem_row q z).mp (of_decide_eq_true u))
    have step := retain_infix q.toFinset ((pair_mem z p).mp hz)
    have w : [z.1,z.2] <:+: retain q.toFinset p := by simpa [retain,l,r] using step
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,(pair_mem _ _).mpr w,rfl⟩)
  have nb : b.Nodup := (Edges.simple (h.1.simple p hp)).filter _
  have na := nb.sublist ab.sublist
  exact (ab.eq_of_length_le (by
    rw [← List.toFinset_card_of_nodup nb, ← List.toFinset_card_of_nodup na]
    exact card_le_card back)).symm

theorem unoriented (h : Undirected P) : Undirected (P.image edges) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact Edges.simple (h.1.simple _ hp)
  · intro r hr t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    rw [intersection h hp hq]
    exact (pairs_infix (h.1.segment p hp q hq)).map key
  · intro r hr t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    rw [intersection h hp hq,intersection h hq hp]
    rcases h.2 p hp q hq with e|e
    · exact Or.inl (congrArg edges e)
    · exact Or.inr ((congrArg edges e).trans (reverse_edges _))

omit [DecidableEq V] in
theorem skip (p : List V) (a r : List (V × V)) (h : pairs p = a ++ r) :
    ∃ l q, p = l ++ q ∧ pairs q = r := by
  induction a generalizing p with
  | nil => exact ⟨[],p,rfl,h⟩
  | cons e a ih =>
    match p with
    | [] => simp [pairs] at h
    | [_] => simp [pairs] at h
    | x::y::t =>
      obtain ⟨l,q,b,c⟩ := ih (y::t) (List.cons.inj h).2
      exact ⟨x::l,q,congrArg (List.cons x) b,c⟩

omit [DecidableEq V] in
theorem bridge (p : List V) (e f : V × V) (z b : List (V × V))
    (h : pairs p = e::(z ++ f::b)) :
    ∃ m r, p = e.1 :: (m ++ f.2::r) ∧
      pairs (e.1 :: (m ++ [f.2])) = e :: (z ++ [f]) := by
  induction z generalizing p e with
  | nil =>
    match p with
    | [] => simp [pairs] at h
    | [_] => simp [pairs] at h
    | [_,_] => simp [pairs] at h
    | x::y::w::t =>
      obtain ⟨rfl,h'⟩ := List.cons.inj h
      obtain ⟨rfl,_⟩ := List.cons.inj h'
      exact ⟨[y],t,rfl,rfl⟩
  | cons d z ih =>
    match p with
    | [] => simp [pairs] at h
    | [_] => simp [pairs] at h
    | [_,_] => simp [pairs] at h
    | x::y::w::t =>
      obtain ⟨rfl,h'⟩ := List.cons.inj h
      obtain ⟨rfl,_⟩ := List.cons.inj h'
      obtain ⟨m,r,e₁,e₂⟩ := ih (y::w::t) (y,w) h'
      exact ⟨y::m,r,congrArg (List.cons x) e₁,congrArg (List.cons (x,y)) e₂⟩

def arc (seg : V → V → List V) (e f : V × V) :=
  if e = f then [e] else pairs (seg e.1 f.2)

theorem oriented {seg : V → V → List V} (h : consistent P seg) :
    consistent (P.image pairs) (arc seg) := by
  refine ⟨?_,fun e => by simp [arc],?_⟩
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact pairs_nodup (h.1 p hp)
  · intro a b z e f hr
    obtain ⟨p,hp,he⟩ := mem_image.mp hr
    have nd := pairs_nodup (h.1 p hp)
    rw [he] at nd
    have ne : e ≠ f := by
      intro eq
      exact (List.nodup_cons.mp (List.nodup_append'.mp nd).2.1).1 (by simp [eq])
    obtain ⟨l,q,rfl,t⟩ := skip p a _ he
    obtain ⟨m,r,rfl,k⟩ := bridge q e f z b t
    simp only [arc, ne, ↓reduceIte]
    rw [h.2.2 l r m e.1 f.2 hp]
    exact k

omit [DecidableEq V] in
theorem consecutive (p : List V) : (pairs p).IsChain (fun e f => e.2 = f.1) := by
  induction p with
  | nil => exact .nil
  | cons x t ih =>
    match t with
    | [] => exact .nil
    | [_] => exact .singleton _
    | y::z::l => exact .cons_cons rfl ih

omit [DecidableEq V] in
theorem incident (p : List V) :
    (edges p).IsChain (fun e f => ∃ x : V, x ∈ e ∧ x ∈ f) := by
  induction p with
  | nil => exact .nil
  | cons x t ih =>
    match t with
    | [] => exact .nil
    | [_] => exact .singleton _
    | y::z::l =>
      refine List.IsChain.cons_cons ?_ ih
      exact ⟨y,by simp [key],by simp [key]⟩

def bounded {X : Type u} [DecidableEq X] (U : Finset X)
    (rows : Finset (List X)) (k : ℕ) :=
  ∃ c : X → Bool, ∀ p ∈ rows, (linearAnswer U p.toFinset c).natAbs ≤ k

theorem undirected_bound (f : ℕ → ℕ) (h : Undirected P)
    (E : Finset (Sym2 V)) (within : ∀ p ∈ P, Edges.row p ⊆ E)
    (bound : ∀ Q : Finset (List (Sym2 V)), Undirected Q →
      (∀ q ∈ Q, q.toFinset ⊆ E) → bounded E Q (f E.card)) :
    ∃ c : Sym2 V → Bool, ∀ p ∈ P,
      (linearAnswer E (Edges.row p) c).natAbs ≤ f E.card := by
  obtain ⟨c,hc⟩ := bound _ (unoriented h) (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact within p hp)
  exact ⟨c,fun p hp => hc _ (mem_image_of_mem edges hp)⟩

theorem directed_bound (f : ℕ → ℕ) {seg : V → V → List V} (h : consistent P seg)
    (E : Finset (V × V)) (within : ∀ p ∈ P, (pairs p).toFinset ⊆ E)
    (bound : ∀ (Q : Finset (List (V × V))) (s : V × V → V × V → List (V × V)),
      consistent Q s → (∀ q ∈ Q, q.toFinset ⊆ E) → bounded E Q (f E.card)) :
    ∃ c : V × V → Bool, ∀ p ∈ P,
      (linearAnswer E (pairs p).toFinset c).natAbs ≤ f E.card := by
  obtain ⟨c,hc⟩ := bound _ _ (oriented h) (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact within p hp)
  exact ⟨c,fun p hp => hc _ (mem_image_of_mem pairs hp)⟩

#print axioms undirected_bound
#print axioms directed_bound

end PathDiscrepancy.LineTransfer


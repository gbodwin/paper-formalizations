import RestorableShortestPaths.CoreOverlay

/-!
# Exact distance labels and a restricted decoder (Theorem 30)

A label is an ordinary bit list. It starts with the vertex ID and then
contains the ordered endpoints of each stored arc. All IDs have the public
width floor(log₂ n) + 1. There is no graph, choice scheme, or source table
argument to `decode`: it reads two labels and the failed edges, reconstructs
their union, and tests successive hop budgets. Disconnection returns none.
-/

namespace RestorableShortestPaths.Label

open Binary

variable {n f : Nat} {G : Graph (Fin n)} {ρ : Family (Fin n)}
  {s t : Fin n} {F : Route (Fin n)}

private theorem value_digits (k x : Nat) (h : x < 2^k) :
    value ((List.range k).map x.testBit) = x := by
  induction k generalizing x with
  | zero => simp at h; simp [h,value]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    have he : x.testBit ∘ Nat.succ = (x/2).testBit := funext (Nat.testBit_succ x)
    rw [he,value,ih _ (by omega),Nat.testBit_zero]
    by_cases hb : x%2=1 <;> simp [hb] <;> omega

/-- Decode a fixed-width word directly, including its width and range checks. -/
def readID (n : Nat) (bs : Bits) : Option (Fin n) :=
  if h : value bs < n then
    let x : Fin n := ⟨value bs,h⟩
    if vertexCode x == bs then some x else none
  else none

theorem readID_code (x : Fin n) : readID n (vertexCode x) = some x := by
  have he : value (vertexCode x) = x.val := value_digits _ _ (x.isLt.trans Nat.lt_log2_self)
  simp [readID,he,x.isLt]

/-- Extensional agreement with the enumeration specification on every bit list. -/
theorem readID_spec (n : Nat) (bs : Bits) :
    readID n bs = (List.finRange n).find? (fun x => vertexCode x == bs) := by
  cases hf : (List.finRange n).find? (fun x => vertexCode x == bs) with
  | some x =>
    have hh : (vertexCode x == bs) = true := List.find?_some (p := fun y : Fin n => vertexCode y == bs) hf
    have he := eq_of_beq hh
    rw [← he,readID_code]
  | none =>
    unfold readID
    split
    next h =>
      dsimp only
      have hh := List.find?_eq_none.mp hf (⟨value bs,h⟩ : Fin n) (List.mem_finRange _)
      simp [hh]
    · rfl

def encodeRows : Route (Fin n) → Bits
  | [] => []
  | (x,y) :: es => vertexCode x ++ (vertexCode y ++ encodeRows es)

def encode (s : Fin n) (rows : Route (Fin n)) : Bits :=
  vertexCode s ++ encodeRows rows

theorem encodeRows_length (es : Route (Fin n)) :
    (encodeRows es).length = es.length * (2 * (n.log2 + 1)) := by
  induction es with
  | nil => simp [encodeRows]
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    rw [encodeRows,List.length_append,List.length_append,vertex_width,vertex_width,ih,
      List.length_cons,Nat.succ_mul es.length]
    omega

theorem encode_length (s : Fin n) (es : Route (Fin n)) :
    (encode s es).length = (1 + 2 * es.length) * (n.log2 + 1) := by
  rw [encode,List.length_append,vertex_width,encodeRows_length,Nat.add_mul,Nat.one_mul,
    Nat.mul_comm 2 es.length,Nat.mul_assoc]

/-- The fuel protects against malformed input. Every valid record uses at
least two bits, so the payload length always suffices. -/
def readRows (n : Nat) : Nat → Bits → Route (Fin n)
  | 0, _ => []
  | k+1, bs =>
    if bs.isEmpty then [] else
      let d := n.log2 + 1
      let rest := bs.drop d
      match readID n (bs.take d), readID n (rest.take d) with
      | some x, some y => (x,y) :: readRows n k (rest.drop d)
      | _, _ => []

theorem readRows_ok (es : Route (Fin n)) (k : Nat) (hk : es.length ≤ k) :
    readRows n k (encodeRows es) = es := by
  induction es generalizing k with
  | nil => cases k <;> rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    cases k with
    | zero => simp at hk
    | succ k =>
      have hbs : (encodeRows ((x,y)::es)).isEmpty = false := by
        apply List.isEmpty_eq_false_iff.mpr
        intro h
        have hh := congrArg List.length h
        rw [encodeRows,List.length_append,vertex_width] at hh
        simp at hh
      rw [readRows,hbs]
      simp only [Bool.false_eq_true,ite_false,encodeRows,List.take_left' (vertex_width x),
        List.drop_left' (vertex_width x),List.take_left' (vertex_width y),
        List.drop_left' (vertex_width y),readID_code]
      exact congrArg (List.cons (x,y)) (ih k (Nat.le_of_succ_le_succ hk))

def unpack (n : Nat) (bs : Bits) : Option (Fin n × Finset (Arc (Fin n))) :=
  let d := n.log2 + 1
  let payload := bs.drop d
  (readID n (bs.take d)).map fun x => (x,(readRows n payload.length payload).toFinset)

theorem unpack_encode (s : Fin n) (es : Route (Fin n)) :
    unpack n (encode s es) = some (s,es.toFinset) := by
  have hk : es.length ≤ (encodeRows es).length := by
    rw [encodeRows_length]
    exact Nat.le_mul_of_pos_right _ (by omega)
  simp only [unpack,encode,List.take_left' (vertex_width s),List.drop_left' (vertex_width s),
    readID_code,readRows_ok es _ hk,Option.map_some]

def alive (A : Finset (Arc (Fin n))) (F : Route (Fin n)) (x y : Fin n) : Bool :=
  decide (x ≠ y ∧ ((x,y) ∈ A ∨ (y,x) ∈ A) ∧
    ∀ e ∈ F, (x,y) ≠ e ∧ (x,y) ≠ e.swap)

theorem alive_iff (A : Finset (Arc (Fin n))) (F : Route (Fin n)) (x y : Fin n) :
    alive A F x y = true ↔ ((graphOf A).without F).adj x y := by
  rw [Graph.without_adj]
  simp [alive,graphOf,SameEdge,and_assoc]

/-- The set of vertices reaching t in at most k hops in the decoded graph. -/
def within (A : Finset (Arc (Fin n))) (F : Route (Fin n)) (t : Fin n) :
    Nat → Finset (Fin n)
  | 0 => {t}
  | k+1 =>
    let prev := within A F t k
    Finset.univ.filter (fun x => x = t ∨ ∃ y ∈ prev, alive A F x y = true)

theorem within_iff (A : Finset (Arc (Fin n))) (F : Route (Fin n)) (s t : Fin n) (k : Nat) :
    s ∈ within A F t k ↔ ∃ p, Walk ((graphOf A).without F) s t p ∧ p.length ≤ k := by
  induction k generalizing s with
  | zero =>
    rw [within,Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[],.nil _,Nat.le_refl _⟩
    · rintro ⟨p,hp,hl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
      exact hp.nil_eq
  | succ k ih =>
    rw [within]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,alive_iff]
    constructor
    · rintro (rfl | ⟨y,hy,ha⟩)
      · exact ⟨[],.nil _,Nat.zero_le _⟩
      · obtain ⟨p,hp,hl⟩ := (ih y).mp hy
        exact ⟨_,.cons ha hp,Nat.succ_le_succ hl⟩
    · rintro ⟨p,hp,hl⟩
      cases hp with
      | nil => exact Or.inl rfl
      | @cons x y t p ha hp =>
        exact Or.inr ⟨y,(ih y).mpr ⟨p,hp,Nat.le_of_succ_le_succ hl⟩,ha⟩

private theorem first_threshold (P : Nat → Bool) (k len : Nat) (hk : k < len)
    (h : ∀ i, P i = true ↔ k ≤ i) : (List.range len).find? P = some k := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [List.range_succ,List.find?_append]
    by_cases hl : k < len
    · rw [ih hl]
      rfl
    · have hn : (List.range len).find? P = none :=
        List.find?_eq_none.mpr (fun x hx ht => by
          have := (h x).mp ht
          have := List.mem_range.mp hx
          omega)
      have heq : k = len := by omega
      subst len
      rw [hn,List.find?_cons,(h k).mpr (Nat.le_refl _)]
      rfl

def query (A : Finset (Arc (Fin n))) (F : Route (Fin n)) (s t : Fin n) : Option Nat :=
  (List.range (n+1)).find? fun k => decide (s ∈ within A F t k)

theorem query_correct (A : Finset (Arc (Fin n))) (F : Route (Fin n)) (s t : Fin n) :
    query A F s t = distance ((graphOf A).without F) s t := by
  unfold query
  by_cases hr : Reach ((graphOf A).without F) s t
  · obtain ⟨p,hp⟩ := hr.shortest
    rw [hp.distance]
    have hlen := List.Nodup.length_le_card hp.simple
    simp only [vertices,List.length_append,List.length_map,List.length_cons,List.length_nil,
      Fintype.card_fin] at hlen
    apply first_threshold _ _ _ (by omega)
    intro i
    rw [decide_eq_true_eq,within_iff]
    exact ⟨fun ⟨q,hq,hl⟩ => Nat.le_trans (hp.min q hq) hl,fun hl => ⟨p,hp.walk,hl⟩⟩
  · rw [distance_unreachable hr,List.find?_eq_none]
    intro k _ hh
    obtain ⟨p,hp,_⟩ := (within_iff A F s t k).mp (of_decide_eq_true hh)
    exact hr hp.reach

/-- The only public parameter is n, also the type-level bound on vertex IDs
in the failure list. Both endpoint IDs come from the bit strings. -/
def decode (left right : Bits) (F : Route (Fin n)) : Option Nat :=
  match unpack n left, unpack n right with
  | some (x,A), some (y,B) => query (A ∪ B) F x y
  | _, _ => none

noncomputable def label (G : Graph (Fin n)) (ρ : Family (Fin n)) (f : Nat) (s : Fin n) :
    Bits := encode s (overlay G ρ f {s}).toList

theorem label_length (G : Graph (Fin n)) (ρ : Family (Fin n)) (f : Nat) (s : Fin n) :
    (label G ρ f s).length = (1 + 2 * (overlay G ρ f {s}).card) * (n.log2 + 1) := by
  rw [label,encode_length,Finset.length_toList]

theorem decode_correct (hr : RPTS G (f+1) ρ) (hc : FamilyConsistent G (f+1) ρ)
    (ha : Restorable G (f+1) ρ) (s t : Fin n) (hv : Valid G F) (hf : F.length ≤ f+1) :
    decode (label G ρ f s) (label G ρ f t) F = distance (G.without F) s t := by
  simp only [label,decode,unpack_encode,Finset.toList_toFinset]
  rw [query_correct]
  exact pair_correct hr hc ha s t hv hf

/-- Theorem 30 correctness and exact encoded length. The asymptotic bound
requires the counting theorem for this very overlay. -/
theorem theorem30_correct (G : Graph (Fin n)) (f : Nat) :
    ∃ ρ, RPTS G (f+1) ρ ∧ Stable G (f+1) ρ ∧ FamilyConsistent G (f+1) ρ ∧
      Restorable G (f+1) ρ ∧
      (∀ s, (label G ρ f s).length = (1 + 2 * (overlay G ρ f {s}).card) * (n.log2 + 1)) ∧
      ∀ s t F, Valid G F → F.length ≤ f+1 →
        decode (label G ρ f s) (label G ρ f t) F = distance (G.without F) s t := by
  obtain ⟨ρ,hr,hs,hc,ha⟩ := exists_family G (finiteVertices.edges G) (f+1)
  exact ⟨ρ,hr,hs,hc,ha,label_length G ρ f,fun s t _ hv hf => decode_correct hr hc ha s t hv hf⟩

end RestorableShortestPaths.Label

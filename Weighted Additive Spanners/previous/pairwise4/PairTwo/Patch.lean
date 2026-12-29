import PairTwo.Optimal
open Finset
namespace WA.Exec.Pair
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {F H : Ed V}
    {x y : V} {L q : ℕ} {p : V × V}
local notation "n" => Fintype.card V

def buy (N : Network V) (F : Ed V) (L : ℕ) (p : V × V) : Option (Trail V) :=
  (route N F p.1 p.2).filter (fun r => decide (r.count ≤ L))

def patch (N : Network V) (F : Ed V) (L : ℕ) (p : V × V) : Ed V :=
  match buy N F L p with
  | some r => r.edges
  | none => ∅

theorem buy_iff : (buy N F L p).isSome = true ↔ Ready N.real F L p := by
  unfold buy
  cases e : route N F p.1 p.2 with
  | none =>
    simp only [Option.filter_none,Option.isSome_none,Bool.false_eq_true,false_iff]
    rintro ⟨_,_,_,_,path⟩
    exact absent e ⟨_,path.use path.sub⟩
  | some r =>
    rw [(route_spec e).2.2.2 L]
    simp

theorem patch_spec (N : Network V) (F : Ed V) (L : ℕ) (p : V × V) :
    (Ready N.real F L p → ∃ i ≤ L, ∃ Z,
      Path N.real F p.1 p.2 (dist N.real p.1 p.2) i (patch N F L p) Z) ∧
    (¬Ready N.real F L p → patch N F L p = ∅) ∧
    patch N F L p ⊆ N.E ∧ #(patch N F L p \ F) ≤ L := by
  unfold patch
  cases h : buy N F L p with
  | none =>
    have no := mt (buy_iff (N := N) (F := F) (L := L) (p := p)).mpr
      (by simp [h])
    simp [no]
  | some r =>
    have yes := (buy_iff (N := N) (F := F) (L := L) (p := p)).mp (by simp [h])
    obtain ⟨e,le⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨_,path,eq,_⟩ := route_spec e
    have lt := of_decide_eq_true le
    exact ⟨fun _ => ⟨_,lt,_,path⟩,fun no => (no yes).elim,path.sub,eq.le.trans lt⟩

def base (N : Network V) (P : Finset (V × V)) (q : ℕ) : Ed V :=
  let F := initial N q
  F ∪ P.biUnion (patch N F (n/q^2))

def trial (N : Network V) (P : Finset (V × V)) (q : ℕ) (R : Finset V) : Ed V :=
  base N P q ∪ Two.forest N R

variable {P : Finset (V × V)}

theorem base_spec (N : Network V) (hp : #P ≤ q^3) :
    base N P q ⊆ N.E ∧ #(base N P q) ≤ 2*n*q ∧
    ∀ p ∈ P, Ready N.real (initial N q) (n/q^2) p →
      Can N.real (base N P q) p.1 p.2 (dist N.real p.1 p.2) := by
  let F := initial N q
  let L := n/q^2
  let D := patch N F L
  obtain ⟨_,hl,sf⟩ := initial_spec N q
  have incl : P.biUnion D ⊆ N.E :=
    biUnion_subset.mpr (fun p _ => (patch_spec N F L p).2.2.1)
  refine ⟨union_subset hl.1 incl,?_,?_⟩
  · have h : F ∪ P.biUnion D ⊆ F ∪ P.biUnion (fun p => D p \ F) := by
      intro e he
      by_cases heF : e ∈ F
      · exact mem_union_left _ heF
      obtain ⟨p,mem,hed⟩ := mem_biUnion.mp ((mem_union.mp he).resolve_left heF)
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem,mem_sdiff.mpr ⟨hed,heF⟩⟩)
    have cost : #(P.biUnion (fun p => D p \ F)) ≤ #P*L := card_biUnion_le.trans
      (by simpa using sum_le_card_nsmul P (fun p => #(D p \ F)) L (fun p _ => (patch_spec N F L p).2.2.2))
    have b : #P*L ≤ n*q := WA.price (q := q^2) (hp.trans (by apply le_of_eq; ring))
    change #F ≤ _ at sf
    rw [mul_assoc]
    exact (card_le_card h).trans ((card_union_le ..).trans (by omega))
  intro p mem ready
  obtain ⟨_,_,_,path⟩ := (patch_spec N F L p).1 ready
  exact path.use ((subset_biUnion_of_mem D mem).trans subset_union_right)

def around (F : Ed V) (Z : Finset V) :=
  Z.biUnion (fun x => univ.filter (fun y => s(x,y) ∈ F))

def targets (N : Network V) (q : ℕ) (p : V × V) : Finset V :=
  let F := initial N q
  match route N F p.1 p.2 with
  | none => ∅
  | some r => if r.count ≤ n/q^2 then ∅ else around F r.nodes

theorem long_spec (hq : 0 < q)
    (reach : Reach N.real p.1 p.2) (bad : ¬ Ready N.real (initial N q) (n/q^2) p) :
    n ≤ 3*q*#(targets N q p) ∧
    ∀ R : Finset V, ¬ Disjoint R (targets N q p) →
      OK N.real (Two.forest N R) (2*N.real.W) p := by
  let F := initial N q
  cases e : route N F p.1 p.2 with
  | none => exact (absent e reach).elim
  | some t =>
    obtain ⟨_,path,_,ready⟩ := route_spec e
    have hi := mt (ready (n/q^2)).mpr bad
    have eq : targets N q p = WA.around F t.nodes := by
      change (match route N F p.1 p.2 with
        | none => ∅
        | some r => if r.count ≤ n/q^2 then ∅ else around F r.nodes) = _
      rw [e]
      simp only [hi,↓reduceIte]
      ext y
      simp [around]
    rw [eq]
    have hl := (initial_spec N q).2.1
    have cnt := (Nat.mul_le_mul_right q (Nat.lt_of_not_ge hi)).trans
      (theorem5 hl path (tight_dist _ _ _))
    have s := scale (m := n) (q := q^2) (k := q) (d := q) (by positivity) (by ring)
    refine ⟨s.trans ((Nat.mul_le_mul_left q cnt).trans (by apply le_of_eq; ring)),?_⟩
    intro R hit _
    obtain ⟨r,hr,he⟩ := not_disjoint_iff.mp hit
    obtain ⟨v,hv,h⟩ := mem_around.mp he
    exact viaTree ((Two.forest_spec N R).2.2 r hr) path hv (hl.1 h)

end WA.Exec.Pair

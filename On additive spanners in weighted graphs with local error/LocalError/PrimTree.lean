import LocalError.PrimCut
namespace LocalError.Prim
open SimpleGraph Finset Network Finish Ordered
variable {V : Type} [DecidableEq V] {N : Network V} [DecidableRel N.G.Adj]
    {vs : List V} {w : Sym2 V → ℚ}

def frontier (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (S : Finset V) :=
  (vs.product vs).filter fun z => decide (z.1 ∈ S ∧ z.2 ∉ S ∧ G.Adj z.1 z.2)

def grow (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ) :
    ℕ → Finset V → Edges V × ℕ
  | 0,_ => (∅,0)
  | k+1,S =>
    let l := frontier G vs S
    match chooseMin (fun z => w s(z.1,z.2)) l with
    | none => (∅,vs.length^2+l.length)
    | some z =>
      let a := grow G vs w k (insert z.2 S)
      (insert s(z.1,z.2) a.1,vs.length^2+l.length+a.2)

theorem scans (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (w : Sym2 V → ℚ)
    (k : ℕ) (S : Finset V) : (grow G vs w k S).2 ≤ k*(2*vs.length^2) := by
  induction k generalizing S with
  | zero => simp [grow]
  | succ k ih =>
    have hl : (frontier G vs S).length ≤ vs.length^2 := by
      apply (List.length_filter_le ..).trans
      simp [List.product,List.length_flatMap,pow_two]
    rw [grow,Nat.succ_mul]
    dsimp only
    split
    · dsimp; omega
    next z _ => specialize ih (insert z.2 S);dsimp;omega

def Inside (N : Network V) (S : Finset V) (I : Edges V) :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ p : N.G.Walk x y, Uses I p

omit [DecidableRel N.G.Adj] in
theorem extend {x y : V} {S : Finset V} {I : Edges V} (hi : Inside N S I)
    (hx : x ∈ S) (ha : N.G.Adj x y) : Inside N (insert y S) (insert s(x,y) I) := by
  have back (a) (h : a ∈ insert y S) :
      ∃ c, N.Route (insert s(x,y) I) x a c := by
    rcases mem_insert.mp h with rfl|h
    · exact ⟨_,step ha (mem_insert_self _ _)⟩
    obtain ⟨p,hp⟩ := hi x hx a h
    exact ⟨_,p,hp.mono (subset_insert _ _),le_rfl⟩
  intro a h b k
  obtain ⟨_,u⟩ := back a h
  obtain ⟨_,v⟩ := back b k
  obtain ⟨p,hp,_⟩ := u.symm.trans v
  exact ⟨p,hp⟩

variable [Fintype V]

theorem grow_spec (hv : ∀ v, v ∈ vs) (hw : ∀ e, (w e : ℝ) = N.w e)
    (conn : ∀ x y, Nonempty (N.G.Walk x y)) (k : ℕ) (S : Finset V)
    (hne : S.Nonempty) (hcard : S.card+k = Fintype.card V) :
    let T := (grow N.G vs w k S).1
    N.Valid T ∧ (∀ I, Inside N S I → N.Connected (I ∪ T)) ∧
      (∀ H, Links N S H → N.weight T ≤ N.weight H) ∧ T.card ≤ k := by
  induction k generalizing S with
  | zero =>
    have eq : S = univ := eq_univ_of_card S (by omega)
    subst S
    refine ⟨by simp [grow,Valid],?_,fun H _ => by simpa [grow,Network.weight] using N.weight_nn H,le_rfl⟩
    intro I hi x y
    simpa [grow] using hi x (mem_univ _) y (mem_univ _)
  | succ k ih =>
    have mem (z : V × V) : z ∈ frontier N.G vs S ↔ z.1 ∈ S ∧ z.2 ∉ S ∧ N.G.Adj z.1 z.2 := by
      cases z; simp [frontier,hv]
    rw [grow]
    dsimp only
    cases hc : chooseMin (fun z => w s(z.1,z.2)) (frontier N.G vs S) with
    | none =>
      obtain ⟨x,hx⟩ := hne
      obtain ⟨y,hy⟩ := exists_mem_notMem_of_card_lt_card
        (show S.card < (univ : Finset V).card by rw [card_univ];omega)
      obtain ⟨p⟩ := conn y x
      obtain ⟨a,ha,v,hv',h,_⟩ := cut p.bypass hy.2 hx (H := univ) (fun _ _ => mem_univ _)
        p.bypass_isPath.isTrail.edges_nodup
      have hn := (mem (a,v)).mpr ⟨ha,hv',h⟩
      rw [(empty_iff ..).mp hc] at hn
      contradiction
    | some z =>
      obtain ⟨hm,l,r,eq,_⟩ := first_min _ _ hc
      obtain ⟨hx,hy,ha⟩ := (mem z).mp (by rw [eq];simp)
      let T := (grow N.G vs w k (insert z.2 S)).1
      obtain ⟨vt,ci,lo,ts⟩ := ih (insert z.2 S) (insert_nonempty _ _)
        (by rw [card_insert_of_notMem hy];omega)
      refine ⟨?_,?_,?_,(card_insert_le _ _).trans (Nat.succ_le_succ ts)⟩
      · intro e he
        rcases mem_insert.mp he with rfl|hh
        · exact N.G.mem_edgeSet.mpr ha
        exact vt _ hh
      · intro I hi
        change N.Connected (I ∪ insert s(z.1,z.2) T)
        rw [union_insert,← insert_union]
        exact ci _ (extend hi hx ha)
      intro H hl
      obtain ⟨a,ha',v,hv',h,hh,hr⟩ := residual hl hy
      have h1 : N.w s(z.1,z.2) ≤ N.w s(a,v) := by
        rw [← hw,← hw]
        exact_mod_cast (show w s(z.1,z.2) ≤ w s(a,v) from hm (a,v) ((mem _).mpr ⟨ha',hv',h⟩))
      have h2 := lo _ hr
      have h3 := N.weight_union {s(z.1,z.2)} T
      rw [singleton_union,show N.weight {s(z.1,z.2)} = N.w s(z.1,z.2) by simp [Network.weight]] at h3
      have h4 : N.w s(a,v) + N.weight (H.erase s(a,v)) = N.weight H :=
        add_sum_erase H N.w hh
      exact h3.trans ((add_le_add h1 h2).trans h4.le)
end LocalError.Prim

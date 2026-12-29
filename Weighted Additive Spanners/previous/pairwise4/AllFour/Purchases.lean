import AllFour.Optimal
open Finset
namespace WA.Exec.Four
open Pair (Trail)
variable {V : Type} [LinearOrder V] [Fintype V] {N : Network V} {F : Ed V}
    {x y : V} {L : ℕ} {r : Trail V} {R : Finset V} {a : ℝ}
local notation "n" => Fintype.card V

def paid (N : Network V) (F : Ed V) (L : ℕ) (p : V × V) : Ed V :=
  match limited N F L p.1 p.2 with
  | none => ∅
  | some r => r.edges \ F

def links (N : Network V) (F : Ed V) (L : ℕ) (R : Finset V) :=
  (R ×ˢ R).biUnion (paid N F L)

theorem links_spec (N : Network V) (F : Ed V) (L : ℕ) (R : Finset V) :
    links N F L R ⊆ N.E ∧ #(links N F L R) ≤ #R^2*L := by
  have spec (p : V × V) : paid N F L p ⊆ N.E ∧ #(paid N F L p) ≤ L := by
    unfold paid
    cases h : limited N F L p.1 p.2 with
    | none => simp
    | some t =>
      obtain ⟨path,cost,le,_⟩ := optimal h
      exact ⟨sdiff_subset.trans path.sub,cost.le.trans le⟩
  refine ⟨biUnion_subset.mpr (fun p _ => (spec p).1),card_biUnion_le.trans ?_⟩
  simpa only [card_product,sq,smul_eq_mul] using sum_le_card_nsmul (R ×ˢ R)
    (fun p => #(paid N F L p)) L (fun p _ => (spec p).2)

theorem keep (hx : x ∈ R) (hy : y ∈ R) (e : limited N F L x y = some r) :
    r.edges ⊆ F ∪ links N F L R := by
  have inc : paid N F L (x,y) ⊆ links N F L R :=
    subset_biUnion_of_mem _ (mem_product.mpr ⟨hx,hy⟩)
  simp only [paid,e] at inc
  intro f hf
  by_cases h : f ∈ F
  · exact mem_union_left _ h
  exact mem_union_right _ (inc (mem_sdiff.mpr ⟨hf,h⟩))

theorem bought (hx : x ∈ R) (hy : y ∈ R) (feas : Feasible N.real F x y L a) :
    Can N.real (F ∪ links N F L R) x y a := by
  obtain ⟨r,e,le⟩ := complete feas
  exact ((optimal e).1.use (keep hx hy e)).weaken le

def receipts (N : Network V) (F : Ed V) (L : ℕ) (R : Finset V) :=
  (demands R).filterMap fun p => (limited N F L p.1 p.2).map (fun t => (p,t))

theorem receipt_iff {p : V × V} : (p,r) ∈ receipts N F L R ↔
    p ∈ R ×ˢ R ∧ limited N F L p.1 p.2 = some r := by
  rw [receipts,List.mem_filterMap]
  constructor
  · rintro ⟨t,mem,h⟩
    obtain ⟨u,e,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨demands_iff.mp mem,e⟩
  rintro ⟨m,e⟩
  exact ⟨p,demands_iff.mpr m,by simp [e]⟩

theorem paid_iff {p : V × V} :
    (∃ r, (p,r) ∈ receipts N F L R) ↔ p ∈ R ×ˢ R ∧ ∃ a, Feasible N.real F p.1 p.2 L a := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨m,e⟩ := receipt_iff.mp h
    obtain ⟨le,path⟩ := limited_sound e
    exact ⟨m,_,_,le,_,_,path⟩
  rintro ⟨m,_,f⟩
  obtain ⟨r,e,_⟩ := complete f
  exact ⟨r,receipt_iff.mpr ⟨m,e⟩⟩

end WA.Exec.Four

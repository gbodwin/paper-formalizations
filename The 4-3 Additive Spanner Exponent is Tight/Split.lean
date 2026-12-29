import Segments
/-! Page 15, integer splitting. No existence theorem from the literature
is used. The hypotheses encode just the given path decomposition. -/
namespace Segments
open SimpleGraph
variable {V I : Type} {G : SimpleGraph V} {r : I → ℕ → V} {l : I → ℕ}

abbrev Positions (l : I → ℕ) := Σ i, Fin (l i)
def original (r : I → ℕ → V) (l : I → ℕ) (z : Positions l) :=
  stepEdge (r z.1) z.2.val

structure Partition (G : SimpleGraph V) (r : I → ℕ → V) (l : I → ℕ) : Prop where
  routes : ∀ i, Unique G (r i) (l i)
  disjoint : Function.Injective (original r l)
  cover : G.edgeSet = Set.range (original r l)

abbrev Pieces (l : I → ℕ) (d : ℕ) := Positions (fun i ↦ l i / d)
def chunk (r : I → ℕ → V) (l : I → ℕ) (d : ℕ) (z : Pieces l d) (i : ℕ) :=
  r z.1 (d*z.2.val+i)

theorem fits {d : ℕ} (z : Pieces l d) : d*z.2.val+d ≤ l z.1 := by
  rw [← Nat.mul_succ]
  exact (Nat.mul_le_mul_left d z.2.isLt).trans (Nat.mul_div_le _ _)

def slot {d : ℕ} (z : Pieces l d × Fin d) : Positions l :=
  ⟨z.1.1,⟨d*z.1.2.val+z.2.val,by have := fits z.1; omega⟩⟩

theorem slots {d : ℕ} (hd : 0 < d) : Function.Injective (@slot I l d) := by
  rintro ⟨⟨i,a⟩,x⟩ ⟨⟨j,b⟩,y⟩ h
  obtain ⟨t,h'⟩ := Sigma.mk.inj h
  change i = j at t
  subst j
  have e : d*a.val+x.val = d*b.val+y.val := congrArg Fin.val (eq_of_heq h')
  have ab : a = b := by
    apply Fin.ext
    simpa only [Nat.mul_add_div hd,Nat.div_eq_of_lt x.isLt,Nat.div_eq_of_lt y.isLt,
      Nat.add_zero] using congrArg (fun v ↦ v/d) e
  have xy : x = y := by
    apply Fin.ext
    simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt]
      using congrArg (fun v ↦ v%d) e
  subst b y
  rfl

structure Result (G H : SimpleGraph V) (s : I → ℕ → V) (d : ℕ) : Prop where
  sub : H ≤ G
  geodesics : ∀ i, Unique H (s i) d
  distinct : Function.Injective (fun i ↦ s(s i 0,s i d))
  disjoint : Function.Injective (@keep V I d s)
  cover : H.edgeSet = Set.range (@keep V I d s)
  count : Nat.card H.edgeSet = Nat.card I * d

theorem select (h : Partition G r l) {d : ℕ} (hd : 0 < d) {J : Type} [Finite J]
    (f : J ↪ Pieces l d) : Result G (restrict (chunk r l d ∘ f) d) (chunk r l d ∘ f) d := by
  let s := chunk r l d ∘ f
  have good (j : J) : Unique G (s j) d :=
    (h.routes _).segment _ _ (fits (f j))
  have inj : Function.Injective (@keep V J d s) := by
    let g : J × Fin d → Pieces l d × Fin d := Prod.map f id
    have ig : Function.Injective g := f.injective.prodMap Function.injective_id
    exact h.disjoint.comp ((slots hd).comp ig)
  obtain ⟨sub,cover,geo⟩ := restrict_spec good
  refine ⟨sub,geo,endpoints hd good inj,inj,cover,?_⟩
  rw [cover,Nat.card_range_of_injective inj,Nat.card_prod,Nat.card_fin]

def width (L p : ℕ) := max 1 (L/(2*p))

theorem rounding [Fintype I] (h : Partition G r l) (hp : 0 < Nat.card I)
    (enough : Nat.card I ≤ Nat.card G.edgeSet) :
    let p := Nat.card I
    let L := Nat.card G.edgeSet
    let d := width L p
    let q := Nat.card (Pieces l d)
    0 < d ∧ L ≤ 4*(p*d) ∧ p*d ≤ L ∧ p ≤ q ∧ q ≤ 4*p ∧ L ≤ 2*(q*d) ∧ q*d ≤ L := by
  let p := Nat.card I
  let L := Nat.card G.edgeSet
  let d := width L p
  let q := Nat.card (Pieces l d)
  have pos : 0 < d := by unfold d width; omega
  have total : L = ∑ i, l i := by
    unfold L
    rw [h.cover,Nat.card_range_of_injective h.disjoint]
    simp [Positions]
  have chunks : q = ∑ i, l i / d := by simp [q,Pieces,Positions]
  have low : q*d ≤ L := by
    rw [chunks,total,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ Nat.div_mul_le_self _ _
  have high : L ≤ 4*(p*d) := by
    have a := Nat.lt_mul_div_succ L (show 0 < 2*p by unfold p; omega)
    have b : L/(2*p)+1 ≤ 2*d := by unfold d width; omega
    exact (a.le.trans (Nat.mul_le_mul_left _ b)).trans_eq (by ring)
  have qbound : q ≤ 4*p := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [mul_assoc]
    exact low.trans high
  have lower : p ≤ q ∧ L ≤ 2*(q*d) := by
    by_cases one : d = 1
    · have eq : q = L := by rw [chunks,total,one]; simp
      rw [eq,one,Nat.mul_one]
      exact ⟨enough,by omega⟩
    have eq : d = L/(2*p) := by unfold d width at *; omega
    have b : 2*p*d ≤ L := by rw [eq,Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    have rem : L ≤ q*d+p*d := by
      rw [chunks,total,Finset.sum_mul]
      have card : p*d = ∑ _ : I, d := by simp [p,Nat.card_eq_fintype_card]
      rw [card,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      simpa only [Nat.mul_succ,Nat.mul_comm d (l i/d)] using (Nat.lt_mul_div_succ (l i) pos).le
    rw [mul_assoc] at b
    exact ⟨Nat.le_of_mul_le_mul_right (by omega) pos,by omega⟩
  exact ⟨pos,high,(Nat.mul_le_mul_right _ lower.1).trans low,lower.1,qbound,lower.2,low⟩

theorem Unique.no_repeat {w : ℕ → V} {n : ℕ} (h : Unique G w n) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) (eq : w i = w j) : i = j := by
  have a := (h.segment 0 i (by omega)).distance
  have b := (h.segment 0 j (by omega)).distance
  simp only [Nat.zero_add] at a b
  rw [eq] at a
  exact ENat.natCast_inj.mp (a.symm.trans b)

theorem partition_of_paths (good : ∀ i, Unique G (r i) (l i))
    (disjoint : ∀ i j, i ≠ j → ∀ a < l i, ∀ b < l j, stepEdge (r i) a ≠ stepEdge (r j) b)
    (cover : ∀ e ∈ G.edgeSet, ∃ i a, a < l i ∧ stepEdge (r i) a = e) : Partition G r l := by
  refine ⟨good,?_,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ e
    have eq : i = j := by
      by_contra neq
      exact disjoint i j neq a a.isLt b b.isLt e
    subst j
    have t : a = b := by
      rcases Sym2.eq_iff.mp e with ⟨u,_⟩|⟨u,v⟩
      · exact Fin.ext ((good i).no_repeat a.isLt.le b.isLt.le u)
      · have s := (good i).no_repeat a.isLt.le b.isLt u
        have g := (good i).no_repeat a.isLt b.isLt.le v
        omega
    subst b
    rfl
  · ext e
    constructor
    · intro h
      obtain ⟨i,a,ha,eq⟩ := cover e h
      exact ⟨⟨i,⟨a,ha⟩⟩,eq⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact (good i).steps _ j.isLt

/-- Keep all full pieces, or retain exactly the original number of pairs.
These are separate subgraphs, with respective density guarantees. -/
theorem split [Fintype I] (h : Partition G r l) (hp : 0 < Nat.card I)
    (distinctEnds : ∀ i, r i 0 ≠ r i (l i)) :
    let p := Nat.card I
    let L := Nat.card G.edgeSet
    let d := width L p
    let q := Nat.card (Pieces l d)
    0 < d ∧ L ≤ 4*(p*d) ∧ p*d ≤ L ∧ p ≤ q ∧ q ≤ 4*p ∧
    (∃ H, Result G H (chunk r l d) d ∧ L ≤ 2*Nat.card H.edgeSet) ∧
    (∃ H, ∃ f : I ↪ Pieces l d, Result G H (chunk r l d ∘ f) d ∧
      L ≤ 4*Nat.card H.edgeSet) := by
  have enough : Nat.card I ≤ Nat.card G.edgeSet := by
    rw [h.cover,Nat.card_range_of_injective h.disjoint]
    have eq : Nat.card I = ∑ _ : I, (1:ℕ) := by simp [Nat.card_eq_fintype_card]
    rw [eq]
    simp only [Positions,Nat.card_sigma,Nat.card_fin]
    refine Finset.sum_le_sum fun i _ ↦ Nat.pos_of_ne_zero fun hz ↦ distinctEnds i ?_
    rw [hz]
  obtain ⟨pos,big,sm,lo,hi,half,_⟩ := rounding h hp enough
  let d := width (Nat.card G.edgeSet) (Nat.card I)
  have all : Result G (restrict (chunk r l d) d) (chunk r l d) d :=
    select h pos (Function.Embedding.refl _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := I) (β := Pieces l d)
    (by rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]; exact lo)
  have some := select h pos f
  exact ⟨pos,big,sm,lo,hi,⟨_,all,by rw [all.count]; exact half⟩,
    ⟨_,f,some,by rw [some.count]; exact big⟩⟩
end Segments

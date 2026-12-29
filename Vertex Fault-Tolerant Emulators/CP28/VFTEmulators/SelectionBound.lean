import VFTEmulators.CounterScreen
namespace VFTEmulators.Selective
open Finset Live Length VFTEmulators.Inter Chrono
open scoped Classical
noncomputable section
variable {V B : Type} [DecidableEq V] [Fintype V] [DecidableEq B] {k d : ℕ}
  (X : Input V) (f b : ℕ) (hd : 0 < d) (i : Fin k)
  (book : Finset (Target V)) (r : ℕ)

def breach :=
  univ.filter fun t : Length.Tape V d k => ∃ Z ∈ book,
    active X f b hd t Z ∧ d^i.val*r ≤ count X f b hd t i Z

theorem tail :
    2^r * (breach X f b hd i book r).card ≤ book.card * Fintype.card (Length.Tape V d k) := by
  apply integrateSlice hd i
  intro t
  let miss := fun Z => Bet.misses (fun c : Slice V d i.val =>
    offer X f k b (full hd t) c (check X Z)) r
  have sub : (univ.filter fun c => Function.update t i c ∈ breach X f b hd i book r) ⊆
      book.biUnion miss := by
    intro c m
    obtain ⟨_,Z,inB,h,large⟩ := mem_filter.mp (mem_filter.mp m).2
    have sz := large.trans (debit X f b hd _ i Z h)
    have no := no_hit X f b hd _ i Z h
    have eq : plug (full hd (Function.update t i c)) c = plug (full hd t) c := by
      rw [← replace hd _ i,Function.update_idem,replace hd]
    unfold issued offer demand Length.before move at sz no
    simp only [Function.update_self,eq] at sz no
    exact mem_biUnion.mpr ⟨Z,inB,mem_filter.mpr ⟨mem_univ _,sz,no⟩⟩
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  conv_rhs => rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun Z _ =>
    Bet.low (predictable X f k b (full hd t) (check X Z)) (pow_pos hd _) _

def exception (k : ℕ) := (univ : Finset (Fin k)).biUnion fun j => breach X f b hd j book r

theorem simultaneous (k : ℕ) :
    2^r * (exception X f b hd book r k).card ≤
      k * book.card * Fintype.card (Length.Tape V d k) := by
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc] using
    sum_le_sum (s := univ) (fun j _ => tail X f b hd (k := k) j book r)

theorem repair (t : Length.Tape V d k) (good : t ∉ exception X f b hd book r k)
    (D : View B (span X f b hd t) k) (real : Realizes X f b hd t D)
    (τ : ℕ) {e : Sym2 B} (m : e ∈ D.G)
    (coded : (projectEdge D.π e,psi D τ i.val e) ∈ book) :
    Chrono.mass D τ i.val e < d^i.val*r ∧
    (0 < τ → 2*((i.val+1)*2) ≤ τ → 8*k*((i.val+1)*2)*r ≤ τ →
      4*k*(∑ uv ∈ psi D τ i.val e, (rejected D τ i.val e uv).card) ≤ d^i.val) := by
  have small : Chrono.mass D τ i.val e < d^i.val*r := by
    by_contra! high
    apply good
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,_,coded,
      live X f b hd t i D real τ m,high⟩⟩
  exact ⟨small,online real τ m (small.le.trans_eq (mul_comm ..))⟩
end
end VFTEmulators.Selective

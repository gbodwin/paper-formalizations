import NotesBridge
import Encoding

/-! Dense rational LP encoding and size bounds for the corrected selector.
Bounds use the signed numerator and denominator convention of Cost.Bits. -/
open Finset GraphRegularity GraphRegularity.PositiveSelector GraphRegularity.Cost
namespace NotesBridge.LP
variable {n b s : ℕ}

abbrev Var (n : ℕ) := (Bool × Fin n) ⊕ (Fin n × Fin n)
abbrev Row (n : ℕ) := (Bool × Bool × Fin n) ⊕ ((Option Bool × Fin n × Fin n) ⊕ (Bool × Bool))

theorem dimensions (n : ℕ) :
    Fintype.card (Var n) = 2*n+n^2 ∧ Fintype.card (Row n) = 4*n+3*n^2+4 := by
  simp [Row,Var,Fintype.card_option]
  constructor <;> ring

def read (P : Point n) : Var n → ℚ
  | .inl (true,i) => P.x i
  | .inl (false,j) => P.y j
  | .inr p => P.z p

def dot (f : Var n → ℚ) (P : Point n) := ∑ k, f k * read P k
def basis (t : Var n) : Var n → ℚ := fun k => if k = t then 1 else 0

def coeff (d : Fin n → ℕ) (g : Guess n) : Row n → Var n → ℚ
  | .inl (a,true,i) => basis (.inl (a,i))
  | .inl (a,false,i) => -basis (.inl (a,i))
  | .inr (.inl (none,p)) => -basis (.inr p)
  | .inr (.inl (some a,p)) =>
      basis (.inr p) - basis (.inl (a,if a then p.1 else p.2))
  | .inr (.inr (a,true)) => basis (.inl (a,if a then g.i else g.j))
  | .inr (.inr (a,false)) => Sum.elim (fun p => if p.1 = a then (d p.2 : ℚ) else 0) (fun _ => 0)

def rhs (g : Guess n) : Row n → ℚ
  | .inl (_,u,_) => if u then 1 else 0
  | .inr (.inl _) => 0
  | .inr (.inr (_,true)) => 1
  | .inr (.inr (a,false)) => if a then g.a else g.b

def meets (d : Fin n → ℕ) (g : Guess n) (P : Point n) (r : Row n) : Prop :=
  let x := dot (coeff d g r) P
  match r with
  | .inr (.inr _) => x = rhs g r
  | _ => x ≤ rhs g r

theorem single (P : Point n) (k : Var n) : dot (basis k) P = read P k := by
  simp [dot,basis,ite_mul]

theorem negative (P : Point n) (f : Var n → ℚ) : dot (-f) P = - dot f P := by
  simp [dot,sum_neg_distrib]

theorem minus (P : Point n) (f g : Var n → ℚ) : dot (f-g) P = dot f P - dot g P := by
  simp [dot,sub_mul,sum_sub_distrib]

theorem weighted (d : Fin n → ℕ) (g : Guess n) (P : Point n) (a : Bool) :
    dot (coeff d g (.inr (.inr (a,false)))) P =
    ∑ i, (d i:ℚ) * read P (.inl (a,i)) := by
  cases a <;> simp [dot,coeff,Fintype.sum_sum_type,Fintype.sum_prod_type]

theorem encoded_iff (d : Fin n → ℕ) (g : Guess n) (P : Point n) :
    (∀ r, meets d g P r) ↔ Feas d g P := by
  simp only [Sum.forall,Prod.forall,Bool.forall_bool,Option.forall,meets,weighted]
  simp [coeff,rhs,negative,minus,single,read,Feas]
  grind

def obj (A : QMat n) : Var n → ℚ := Sum.elim (fun _ => 0) A

theorem objective (A : QMat n) (P : Point n) : dot (obj A) P = value A P := by
  simp [dot,obj,Fintype.sum_sum_type,read,value]

theorem requested {d : Fin n → ℕ} {g : Guess n} (h : g ∈ requests d) :
    g.a ≤ W d ∧ g.b ≤ W d := by
  obtain ⟨⟨⟨a,b⟩,i,j⟩,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨l,r⟩ := List.mem_product.mp (List.mem_product.mp mem).1
  obtain ⟨p,hp,ep⟩ := List.mem_range'.mp l
  obtain ⟨q,hq,eq⟩ := List.mem_range'.mp r
  change a ≤ W d ∧ b ≤ W d
  omega

theorem one_entry (k t : Var n) : Bits b ((basis k t:ℚ):ℝ) := by
  unfold basis
  split
  · simpa using (Bits.one (b := b))
  · simpa using (Bits.zero (b := b))

theorem coeff_bits (d : Fin n → ℕ) (g : Guess n) (r : Row n) (k : Var n) :
    Bits (2*W d+1) ((coeff d g r k:ℚ):ℝ) := by
  have h (t : Var n) := one_entry (b := W d) t k
  unfold coeff
  split
  · exact one_entry _ _
  · rw [Pi.neg_apply,Rat.cast_neg]; exact (one_entry _ _).neg
  · rw [Pi.neg_apply,Rat.cast_neg]; exact (one_entry _ _).neg
  · rw [Pi.sub_apply,Rat.cast_sub,two_mul]; exact (h _).sub (h _)
  · exact one_entry _ _
  · cases k with
    | inr p => simpa using (Bits.zero (b := 2*W d+1))
    | inl p =>
      simp only [Sum.elim_inl]
      split
      · rw [Rat.cast_natCast]
        have e : d p.2 ≤ W d :=
          single_le_sum (f := d) (fun i _ => Nat.zero_le _) (mem_univ _)
        exact Bits.nat (by omega)
      · simpa using (Bits.zero (b := 2*W d+1))

theorem rhs_bits {d : Fin n → ℕ} {g : Guess n} (h : g ∈ requests d) (r : Row n) :
    Bits (W d) ((rhs g r:ℚ):ℝ) := by
  unfold rhs
  split
  · split
    · simpa using (Bits.one (b := W d))
    · simpa using (Bits.zero (b := W d))
  · simpa using (Bits.zero (b := W d))
  · simpa using (Bits.one (b := W d))
  · split
    · simpa using Bits.nat (requested h).1
    · simpa using Bits.nat (requested h).2

def Input (A : QMat n) (b : ℕ) := ∀ p, Bits b (A p:ℝ)
def OutputSize (solve : Solver n) (A : QMat n) (d : Fin n → ℕ) (s : ℕ) :=
  ∀ g ∈ requests d, ∀ P, solve A d g = some P → ∀ k, Bits s (read P k : ℝ)

theorem obj_bits {A : QMat n} (ha : Input A b) (k : Var n) :
    Bits b (obj A k:ℝ) := by
  cases k with
  | inl p => simpa [obj] using (Bits.zero (b := b))
  | inr p => exact ha p

theorem dot_bits {P : Point n} {f : Var n → ℚ}
    (hf : ∀ k, Bits b (f k:ℝ)) (hp : ∀ k, Bits s (read P k:ℝ)) :
    Bits ((2*n+n^2)*(b+s+1)) (dot f P:ℝ) := by
  rw [← (dimensions n).1,dot,Rat.cast_sum]
  apply Bits.sum
  intro k
  rw [Rat.cast_mul]
  exact (hf k).mul (hp k)

theorem threshold_bits {P : Point n} (hp : ∀ k, Bits s (read P k:ℝ)) :
    ∀ t ∈ rawLevels P, Bits s (t:ℝ) := by
  intro t ht
  rcases List.mem_append.mp ht with e|e
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact hp (.inl (true,i))
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact hp (.inl (false,i))

theorem solution_bits {A : QMat n} {d : Fin n → ℕ} {solve : Solver n}
    (ha : Input A b) (size : OutputSize solve A d s)
    {g : Guess n} (hg : g ∈ requests d) {P : Point n}
    (he : solve A d g = some P) :
    (∀ t ∈ rawLevels P, Bits s (t:ℝ)) ∧
    (∀ r, Bits ((2*n+n^2)*(2*W d+1+s+1)) (dot (coeff d g r) P:ℝ)) ∧
    Bits ((2*n+n^2)*(b+s+1)) (value A P:ℝ) := by
  have hp := size g hg P he
  rw [← objective]
  exact ⟨threshold_bits hp,fun r => dot_bits (coeff_bits d g r) hp,dot_bits (obj_bits ha) hp⟩

/-- Every partial sum admits the same size bound as the full accumulation. -/
theorem partial_sum {I : Type} [Fintype I] {f : I → ℚ} (hf : ∀ i, Bits b (f i:ℝ))
    (u : Finset I) : Bits (Fintype.card I*(b+1)) ((∑ i ∈ u, f i:ℚ):ℝ) := by
  classical
  have e : ∑ i ∈ u, f i = ∑ i, if i ∈ u then f i else 0 := by
    simp [sum_ite_mem]
  rw [e,Rat.cast_sum]
  apply Bits.sum
  intro i
  split
  · exact hf i
  · simpa using (Bits.zero (b := b))

theorem numerator {A : QMat n} (ha : Input A b) (C : Pair n) :
    Bits (n^2*(b+1)) (Search.num A C:ℝ) := by
  rw [Search.num]
  have h := partial_sum (I := V n × V n) (b := b)
    (f := fun i => if inside C i then A i else 0)
    (fun i => by split; exact ha i; simpa using (Bits.zero (b := b))) univ
  simpa only [Fintype.card_prod,V,Fintype.card_fin,pow_two] using h

theorem denominator (d : Fin n → ℕ) (C : Pair n) :
    Bits (W d+W d) (Search.den (costsQ d) C:ℝ) := by
  rw [den_eq,Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast]
  exact (Bits.nat (vol_bound d C.1)).mul (Bits.nat (vol_bound d C.2))

def scoreBits (n b w : ℕ) := n^2*(b+1)+n^2*(b+1)+(w+w)

theorem key_bits {A : QMat n} (ha : Input A b) (d : Fin n → ℕ) (C : Pair n) :
    Bits (scoreBits n b (W d)) (Search.key (Search.num A) (costsQ d) C:ℝ) := by
  have h := numerator ha C
  rw [Search.key,Rat.cast_div,Rat.cast_mul,Rat.cast_abs]
  exact (h.mul h.abs).div (denominator d C)

theorem comparison_bits {A : QMat n} (ha : Input A b) (d : Fin n → ℕ) (C D : Pair n) :
    Bits (2*scoreBits n b (W d)+1)
      ((Search.key (Search.num A) (costsQ d) C - Search.key (Search.num A) (costsQ d) D:ℚ):ℝ) := by
  rw [Rat.cast_sub,two_mul]
  exact (key_bits ha d C).sub (key_bits ha d D)

theorem pad_bits {m : ℕ} {A : Data m n} (ha : ∀ i j, Bits b (A i j:ℝ)) :
    Input (pad A) b := by
  intro p
  unfold pad
  split
  · exact ha _ _
  · simpa using (Bits.zero (b := b))

theorem result_bits {m : ℕ} {A : Data m n} (ha : ∀ i j, Bits b (A i j:ℝ))
    (solve : Solver (m+n)) :
    Bits (scoreBits (m+n) b (m+n)) ((result solve A).2:ℝ) := by
  let B := chooseMasks solve A
  have h := numerator (pad_bits ha) (extend B)
  rw [← rect_eq,block_sum,trim_extend] at h
  have k : (result solve A).2 = square A B := rfl
  rw [k,score_square,CutReview.score,div_pow,sq_abs,Real.sq_sqrt (by positivity),pow_two]
  have l : B.1.card ≤ m := by simpa using card_le_univ B.1
  have r : B.2.card ≤ n := by simpa using card_le_univ B.2
  exact (h.mul h).div ((Bits.nat (l.trans (Nat.le_add_right m n))).mul
    (Bits.nat (r.trans (Nat.le_add_left n m))))

/-- Generic rational linear programs of the required dimensions. The last four
rows are equalities and the remaining rows are weak upper bounds. -/
structure Program (n : ℕ) where
  left : Row n → Var n → ℚ
  right : Row n → ℚ
  goal : Var n → ℚ

def program (A : QMat n) (d : Fin n → ℕ) (g : Guess n) : Program n :=
  ⟨coeff d g,rhs g,obj A⟩

def unpack (x : Var n → ℚ) : Point n :=
  ⟨fun i => x (.inl (true,i)),fun i => x (.inl (false,i)),fun p => x (.inr p)⟩

theorem read_unpack (x : Var n → ℚ) : read (unpack x) = x := by
  funext i
  rcases i with ⟨a,i⟩|p
  · cases a <;> rfl
  · rfl

def Program.valid (M : Program n) (x : Var n → ℚ) :=
  ∀ r, let z := ∑ i, M.left r i * x i
       match r with
       | .inr (.inr _) => z = M.right r
       | _ => z ≤ M.right r

def Program.bounded (M : Program n) :=
  ∀ x, M.valid x → ∀ k, 0 ≤ x k ∧ x k ≤ 1

def Program.fits (M : Program n) (u : ℕ) :=
  (∀ r k, Bits u (M.left r k:ℝ)) ∧ (∀ r, Bits u (M.right r:ℝ)) ∧
  (∀ k, Bits u (M.goal k:ℝ))

theorem fits {A : QMat n} {d : Fin n → ℕ} {g : Guess n}
    (ha : Input A b) (hg : g ∈ requests d) :
    (program A d g).fits (b+2*W d+1) :=
  ⟨fun r k => (coeff_bits d g r k).mono (by omega),
    fun r => (rhs_bits hg r).mono (by omega),fun k => (obj_bits ha k).mono (by omega)⟩

theorem valid_iff (A : QMat n) (d : Fin n → ℕ) (g : Guess n) (P : Point n) :
    (program A d g).valid (read P) ↔ Feas d g P :=
  encoded_iff d g P

theorem bounded (A : QMat n) (d : Fin n → ℕ) (g : Guess n) :
    (program A d g).bounded := by
  intro x h k
  rw [← read_unpack x] at h ⊢
  obtain ⟨hx,hy,_,_,_,_,hz⟩ := (valid_iff _ _ _ _).mp h
  rcases k with ⟨a,i⟩|p
  · cases a
    · exact hy i
    · exact hx i
  · exact ⟨(hz p).1,(hz p).2.1.trans (hx p.1).2⟩

abbrev Optimizer (n : ℕ) := Program n → Option (Var n → ℚ)

def Exact (L : Optimizer n) :=
  ∀ M : Program n, M.bounded → ∀ x, M.valid x →
    ∃ y, L M = some y ∧ M.valid y ∧ (∑ k, M.goal k*x k) ≤ ∑ k, M.goal k*y k

def OutputBound (L : Optimizer n) (u s : ℕ) :=
  ∀ M : Program n, M.bounded → M.fits u →
    ∀ y, L M = some y → ∀ k, Bits s (y k:ℝ)

def adapter (L : Optimizer n) : Solver n :=
  fun A d g => (L (program A d g)).map unpack

theorem solves {L : Optimizer n} (h : Exact L) (A : QMat n) (d : Fin n → ℕ) :
    solvesLP (adapter L) A d := by
  intro g P hp
  obtain ⟨y,e,hy,best⟩ := h _ (bounded A d g) _ ((valid_iff A d g P).mpr hp)
  refine ⟨unpack y,by rw [adapter,e]; rfl,?_,?_⟩
  · rw [← valid_iff A,read_unpack]
    exact hy
  · rw [← objective,← objective,dot,dot,read_unpack]
    exact best

theorem output_size {A : QMat n} {d : Fin n → ℕ} {L : Optimizer n}
    (ha : Input A b) (hl : OutputBound L (b+2*W d+1) s) :
    OutputSize (adapter L) A d s := by
  intro g hg P h k
  obtain ⟨y,e,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [read_unpack]
  exact hl _ (bounded A d g) (fits ha hg) _ e k

/-- For any nonnegative rational square input, every requested LP fits the
given coefficient budget. The output-size premise is only for the external
optimizer. The exact key bound holds for all masks at all scan stages. -/
theorem selector {A : QMat n} {d : Fin n → ℕ} {L : Optimizer n}
    (ha : Input A b) (hn : ∀ p, 0 ≤ A p) (hw : 0 < W d)
    (exactLP : Exact L) (size : OutputBound L (b+2*W d+1) s) :
    (requests d).length = (W d)^2*n^2 ∧
    (pool (adapter L) A d).length ≤ 2*n*((W d)^2*n^2) ∧
    (∀ g ∈ requests d, (program A d g).bounded ∧ (program A d g).fits (b+2*W d+1) ∧
      ∀ P, adapter L A d g = some P →
        (∀ t ∈ rawLevels P, Bits s (t:ℝ)) ∧
        (∀ r, Bits ((2*n+n^2)*(2*W d+1+s+1)) (dot (coeff d g r) P:ℝ)) ∧
        Bits ((2*n+n^2)*(b+s+1)) (value A P:ℝ)) ∧
    (∀ C, Bits (scoreBits n b (W d)) (Search.key (Search.num A) (costsQ d) C:ℝ)) ∧
    ∃ D, select (adapter L) A d = some D ∧ 0 < volN d D.1 ∧ 0 < volN d D.2 ∧
      ∀ C : Pair n, 0 < volN d C.1 → 0 < volN d C.2 →
        |Layers.ratio (matrix A) (costs d) C| ≤ |Layers.ratio (matrix A) (costs d) D| :=
  ⟨calls d,count _ _ _,fun g hg => ⟨bounded A d g,fits ha hg,
    fun _ he => solution_bits ha (output_size ha size) hg he⟩,
    key_bits ha d,absolute hn (solves exactLP A d) hw⟩

theorem rectangular {m : ℕ} {A : Data m n} {L : Optimizer (m+n)}
    (ha : ∀ i j, Bits b (A i j:ℝ)) (hn : ∀ i j, 0 ≤ A i j)
    (exactLP : Exact L) (size : OutputBound L (b+2*(m+n)+1) s) :
    let out := result (adapter L) A
    OutputSize (adapter L) (pad A) (unit _) s ∧
    Bits (scoreBits (m+n) b (m+n)) (out.2:ℝ) ∧
    (0 < m → 0 < n → out.1.1.Nonempty ∧ out.1.2.Nonempty) ∧
    CutReview.score (real A) out.1.1 out.1.2 = Notes.topCut 1 (real A) ∧
    0 ≤ out.2 ∧ (out.2:ℝ) = Notes.topCut 1 (real A) ^ 2 ∧
    Real.sqrt (out.2:ℝ) = Notes.topCut 1 (real A) := by
  have hw : W (unit (m+n)) = m+n := by simp [W,unit]
  refine ⟨output_size (pad_bits ha) ?_, result_bits ha _,
    correct hn (fun _ _ => solves exactLP _ _)⟩
  rwa [hw]

end NotesBridge.LP

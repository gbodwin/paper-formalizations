import VFTEmulators.EdgeProgram
import VFTEmulators.ScanSetup
namespace VFTEmulators.Fast
open Finset
variable {n t f : ℕ}
abbrev Entry (n : ℕ) := Fin n × Fin n × Bool
abbrev Table (n : ℕ) := List (Entry n × ℕ)

def rows (n : ℕ) := (List.finRange n).flatMap fun x => (List.finRange n).map fun y => (x,y)
def emit (A : Matrix n) (w : Coins n t) (d : ℕ) (p : Fin n × Fin n) : Entry n × ℕ :=
  let z := run A w (cell t d p.1 p.2)
  ((p.1,p.2,z.1),z.2+6)

def evaluate (A : Matrix n) (w : Coins n t) (d : ℕ) : Table n :=
  (rows n).map (emit A w d)

def work (out : Table n) := (out.map Prod.snd).sum

/-- Mathematical interpretation of the returned Boolean matrix. -/
def denotes (out : Table n) (H : Graph (Fin n)) :=
  ∀ x y b, (x,y,b) ∈ out.map Prod.fst ↔ (b = true ↔ s(x,y) ∈ H)

theorem rows_length (n : ℕ) : (rows n).length = n*n := by
  simp [rows,List.length_flatMap]

theorem evaluate_spec (A : Matrix n) (w : Coins n t) (d : ℕ) {G : Graph (Fin n)}
    (h : ∀ a b, A a b = true ↔ Adj G a b) :
    denotes (evaluate A w d) (result G d w) := by
  intro x y b
  rw [← cell_spec A w x y d h]
  have mem (a b : Fin n) : (a,b) ∈ rows n := by simp [rows]
  simp only [evaluate,List.map_map,Function.comp_apply,List.mem_map,Prod.exists,emit,Prod.mk.injEq]
  constructor
  · rintro ⟨a,z,_,rfl,rfl,rfl⟩
    rfl
  intro eq
  exact ⟨x,y,mem x y,rfl,rfl,Bool.eq_iff_iff.mpr eq.symm⟩

theorem evaluate_work (A : Matrix n) (w : Coins n t) (d : ℕ) :
    work (evaluate A w d) ≤ n*n*(cellLimit n t+6) := by
  unfold work evaluate
  rw [← rows_length n]
  generalize rows n = l
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm (l.length*_)]
    exact Nat.add_le_add (Nat.add_le_add_right (cell_work A w p.1 p.2 d) 6) ih

def draws (n f : ℕ) (four : Bool) := slots n f (setup n f four n)
abbrev Random (n f : ℕ) (four : Bool) := Coins n (draws n f four)

def program (A : Matrix n) (f : ℕ) (four : Bool) (w : Random n f four) : Table n :=
  evaluate A w ((setup n f four n).root+f)

def bitCount (n f : ℕ) (four : Bool) := draws n f four * (2*width n)
def ticks (A : Matrix n) (f : ℕ) (four : Bool) (w : Random n f four) :=
  (setup n f four n).ticks + 16 + bitCount n f four + work (program A f four w)

def drawPoly (n : ℕ) := 4*(n*n+1)*(n*(6*n))
def poly (n : ℕ) := 6+n*24+16+drawPoly n*(2*n)+
    n*n*(12*n+2*drawPoly n*(12*n+12)+27+6)

theorem tape_card (n f : ℕ) (four : Bool) :
    Fintype.card (Random n f four) = 2^bitCount n f four := by
  simp only [Random,Coins,Draw,Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_bool,bitCount,← pow_add,← pow_mul,two_mul]
  rw [mul_comm (draws ..)]

theorem time (A : Matrix n) (four : Bool) (hfn : f ≤ n) (w : Random n f four) :
    ticks A f four w ≤ poly n := by
  have r : draws n f four ≤ drawPoly n := (ready four hfn).2.2.1.le.trans (slots_le four hfn)
  have h : width n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold ticks program
  rw [(ready four hfn).2.2.2]
  apply (Nat.add_le_add_left (evaluate_work A w _) _).trans
  unfold cellLimit poly bitCount
  gcongr
end VFTEmulators.Fast

import VFTEmulators.StreamMeter
namespace VFTEmulators.Stream
open Finset Live Length
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {k f b d n : ℕ}
local notation "N" => Fintype.card V

def wideTicks (w k d M : ℕ) := 256*(1+k*M)*(w+2+d*(k*M))^2
def unitTicks (n k d : ℕ) := wideTicks (bits n k) k d 1
def expensive (n k d : ℕ) := wideTicks (bits n k) k d (2^depth n k)
def surcharge (n k d : ℕ) := n*n*(n*n*k)*unitTicks n k d
def initTicks (n f k : ℕ) :=
  1+upper n f k*(16*k+64) + (64*(n*n)*(n*n)+4) + upkeep n + 128*(bits n k+1)
def worst (n f k : ℕ) := initTicks n f k + scanWork n k 0
def expected (n f k : ℕ) := worst n f k + surcharge n k (upper n f k)

theorem digits_fit (n k d : ℕ) :
    alphabet n k d ≤ 2^(bits n k+d*(k*2^depth n k)) := by
  rw [pow_add,pow_mul 2 d]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem cell_fit (h : History V) (e : Sym2 V) (b : ℕ) (v : V) (i : ℕ) (s : Cell V) :
    layer h e b v i s ≤ N^i := by
  obtain ⟨x,y,t⟩ := s
  rw [cell_count]
  have h := sum_le_sum (s := univ) (fun l _ =>
    show (if finish h e b v x y t (l : List.Vector V i).toList then 1 else (0:ℕ)) ≤ 1
      from by split <;> decide)
  rw [sum_const,card_univ,smul_eq_mul,mul_one,
    Fintype.card_congr (Equiv.vectorEquivFin V i),Fintype.card_fun,Fintype.card_fin] at h
  exact h

theorem expensive_le (n k d : ℕ) :
    expensive n k d ≤ unitTicks n k d * (2^depth n k)^3 := by
  let M := 2^depth n k
  let w := bits n k
  have pos : 1 ≤ M := by change 0 < M;unfold M;positivity
  have v : 1+k*M ≤ (1+k*1)*M := by rw [add_mul,one_mul,mul_one];omega
  have u : w+2+d*(k*M) ≤ (w+2+d*(k*1))*M := by
    rw [add_mul (w+2),mul_one,mul_assoc]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ pos) _
  unfold expensive unitTicks wideTicks
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 256 v) (Nat.pow_le_pow_left u 2)).trans_eq
  unfold w M;ring

def highQuery (b : ℕ) (z : Random V k d) : Query V k :=
  fun a h =>
    let r := request b z a h
    (r.1,prefixTicks N k + if r.2 then expensive N k d else 0)

def shortQuery (d b : ℕ) (z : Seed V k (cells N k)) : Query V k :=
  fun a h => (quick b (binary N d k) z a h,prefixTicks N k)

def header (X : Input V) (f k : ℕ) :=
  (tune N f k (upper N f k)).2 + Dual.sortCharge X.G.card + upkeep N + 128*(bits N k+1)

omit [DecidableEq V] in
theorem header_le (X : Input V) (f : ℕ) (hk : 0 < k) : header X f k ≤ initTicks N f k := by
  rw [header,tuned N f hk]
  have h := Dual.sort_le X.G.card
  have m := Dual.graph_order X.G
  have z : Dual.sortCharge X.G.card ≤ 64*(N*N)*(N*N)+4 := h.trans (by gcongr)
  unfold initTicks
  dsimp only;omega

def fullCost (X : Input V) (f : ℕ) (A : Query V k) :=
  header X f k + (charge X f A).2

theorem high_charge (X : Input V) (f b : ℕ) (hk : 0 < k) (hd : 0 < d) (z : Random V k d) :
    (charge X f (highQuery b z)).1.2 = scan X f (lazyAsk b z) ∧
    fullCost X f (highQuery b z) ≤ worst N f k +
      if encode V k d z ∈ delay V k d then surcharge N k d * (2^depth N k)^3 else 0 := by
  let w := if encode V k d z ∈ delay V k d then expensive N k d else 0
  have per (a : Group V k) (h : History V) :
      (highQuery b z a h).2 ≤ prefixTicks N k + w := by
    by_cases mem : encode V k d z ∈ delay V k d
    · simp only [highQuery,w,ite_eq_left mem];split <;> omega
    simp [highQuery,w,mem,no_extra hd b z mem]
  obtain ⟨eq,c⟩ := charge_ok X f (highQuery b z) w per
  refine ⟨eq,(Nat.add_le_add (header_le X f hk) c).trans ?_⟩
  unfold worst scanWork perEdge surcharge w
  split
  · have p := Nat.mul_le_mul_left (N*N*(N*N*k)) (expensive_le N k d)
    linarith only [p]
  simp
end
end VFTEmulators.Stream

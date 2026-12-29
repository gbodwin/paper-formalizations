import VFTEmulators.MinimumTrace
namespace VFTEmulators.Finder
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {G H : Graph V} {F : Finset V}
    {x y : V} {u t : ℕ}
local notation "N" => Fintype.card V

/-- One charged block allows a constant number of vertex operations,
adjacency and bitset operations, list steps, or record copies. A set
has at most N positions. Charge every filtered entry, even on misses. -/
def hopCharge (G : Graph V) (F : Finset V) (z : V) : ℕ → ℕ
  | 0 => 1
  | t+1 => hopCharge G F z t + N*(1+(Dual.row G F z t).length)

def attachCharge (G : Graph V) (F : Finset V) (u : ℕ) (p : Entry V) :=
  hopCharge G F p.2.1 (u-p.1) + (Dual.row G F p.2.1 (u-p.1)).length + 2

def tableCharge (G H : Graph V) (F : Finset V) (y : V) : ℕ → ℕ
  | 0 => 1
  | t+1 =>
    let T := layers G H F y t
    tableCharge G H F y t + T.length + N*(1+(T.map (attachCharge G F (t+1))).sum)

def charge (G H : Graph V) (F : Finset V) (y : V) (t : ℕ) :=
  tableCharge G H F y t + (layers G H F y t).length + 2

def hopBound (n t : ℕ) := 1+t*(n*(1+n))
def lengthBound (n t : ℕ) := (t+1)*n
def oneLayer (n t : ℕ) :=
  lengthBound n t + n*(1+lengthBound n t*(hopBound n t+n+2))
def queryBound (n t : ℕ) := (1+t*oneLayer n t)+lengthBound n t+2

theorem hops (G : Graph V) (F : Finset V) (z : V) (t : ℕ) :
    hopCharge G F z t ≤ hopBound N t := by
  unfold hopBound
  induction t with
  | zero => simp [hopCharge]
  | succ t ih =>
    rw [hopCharge,Nat.succ_mul,← add_assoc]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Dual.row_size ..) _))

theorem attaches (G : Graph V) (F : Finset V) (le : u ≤ t) (T : Table V) :
    (T.map (attachCharge G F u)).sum ≤ T.length*(hopBound N t+N+2) := by
  induction T with
  | nil => simp
  | cons p ps ih =>
    have h : hopCharge G F p.2.1 (u-p.1) ≤ hopBound N t :=
      (hops ..).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (ps.length*_)]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h (Dual.row_size ..)) _) ih

theorem table_work (G H : Graph V) (F : Finset V) (y : V) (le : u ≤ t) :
    tableCharge G H F y u ≤ 1+u*oneLayer N t := by
  induction u with
  | zero => simp [tableCharge]
  | succ u ih =>
    have sz : (layers G H F y u).length ≤ lengthBound N t :=
      (length ..).trans (Nat.mul_le_mul_right _ (by omega : u+1 ≤ t+1))
    have h := (attaches G F le (layers G H F y u)).trans (Nat.mul_le_mul_right _ sz)
    rw [tableCharge,Nat.succ_mul,← add_assoc]
    rw [add_assoc]
    exact Nat.add_le_add (ih (by omega)) (Nat.add_le_add sz
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)))

theorem work (G H : Graph V) (F : Finset V) (y : V) (t : ℕ) :
    charge G H F y t ≤ queryBound N t :=
  Nat.add_le_add_right (Nat.add_le_add (table_work G H F y le_rfl) (length ..)) _

def loop (G H : Graph V) (x y : V) (t : ℕ) : ℕ → Finset V → Finset V × ℕ
  | 0, F => (F,1)
  | fuel+1, F =>
    let c := charge G H F y t
    match oracle G H x y t F with
    | none => (F, c+1)
    | some S =>
      let r := loop G H x y t fuel (F ∪ interior S x y)
      (r.1, c+2+r.2)

theorem loop_bound (G H : Graph V) (x y : V) (t fuel : ℕ) (F : Finset V) :
    (loop G H x y t fuel F).2 ≤ fuel*(queryBound N t+2)+1 := by
  induction fuel generalizing F with
  | zero => simp [loop]
  | succ i ih =>
    have h := work G H F y t
    rw [loop,Nat.succ_mul]
    dsimp only
    split
    · simp only;omega
    · rename_i S _
      have a := ih (F ∪ interior S x y)
      dsimp only
      omega
end
end VFTEmulators.Finder

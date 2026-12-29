import ReachabilityPreservers.ShortProof

namespace ReachabilityPreservers.MDGC.Sparse
open ReachabilityPreservers.Short
open Finset (card_le_univ sum_add_distrib)
deriving instance DecidableEq for Term
variable {V : Type*}

def fees (a : Addr) : Tree V → List (Term V)
  | .nil | .leaf _ => []
  | .gate E _ t => List.replicate E.card (.cap (some a)) ++ fees (false::a) t
  | .fork l r => fees (false::a) l ++ fees (true::a) r

theorem price (x : Assignment V) (t : Tree V) (a : Addr) :
    ((fees a t).map (eval x)).sum = bill (fill x.gate a t) := by
  induction t generalizing a with
  | nil | leaf => simp [fees,bill,fill]
  | gate E q t h => simp [fees,bill,fill,h,List.sum_replicate,eval,Sep.read,mul_comm]
  | fork l r h k => simp [fees,bill,fill,h,k]

theorem fee_size [Fintype V] (t : Tree V) (a : Addr) :
    (fees a t).length ≤ size t * (Fintype.card V)^2 := by
  induction t generalizing a with
  | nil | leaf => simp [fees]
  | gate E q t h =>
    have e : E.card ≤ Fintype.card V ^ 2 := by
      simpa [sq] using card_le_univ E
    simp only [fees,List.length_append,List.length_replicate,size,add_mul,one_mul]
    have := h (false::a)
    omega
  | fork l r h k =>
    simp only [fees,List.length_append,size,add_mul,one_mul]
    have := h (false::a)
    have := k (true::a)
    omega

def constant : Term V → ℤ
  | .cap none => 1
  | _ => 0

variable [DecidableEq V]
def entry (t : Term V) (u : Term V) : ℤ :=
  match t with
  | .zero | .cap none => 0
  | _ => if t=u then 1 else 0

def tally (l : List (Term V)) (f : Term V → ℤ) : ℤ := (l.map f).sum

omit [DecidableEq V] in
theorem many (l : List (Term V)) (f : Term V → ℤ) (u : ∀ t, (f t).natAbs ≤ 1) :
    (tally l f).natAbs ≤ l.length := by
  induction l with
  | nil => simp [tally]
  | cons a l h =>
    change (f a+tally l f).natAbs ≤ l.length+1
    exact (Int.natAbs_add_le _ _).trans (by have := u a;omega)

omit [DecidableEq V] in
theorem unit_constant (t : Term V) : (constant t).natAbs ≤ 1 := by
  rcases t with _|(_|a)|_|_ <;> simp [constant]

theorem unit_entry (t u : Term V) : (entry t u).natAbs ≤ 1 := by
  rcases t with _|(_|a)|_|_ <;> simp [entry] <;> split <;> simp

variable {s : Finset (Term V)}
def readAt (x : ↥s → ℚ) (t : Term V) : ℚ := if h : t ∈ s then x ⟨t,h⟩ else 0
def unpack (x : ↥s → ℚ) : Assignment V :=
  ⟨fun a => readAt x (.cap (some a)),fun i a => readAt x (.aux i a),fun p => readAt x (.paid p)⟩

def represents (x : ↥s → ℚ) (y : Assignment V) :=
  ∀ t ∈ s, val (fun i : ↥s => entry t i.val) x + constant t = eval y t

theorem delta (x : ↥s → ℚ) (t : Term V) (m : t ∈ s) :
    val (fun i : ↥s => if t=i.val then 1 else 0) x = x ⟨t,m⟩ := by
  let u : ↥s := ⟨t,m⟩
  have r (i : ↥s) : t=i.val ↔ u=i := ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  simp [val,r,ite_mul,u]

theorem unpacked (x : ↥s → ℚ) : represents x (unpack x) := by
  intro t m
  rcases t with _|(_|a)|_|_ <;>
    simp only [entry,constant,eval,unpack,Sep.read,readAt,dite_eq_left m] <;>
    first | rw [delta x _ m];simp | simp [val]

theorem packed (y : Assignment V) (s : Finset (Term V)) :
    represents (s := s) (fun i => eval y i.val) y := by
  intro t m
  rcases t with _|(_|a)|_|_ <;> simp only [entry,constant] <;>
    first | rw [delta _ _ m];simp | simp [val,eval,Sep.read]

theorem total {x : ↥s → ℚ} {y : Assignment V} (u : represents x y)
    (l : List (Term V)) (m : ∀ t ∈ l, t ∈ s) :
    val (fun i : ↥s => tally l (fun t => entry t i.val)) x + tally l constant =
      (l.map (eval y)).sum := by
  induction l with
  | nil => simp [val,tally]
  | cons a l h =>
    have e := u a (m a (by simp))
    have g := h fun t b => m t (by simp [b])
    simp only [tally,List.map_cons,List.sum_cons,val,Int.cast_add,add_mul,sum_add_distrib] at e g ⊢
    linarith
end ReachabilityPreservers.MDGC.Sparse

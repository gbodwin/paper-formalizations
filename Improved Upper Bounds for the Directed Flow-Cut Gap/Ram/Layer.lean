import Ram.Probes
namespace Directed.Ram
open Serial Difference Program
variable {N : Type} [Fintype N] [LinearOrder N] (M : N → N → Bool) (D : Arcs N) (b : N)

def origin (a : N) : Paid (Option (List N)) :=
  let z := hasEdge D a b (boolRows M)
  (if a=b ∨ z.1 then some [] else none,z.2+5)

def improve (s : Store N (Option (List N))) (a : N) :=
  let t := candidates M D a b s
  ((prefer t.1).1,t.2)

def layers : ℕ → Paid (Store N (Option (List N)))
 | 0 => write (Ram.ids N) (origin M D b)
 | k+1 =>
   let z := layers k
   let t := write (Ram.ids N) (improve M D b z.1)
   (t.1,z.2+(6+t.2))

theorem layers_spec (k : ℕ) :
    let r := Fintype.card N
    let f := probeFee r D.length
    let t := layers M D b k
    t.1 = Ram.table (Ram.ids N) (layer (edge M D) b k).1 ∧
    t.2 ≤ (1+r*(f+7))+k*(6+1+r*(12+(r+1)*f+7)) := by
  intro r f
  induction k with
  | zero =>
    constructor
    · simp only [layers,write_eq,layer,cache_eq,origin,(has_spec ..).1]; rfl
    have p (a : N) : (origin M D b a).2 ≤ f := by
      have z := (has_spec M D a b).2
      dsimp only [origin,f,probeFee,r]; omega
    simpa only [Ram.ids_size,Nat.zero_mul,Nat.add_zero,layers] using
      (write_fee (l:=Ram.ids N) (fun a _ => p a))
  | succ k ih =>
    let prev := (layer (edge M D) b k).1
    let s := Ram.table (Ram.ids N) prev
    have p (a : N) : (improve M D b s a).2 ≤ 12+(r+1)*f :=
      (candidate_spec M D a b prev).2
    have v := write_fee (l:=Ram.ids N) (fun a _ => p a)
    rw [Ram.ids_size] at v
    dsimp only [layers]
    rw [ih.1]
    constructor
    · simp only [write_eq,improve,(candidate_spec ..).1,layer,cache_eq]
    rw [Nat.succ_mul k,← Nat.add_assoc (1+r*(f+7))]
    apply Nat.add_le_add ih.2
    rw [Nat.add_assoc 6 1]
    exact Nat.add_le_add_left v _

def routeTable (a : N) :=
  let t := layers M D b (Fintype.card N)
  let p := get none a t.1
  (p.1,t.2+p.2)
theorem route_spec (a : N) :
    (routeTable M D b a).1 = Serial.find M D a b ∧
    (routeTable M D b a).2 ≤ pathTable (Fintype.card N) D.length := by
  obtain ⟨x,y⟩ := layers_spec M D b (Fintype.card N)
  dsimp only [routeTable]
  rw [x,get_eq _ _ (Ram.ids_all a)]
  refine ⟨rfl,Nat.add_le_add y ?_⟩
  apply (get_fee ..).trans
  simp [Ram.table]
end Directed.Ram

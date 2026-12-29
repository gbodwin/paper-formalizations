import BitStack
namespace GraphRegularity.Occ.Stack
def keep (k : ℕ) (v : List Bool) := !((v.drop k).contains true)
def price (k n : ℕ) := 2*n+k+3

theorem readRun (v : List Bool) (r o : Tape) (k : ℕ) (h : k ≤ v.length) :
    step^[v.length] ⟨.read true,row v ++ r,[],k,0,o⟩ =
      ⟨.read (keep k v),none::r,v.reverse,0,k,o⟩ := by
  let x := v.take k
  let y := v.drop k
  have hx : x.length = k := by simp [x,h]
  have u : x ++ y = v := List.take_append_drop _ _
  have e := prefixRun x [] (y.map some ++ none::r) o 0
  rw [List.append_nil,Nat.zero_add,hx] at e
  have g : row v ++ r = x.map some ++ (y.map some ++ none::r) := by
    rw [← u]; simp [row]
  rw [g,show v.length = y.length + k by rw [← u,List.length_append,hx,add_comm],
    Function.iterate_add_apply,e,suffixRun]
  have t : v.reverse = y.reverse ++ x.reverse := by rw [← u,List.reverse_append]
  rw [t,Bool.true_and]
  rfl

theorem oneRow (v : List Bool) (r o : Tape) (k : ℕ) (h : k ≤ v.length) :
    step^[price k v.length] ⟨.read true,row v ++ r,[],k,0,o⟩ =
      ⟨.read true,r,[],k+1,0,if keep k v then row v ++ o else o⟩ := by
  have e : price k v.length = 1+(k+(1+(v.reverse.length+(1+v.length)))) := by
    unfold price
    rw [List.length_reverse]
    omega
  rw [e,Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,
    Function.iterate_add_apply,Function.iterate_add_apply,readRun v r o k h,
    Function.iterate_one,step,drainRun,step,resetRun,step]
  cases h' : keep k v <;> simp [row]

def gather : ℕ → List (List Bool) → List (List Bool)
  | _,[] => []
  | k,v::vs => if keep k v then v::gather (k+1) vs else gather (k+1) vs

def ticks (n : ℕ) : ℕ → ℕ → ℕ
  | _,0 => 1
  | k,m+1 => ticks n (k+1) m + price k n

theorem cap (n k m : ℕ) (h : k + m ≤ n+1) : ticks n k m ≤ 1 + m*(3*n+3) := by
  induction m generalizing k with
  | zero => simp [ticks]
  | succ m ih =>
    rw [ticks,Nat.succ_mul,← add_assoc]
    exact Nat.add_le_add (ih _ (by omega)) (by unfold price; omega)

theorem allRows (n k : ℕ) (vs : List (List Bool)) (o : Tape)
    (well : ∀ v ∈ vs, v.length = n) (h : k + vs.length ≤ n+1) :
    step^[ticks n k vs.length] ⟨.read true,tape vs,[],k,0,o⟩ =
      ⟨.stop,[],[],k+vs.length,0,tape (gather k vs).reverse ++ o⟩ := by
  induction vs generalizing k o with
  | nil => simp [tape,ticks,gather,step]
  | cons v vs ih =>
    have e := well v (by simp)
    have hh : ∀ w ∈ vs, w.length = n := fun w hw => well w (by simp [hw])
    rw [List.length_cons] at h
    have g : tape (v::vs) = row v ++ tape vs := by simp [tape]
    have j := oneRow v (tape vs) o k (by omega)
    rw [e] at j
    rw [List.length_cons,ticks,g,Function.iterate_add_apply,j,ih _ _ hh (by omega),gather]
    rw [show k+1+vs.length=k+(vs.length+1) by omega]
    cases a : keep k v <;> simp [tape]
end GraphRegularity.Occ.Stack

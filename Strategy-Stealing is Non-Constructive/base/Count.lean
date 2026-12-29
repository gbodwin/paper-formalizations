import Lower
namespace Steal.Single
open Code
variable {b : Base} {s t : Store} {x y z i j N K U : Nat} {a : Op}
theorem swap (s : Store) {x y : Nat} (h : x ≠ y) (u v : Nat) :
    putR (putR s x u) y v = putR (putR s y v) x u := by
  funext k; unfold putR; split <;> split <;> grind
theorem Run.thenClear {p : Bits} (h : Run b a s (putR t x y) p K) (zero : t x = 0) :
    Run b (a ;;ₛ .clear x) s t p (K+1) := by
  have r := Run.seq h (Run.clear (x:=x))
  rwa [overwrite,replace _ _ _ zero,List.append_nil] at r

theorem iterate {g : Test} (S : Nat → Store) (R P : Nat → Bits)
    (last : R N = []) (next : ∀ i, i < N → R i = P i ++ R (i+1))
    (guard : ∀ i, i ≤ N → g.holds b (S i) = decide (i < N))
    (body : ∀ i, i < N → Run b a (S i) (S (i+1)) (P i) K) :
    Run b (.loop g a) (S 0) (S N) (R 0) (N*(K+1)+1) := by
  suffices ∀ m i, i+m=N → Run b (.loop g a) (S i) (S N) (R i) (m*(K+1)+1) from
    this N 0 (by omega)
  intro m
  induction m with
  | zero =>
    intro i e; simp at e; subst i
    rw [last,Nat.zero_mul]; exact .done (by simp [guard])
  | succ m ih =>
    intro i h
    have d : i < N := by omega
    rw [next i d,Nat.succ_mul]
    exact (Run.again (by rw [guard i (by omega)]; simp [d]) (body i d)
      (ih (i+1) (by omega))).more (by omega)

def Prefix (b : Base) (a : Table) := ∀ i v, a.bits[i]? = some v → b.read i = some v
theorem Prefix.test {a : Table} (h : Prefix b a) (i : Nat) (d : i ≤ a.n) :
    (b.read i == some true) = decide (i < a.n) := by
  by_cases e : i < a.n
  · have z : a.bits[i]? = some true := by
      rw [Table.bits,List.getElem?_append_left (by simpa using e)]
      simp [e]
    simp [h _ _ z,e]
  · have z : a.bits[a.n]? = some false := by
      rw [Table.bits,List.getElem?_append_right (by simp)]; simp
    have : i=a.n := by omega
    subst i; simp [h _ _ z]

def scan (x : Nat) (g : Test) : Op := .loop g (.inc x)
theorem scanOK {g : Test} (zero : s x = 0)
    (test : ∀ i, i ≤ N → g.holds b (putR s x i) = decide (i<N)) :
    Run b (scan x g) s (putR s x N) [] (N*2+1) := by
  have z := iterate (K:=1) (a:=.inc x) (putR s x) (fun _ => []) (fun _ => []) rfl
    (fun _ _ => rfl) test (by intro i _; simpa using (Run.inc (b:=b) (x:=x) (s:=putR s x i)))
  rwa [replace _ _ _ zero] at z
def dim (x : Nat) := scan x (.input x)
theorem dimOK {a : Table} (h : Prefix b a) (zero : s x = 0) :
    Run b (dim x) s (putR s x a.n) [] (a.n*2+1) :=
  scanOK zero (by intro i e; simp only [Test.holds,here]; exact h.test i e)

def counted (i y : Nat) (a : Op) := .loop (.less i y) (a ;;ₛ .inc i) ;;ₛ .clear i
theorem addTimes {d : Nat} (p : x ≠ i) (q : y ≠ i) (r : y ≠ x)
    (zero : s i = 0) (bound : s y = N)
    (body : ∀ t : Store, (∀ z, z ≠ i → z ≠ x → t z = s z) →
      Run b a t (putR t x (t x+d)) [] K) :
    Run b (counted i y a) s (putR s x (s x+N*d)) [] (N*(K+2)+2) := by
  let S := fun k => putR (putR s x (s x+k*d)) i k
  have h := iterate (b:=b) (K:=K+1) (a:=a ;;ₛ .inc i) (g:=.less i y) (N:=N) S
    (fun _ => []) (fun _ => []) rfl (fun _ _ => rfl)
    (by intro k _; simp [Test.holds,S,other _ i _ y q,other _ x _ y r,bound])
    (by
      intro k _
      have u := body (S k) (by intro z l m; simp [S,other _ i _ z l,other _ x _ z m])
      have v := Run.seq u (Run.inc (x:=i))
      simp only [S,other _ i _ x p,here,other _ x _ i (Ne.symm p),swap _ (Ne.symm p),overwrite,
        List.append_nil] at v
      simpa only [S,Nat.succ_mul,← Nat.add_assoc] using v)
  have start : S 0 = s := by simp [S,replace _ _ _ zero,replace s x (s x) rfl]
  rw [start] at h
  exact h.thenClear (by rw [other _ _ _ _ (Ne.symm p)]; exact zero)
end Steal.Single

import Lookup
namespace Steal.Single
open Code
variable {a : Table} {b : Base} {s t : Store} {k x y z i j p N U : Nat} {o : Op}

theorem Run.pop (h : Run b o s (putR (putR t x i) y j) [] U)
    (xy : x ≠ y) (e : t x = 0) :
    Run b (o ;;ₛ .clear x) s (putR t y j) [] (U+1) := by
  rw [swap _ xy] at h
  exact h.thenClear (by rwa [other _ _ _ _ xy])

def decode (k p : Nat) :=
  Op.cond (.input p) (.inc k)
    (.inc p ;;ₛ .cond (.input p) (twice k) (.clear k)) ;;ₛ .clear p

theorem decodeOK (u : k ≠ p) (zero : s k = 0) (clean : s p = 0)
    (small : x ≤ 2) (h : b.read i = some (x == 1)) (g : b.read (i+1) = some (x == 2)) :
    Run b (decode k p) (putR s p i) (putR s k x) [] 6 := by
  have hk (j) : putR s p j k = 0 := by rw [other _ _ _ _ u,zero]
  have next : Run b (.inc p) (putR s p i) (putR s p (i+1)) [] 1 := by
    simpa using (Run.inc (b:=b) (s:=putR s p i) (x:=p))
  unfold decode
  match x with
  | 0 =>
    apply Run.pop (i:=i+1) _ (Ne.symm u) clean
    apply Run.no (by simp [Test.holds,h])
    exact Run.seq next (Run.no (g:=.input p) (by simp [Test.holds,g]) (Run.clear.more (j:=2) (by decide)))
  | 1 =>
    apply Run.pop (i:=i) _ (Ne.symm u) clean
    apply Run.yes (by simp [Test.holds,h])
    have r := Run.inc (b:=b) (s:=putR s p i) (x:=k)
    rw [hk] at r; exact r.more (by decide)
  | 2 =>
    apply Run.pop (i:=i+1) _ (Ne.symm u) clean
    apply Run.no (by simp [Test.holds,h])
    have r := two b (putR s p (i+1)) k
    rw [hk] at r
    exact Run.seq next (Run.yes (g:=.input p) (by simp [Test.holds,g]) r)
  | _+3 => omega

def fetch (k : Nat) :=
  (dim (k+3) ;;ₛ .cond (.less (k+1) (k+3)) (.cond (.less (k+2) (k+3))
    (address k ;;ₛ decode k (k+4)) (.clear k)) (.clear k)) ;;ₛ .clear (k+3)
def fetchCost : Poly := .add (.add (.mul .var (.c 2)) (.c 1)) (.add addrCost (.c 9))
theorem fetchOK (h : Prefix b a) (zero : s k = 0) (cl : ∀ j, k+3 ≤ j → s j=0) :
    Run b (fetch k) s (putR s k (a.read (s (k+1)) (s (k+2)))) [] (fetchCost.atN a.n) := by
  let t := putR s (k+3) a.n
  have td : t (k+3) = a.n := here _ _ _
  have tx : t (k+1) = s (k+1) := by simp [t,putR]
  have ty : t (k+2) = s (k+2) := by simp [t,putR]
  have tk : t k = 0 := by simp [t,putR,zero]
  have rest (j) (e : k+4 ≤ j) : t j = 0 := by
    unfold t; rw [other _ _ _ _ (by omega),cl _ (by omega)]
  have start := dimOK h (cl (k+3) (by omega))
  unfold fetch
  simp only [fetchCost,Poly.atN,Nat.add_assoc]
  suffices Run b (.cond (.less (k+1) (k+3)) (.cond (.less (k+2) (k+3))
      (address k ;;ₛ decode k (k+4)) (.clear k)) (.clear k)) t
      (putR t k (a.read (s (k+1)) (s (k+2)))) [] (addrCost.atN a.n+8) from
    ((Run.seq start this).pop (by omega : k+3 ≠ k) (cl _ (by omega))).more (by omega)
  unfold Table.read
  split
  · rename_i hx
    apply Run.yes (by simp [Test.holds,tx,td,hx])
    split
    · rename_i hy
      apply Run.yes (by simp [Test.holds,ty,td,hy])
      have z := addressOK b td (tx.symm ▸ hx : t (k+1)<a.n) (ty.symm ▸ hy : t (k+2)<a.n)
        (rest _ (by omega)) (rest _ (by omega)) (rest _ (by omega))
      rw [tx,ty] at z
      obtain ⟨l,r⟩ := h.pair ⟨_,hx⟩ ⟨_,hy⟩
      exact Run.seq z (decodeOK (by omega) tk (rest _ (by omega)) (a.small _ _) l r)
    · rename_i hy
      exact Run.no (by simp [Test.holds,ty,td,hy]) (Run.clear.more (by omega))
  · rename_i hx
    exact Run.no (by simp [Test.holds,tx,td,hx]) (Run.clear.more (by omega))
end Steal.Single

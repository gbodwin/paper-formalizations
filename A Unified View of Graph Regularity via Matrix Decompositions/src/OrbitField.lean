import OrbitRead
namespace GraphRegularity.Gate.Orbit
open Machine Addr Cost
variable {n w j b : ℕ} {P : ℚ} {p : DistQ n} {e : Env} {r : Bank}
def fields (n j : ℕ) (P : ℚ) : List ℚ := [0,1,n,j,P]
def input (w j : ℕ) (P : ℚ) (p : DistQ n) := table w (fields n j P ++ Addr.row p)
def get (z : Reg) := (Launch.ptr 5 ⋉ .add z .ptr) ⋉ .load
def grab (n w : ℕ) := Launch.seek 5+addCost n+1+readTime w (5+n)+1
theorem getT {z : Reg} {i : Fin n} (h : Ready n r) (hm : e.mem = input w j P p)
    (hi : Ref r z i) : Builds r e w (get z) (grab n w) (.lit (p i)) := by
  have a := (Launch.ptrT h 5).seq (plus r z hi.ok)
  rw [hi.val] at a
  have t : At (fields n j P ++ Addr.row p) (5+i.val) (p i) := by
    simp [At,fields,Addr.row,show 5+i.val=i.val+5 by omega]
  obtain ⟨v,u⟩ := List.getElem?_eq_some_iff.mp t
  rw [← u]
  apply (literal h.hp (xs:=fields n j P ++ Addr.row p) hm a v).mono
  unfold grab addCost readTime readCost
  gcongr <;> omega

def mix := bin .plus (bin .mul (read 3) (get .i)) (bin .div (read 1) (read 2))
def mixTime (n w : ℕ) := binTime (binTime (cost w 3) (grab n w)) (binTime (cost w 1) (cost w 2))
def transform (scale : Bool) :=
  if scale then bin .mul (read 4) mix else bin .div mix (bin .plus (read 3) (read 1))
def work (n w : ℕ) (scale : Bool) :=
  if scale then binTime (cost w 4) (mixTime n w)
  else binTime (mixTime n w) (binTime (cost w 3) (cost w 1))
def formula (scale : Bool) (j : ℕ) (P : ℚ) (p : DistQ n) (i : Fin n) :=
  if scale then WL.scaledE P j p i else
    Expr.binary .div (WL.mixE j p i) (.binary .plus (.lit j) (.lit 1))
theorem transformT (h : Ready n r) (hm : e.mem = input w j P p)
    {i : Fin n} (hi : Ref r .i i) (s : Bool) :
    Builds r e w (transform s) (work n w s) (formula s j P p i) := by
  unfold input at hm
  have a := readT h hm (i:=1) (x:=1) rfl
  have u := readT h hm (i:=2) (x:=n) rfl
  have v := readT h hm (i:=3) (x:=j) rfl
  have c := readT h hm (i:=4) (x:=P) rfl
  have d := Builds.binT .plus (Builds.binT .mul v (getT (p:=p) (P:=P) (j:=j) h hm hi))
    (Builds.binT .div a u)
  cases s
  · exact Builds.binT .div d (Builds.binT .plus v a)
  · exact Builds.binT .mul c d
end GraphRegularity.Gate.Orbit

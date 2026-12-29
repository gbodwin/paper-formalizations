import OrbitAxis
namespace GraphRegularity.Gate.Orbit
open Machine Addr Cost
variable (z : Bool) (n i j : ℕ) (m : Store) (g : Grid) (l : Queue)
theorem flipT (x y : Store) :
    Within step (x.length+1) (.flip z n i j m g l x y)
      (.push z n i j m g l (x.reverse ++ y)) := by
  induction x generalizing y with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons rfl (ih _)
theorem pushT (x : Store) :
    Within step (x.length+1) (.push z n i j m g l x)
      (.next z n i j m g (x.reverse.map some ++ l)) := by
  induction x generalizing l with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.map_append,List.append_assoc]
    exact .cons rfl (ih _)
theorem prepend (x : Store) :
    Within step (x.length+1+(x.length+1)) (.flip z n i j m g (none::l) x [])
      (.next z n i j m g (Axis.Rows.encode x ++ l)) := by
  have a := flipT z n i j m g (none::l) x []
  have c := pushT z n i j m g (none::l) x.reverse
  rw [List.append_nil] at a
  rw [List.length_reverse,List.reverse_reverse] at c
  rw [Axis.Rows.encode,List.append_assoc,List.singleton_append]
  exact a.trans c
theorem splitT (k : ℕ) :
    Within step (k+1) (.split n (2*k) i j m g) (.next false n (i+k) (j+k) m g []) := by
  induction k generalizing i j with
  | zero => exact .one rfl
  | succ k ih =>
    rw [Nat.mul_succ,show i+(k+1)=i+1+k by omega,show j+(k+1)=j+1+k by omega]
    exact .cons rfl (ih _ _)
theorem wipeT : Within step (g.length+1) (.wipe n m g l) (.done n m l) := by
  induction g with
  | nil => exact .one rfl
  | cons _ _ ih => exact .cons rfl ih
def per (n w : ℕ) := lineCost n w + ((Axis.size n w+1+(Axis.size n w+1))+1)+1
theorem single {n : ℕ} (b : ℕ) (u : DistQ n) (a : Fin n) :
    let w := precision n b
    let p := head w u
    let f := Pack.grid n
    Within step (per n w) (.next z n (a.val+1) j p f l)
      (.next z n a.val j p f (Axis.Rows.encode (vector w (unitVec (z,a))) ++ l)) := by
  intro w p f
  have t := (lineT b a u z []).lift (g:=step) (.run z j l) (by intro x y h;simp only [step,h])
  have v := prepend z n a.val j p f l (vector w (unitVec (z,a)))
  rw [lengthV] at v
  refine .cons rfl (t.trans (.cons ?_ v))
  simp [step,Addr.step,store,setting,bank,put,fresh,p,f,w]
end GraphRegularity.Gate.Orbit

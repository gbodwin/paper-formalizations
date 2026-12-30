import Subdivision
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest
open Dye
variable {X Y P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h n p T w : Nat}

theorem totalMass {l : List X} {u : List Y} {f : X → Y} (nd : u.Nodup)
    (fit : ∀ i ∈ l, f i ∈ u) : total u (mass l f) = l.length := by
  have a := Trace.flatten l f u nd fit (fun _ => 1)
  simp only [Dye.const,Nat.mul_one] at a
  exact a.symm

theorem sumCol {f : X → Y} {l : List X} {u : List Y} (nd : l.Nodup)
    (nu : u.Nodup) (fit : ∀ i ∈ l, f i ∈ u) :
    l.length*l.length ≤ u.length*(l.length+(collisions l f).length) := by
  have cover : ∀ z ∈ collisions l f, z.1 ∈ l :=
    fun _ m => (inSquare.mp (sel.mp m).1).1
  have a := mon (s := l) (f := fun i => mass l f (f i))
    (g := fun i => mass (collisions l f) Prod.fst i + 1)
    (fun _ m => near l f _ m nd)
  rw [add,totalMass nd cover,Dye.const,Nat.mul_one,
    Trace.flatten l f u nu fit (mass l f),Nat.add_comm] at a
  have e := Trace.sqSum u (mass l f)
  rw [totalMass nu fit] at e
  exact Nat.le_trans e (Nat.mul_le_mul_left _ a)

theorem root {c z U : Nat} (e : U*U ≤ c*U + z*z) : U ≤ c+z := by
  apply Nat.le_of_not_gt; intro gt
  have low : z < U := by omega
  have a := Nat.mul_lt_mul_of_pos_right gt (by omega : 0 < U)
  rw [Nat.add_mul] at a
  have b := Nat.mul_le_mul_left z (Nat.le_of_lt low)
  omega

theorem simplify (cap : T*T ≤ n*(T+2*(T*h+p*p*(2*b))))
    (cover : n*(p*p)*b ≤ w*w) : T ≤ (2*h+1)*n + 2*w := by
  apply root
  apply Nat.le_trans cap
  calc
    _ = (2*h+1)*n*T + 4*(n*(p*p)*b) := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,show 4=2*2 by rfl]
      ac_rfl
    _ ≤ (2*h+1)*n*T + 4*(w*w) := Nat.add_le_add_left (Nat.mul_le_mul_left _ cover) _
    _ = _ := by rw [show 4=2*2 by rfl]; ac_rfl

theorem general (D : Data E s ps vs) (L : Law E A s k) (hk : 3 ≤ k)
    (F : Levels s E A b h) (cover : vs.length*(ps.length*ps.length)*b ≤ w*w) :
    s.length ≤ (2*h+1)*vs.length + 2*w := by
  apply simplify _ cover
  exact Nat.le_trans (sumCol D.nd D.vertices D.col)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (pairCharge F L D hk) _))

theorem upper (opt : Feasible true n p k T) (hk : 3 ≤ k) (ph : 0<h) (pb : 0<b)
    (space : n ≤ b^h) (cover : n*(p*p)*b ≤ w*w) :
    T ≤ (2*h+1)*n + 2*w := by
  obtain ⟨_,_,_,_,_,_,_,mode,D,f,rfl,rfl,rfl⟩ := opt
  obtain ⟨F⟩ := divide (A := _) D ph pb space
  exact general D (law D mode f (by omega)) hk F cover

end Bridge.Clean.Time.Nest

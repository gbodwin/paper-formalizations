import MLWAS.CubeFive
namespace MLWAS.Continuous.Pack
open Finset
noncomputable section
open scoped Classical
open Repair (bits hubBits)
variable {V : Type} {G : Continuous.Graph V} {H F K : Edges V} {x y z : V}
  {S : Finset V} {d t i j : ℝ} {a b k c N : ℕ} {D : Trip G}

def fee (H : Edges V) (e : Sym2 V) : ℕ := if e ∈ H then 0 else 1

inductive Count (G : Graph V) (H : Edges V) : V → V → ℝ → ℕ → Prop
  | nil (x : V) : Count G H x x 0 0
  | cons {u v y d r} : s(u,v) ∈ G.E → Count G H v y d r →
      Count G H u y (G.w s(u,v)+d) (fee H s(u,v)+r)

theorem Count.walk (p : Count G H x y d a) : Walk G G.E x y d := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

theorem Count.append (p : Count G H x y i a) (q : Count G H y z j b) :
    Count G H x z (i+j) (a+b) := by
  induction p with
  | nil => simpa using q
  | cons e _ ih => rw [add_assoc,Nat.add_assoc]; exact .cons e (ih q)

theorem Count.edge (e : s(x,y) ∈ G.E) : Count G H x y (G.w s(x,y)) (fee H s(x,y)) := by
  simpa using Count.cons e (Count.nil (G := G) (H := H) y)

theorem Count.rev (p : Count G H x y i a) : Count G H y x i a := by
  induction p with
  | nil => exact .nil _
  | @cons u v y d r e _ ih =>
    rw [add_comm,Nat.add_comm,Sym2.eq_swap (a:=u) (b:=v)]
    exact ih.append (.edge (by rwa [Sym2.eq_swap]))

theorem Count.minimal (p : Count G H x y d a) (le : d ≤ t) : need G H x y t ≤ a := by
  induction p generalizing t with
  | nil => simp [need_self]
  | @cons u v y d r e p ih =>
    have m : Within G G.E y v d := ⟨_,le_rfl,p.walk.rev⟩
    have b : Within G G.E y u t := ⟨_,le,(Count.cons e p).walk.rev⟩
    have f := step_need (H := H) m (show s(v,u) ∈ G.E by rwa [Sym2.eq_swap])
      (show d+G.w s(v,u) ≤ t by rw [Sym2.eq_swap,add_comm]; exact le)
    have symm {x y : V} {i : ℝ} (w : Within G G.E x y i) : need G H y x i ≤ need G H x y i := by
      obtain ⟨d,a,q⟩ := w
      have w : Within G G.E x y i := ⟨_,a,q⟩
      obtain ⟨_,l,h⟩ := (patch_best H w).2.1
      exact (patch_best H (show Within G G.E y x i from ⟨_,a,q.rev⟩)).2.2
        _ patch_sub ⟨_,l,h.rev⟩
    apply (symm b).trans
    have bound := (symm (show Within G G.E v y d from ⟨_,le_rfl,p.walk⟩)).trans (ih le_rfl)
    unfold fee
    split
    next h =>
      exact (f.2 (by rwa [Sym2.eq_swap])).trans (by simpa)
    next => exact f.1.trans (by omega)

theorem Count.free (p : Count G H x y d 0) : Walk G H x y d := by
  generalize eq : 0 = a at p
  induction p with
  | nil => exact .nil _
  | cons e p ih =>
    unfold fee at eq
    split at eq
    next h => exact .cons h (ih (by omega))
    next => omega

theorem counted {l : ℝ} (p : Paid G G.E (fun e => (fee H e:ℝ)) x y d l) :
    ∃ a : ℕ, l = a ∧ Count G H x y d a := by
  induction p with
  | zero => exact ⟨0,by simp,.nil _⟩
  | more e _ ih =>
    obtain ⟨a,rfl,c⟩ := ih
    exact ⟨_,by push_cast; rfl,.cons e c⟩

theorem counted_trip (D : Trip G) (H : Edges V) :
    ∃ r ≤ G.E.card, Count G H D.x D.y D.len r := by
  obtain ⟨d,l,p,b,w,h,_⟩ := pay_once (fun e => (fee H e:ℝ)) (fun _ => by positivity) Subset.rfl D.path
  obtain ⟨r,rfl,u⟩ := counted w
  have v := sum_le_card_nsmul G.E (fun e => (fee H e:ℝ)) 1
    (fun e _ => by unfold fee; split <;> simp)
  have t : (r:ℝ) ≤ G.E.card := b.trans (by simpa using v)
  rw [le_antisymm l (D.shortest _ h)] at u
  exact ⟨_,by exact_mod_cast t,u⟩

theorem split_first (p : Count G H x y d (a+1)) :
    ∃ u v i j, Count G H x u i 0 ∧ s(u,v) ∈ G.E ∧ s(u,v) ∉ H ∧
      Count G H v y j a ∧ i + G.w s(u,v) + j = d := by
  generalize eq : a+1 = b at p
  induction p with
  | nil => omega
  | @cons x z y d r e p ih =>
    by_cases h : s(x,z) ∈ H
    · simp [fee,h] at eq
      obtain ⟨u,v,i,j,f,m,n,s,t⟩ := ih eq
      have pre := Count.cons e f
      simp only [fee,h,ite_true,zero_add] at pre
      exact ⟨_,_,_,_,pre,m,n,s,by linarith⟩
    · simp [fee,h] at eq
      have er : a = r := by omega
      subst r
      exact ⟨_,_,_,_,.nil _,e,h,p,by ring⟩

end
end MLWAS.Continuous.Pack


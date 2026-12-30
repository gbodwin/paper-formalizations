import EndpointTransfer
set_option autoImplicit false
namespace Bridge.Clean.Sampling
open scoped Classical
open Dye Time.Nest
variable {P V : Type} {s : Rows P V} {ps : List P} {vs : List V} {E : Edge P V}
    {L d h K : Nat}

def touches (s : Rows P V) (t a : P) (x : V) :=
  inc s t x ∧ inc s a x ∧ ∀ u, inc s t u → inc s a u → u=x

noncomputable def originalR (s : Rows P V) (ps : List P) (vs : List V) :=
  select (table ps (fun _ => table ps (fun _ => table vs (fun _ => vs))))
    (fun z => ∃ t∈ps, touches s t z.1 z.2.2.1 ∧ touches s t z.2.1 z.2.2.2)

theorem upper23 (D : Data E s ps vs) (len : ∀ r∈ps, mass s Prod.fst r≤L)
    (deg : ∀ x∈vs, mass s Prod.snd x≤d) :
    (originalR s ps vs).length≤ps.length*(L*(L*(d*d))) := by
  let U := fun x => select ps (fun a => inc s a x)
  let Q := table ps (fun t => table (row s vs t) (fun x =>
    table (row s vs t) (fun y => table (U x) (fun _ => U y))))
  have bound : Q.length≤ps.length*(L*(L*(d*d))) := by
    apply tableMax
    intro t i
    have l := Nat.le_trans (Nat.le_of_eq (dim D t)) (len _ i)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ l)
    apply tableMax
    intro x j
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ l)
    apply tableMax
    intro y k
    rw [size,Dye.const]
    exact Nat.mul_le_mul (Nat.le_trans (Nat.le_of_eq (dimCol D x)) (deg _ (sel.mp j).1))
      (Nat.le_trans (Nat.le_of_eq (dimCol D y)) (deg _ (sel.mp k).1))
  apply Nat.le_trans _ bound
  apply Scale.Iter.byChoice (fun z q => z=(q.2.2.2.1,q.2.2.2.2,q.2.1,q.2.2.1))
    (sub.nodup (tableND D.labels (fun _ _ => tableND D.labels
      (fun _ _ => tableND D.vertices (fun _ _ => D.vertices)))))
  · rintro ⟨a,b,x,y⟩ m
    obtain ⟨_,t,i,k,l⟩ := sel.mp m
    exact ⟨(t,x,y,a,b),member.mpr ⟨i,member.mpr ⟨sel.mpr ⟨D.col _ k.1,k.1⟩,
      member.mpr ⟨sel.mpr ⟨D.col _ l.1,l.1⟩,member.mpr ⟨sel.mpr ⟨D.row _ k.2.1,k.2.1⟩,
      sel.mpr ⟨D.row _ l.2.1,l.2.1⟩⟩⟩⟩⟩,rfl⟩
  exact fun _ _ _ i j => i.trans j.symm

theorem compare23 (D : Data E s ps vs)
    (len : ∀ r∈ps, 2*L≤mass s Prod.fst r ∧ mass s Prod.fst r≤256*L)
    (deg : ∀ x∈vs, d+1≤mass s Prod.snd x ∧ mass s Prod.snd x≤256*d) :
    (originalR s ps vs).length≤256^4*(sheet s E ps vs).length := by
  apply Nat.le_trans (upper23 D (fun _ i => (len _ i).2) (fun _ i => (deg _ i).2))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (witnessMass D
    (fun _ i => (len _ i).1) (fun _ i => (deg _ i).1)))
  exact Nat.le_of_eq (by rw [show 256^4=256*256*256*256 by decide];ac_rfl)
end Bridge.Clean.Sampling

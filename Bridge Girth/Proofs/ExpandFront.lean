import Front
set_option autoImplicit false
namespace Bridge.Clean.Time.Nest.Scale.Iter
open Dye
variable {P V : Type} {s : Rows P V} {E : Edge P V} {A : P → P → Prop}
  {ps : List P} {vs : List V} {k b h : Nat} {q a t r c i j w : P}
  {x y z u v X Y : V} {F : Levels s E A b h}
variable {d : Nat}
variable {l : List P} {n m N B : Nat}

theorem manyChildren (L : Law E A s k) (D : Data E s ps vs) (hk : 4 ≤ k)
    (lim : 2*m+3 ≤ k) (f : front F ps vs B q a m (n+1) t) :
    B ≤ count ps (child F ps vs B q a m n t) := by
  let W := Deep F ps vs B q n
  let X := select vs (nextAt F ps q W t)
  have more : B < X.length := f.2
  have part' := part X (fresh F q a m t)
  have nd : X.Nodup := sub.nodup D.vertices
  have few : count X (fun x => ¬ fresh F q a m t x) ≤ 1 := by
    apply single (sub.nodup nd)
    intro x mx y my
    obtain ⟨u,g⟩ := sel.mp mx
    obtain ⟨v,h⟩ := sel.mp my
    obtain ⟨_,_,e,_⟩ := (sel.mp u).2
    obtain ⟨_,_,d,_⟩ := (sel.mp v).2
    exact staleOne L hk f.1 lim e.1.2.2.1 d.1.2.2.1 g h
  apply Nat.le_trans (show B ≤ count X (fresh F q a m t) by omega)
  apply byChoice (fun x r => exitAt F x q t r) (sub.nodup nd)
  · intro x mx
    obtain ⟨u,g⟩ := sel.mp mx
    obtain ⟨r,p,e,w⟩ := (sel.mp u).2
    exact ⟨r,sel.mpr ⟨p,w,x,g,e⟩,e⟩
  exact fun _ _ _ e d => uniqueStart L e.1 d.1

theorem expansion (L : Law E A s k) (D : Data E s ps vs) (hk : 4 ≤ k)
    (lim : 2*m+3 ≤ k) :
    count ps (front F ps vs B q a m (n+1))*B ≤
    count ps (front F ps vs B q a (m+1) n) := by
  let T := select ps (front F ps vs B q a m (n+1))
  let C := child F ps vs B q a m n
  let W := front F ps vs B q a (m+1) n
  change T.length*B ≤ count ps W
  rw [← Dye.const,← flags]
  have more : total T (fun _ => B) ≤ total T (fun t => total ps (fun r => flag (C t r))) := by
    apply mon; intro t mt
    rw [flags]; exact manyChildren L D hk lim (sel.mp mt).2
  apply Nat.le_trans more
  rw [swap]
  apply mon; intro r _
  rw [flags]
  let R := select T (fun t => C t r)
  have nd : R.Nodup := sub.nodup (sub.nodup D.labels)
  have ok : ∀ t ∈ R, Reach F q a m t ∧ C t r := by
    intro t mt
    obtain ⟨p,z⟩ := sel.mp mt
    exact ⟨(sel.mp p).2.1,z⟩
  by_cases w : W r
  · rw [show flag (W r)=1 by simp [flag,w]]
    apply single nd
    intro t mt i mi
    obtain ⟨p,_,x,f,g⟩ := ok _ mt
    obtain ⟨s,_,y,d,e⟩ := ok _ mi
    apply Classical.byContradiction; intro ne
    rcases L.ord.total _ _ ne with z|z
    · exact oneParent L hk lim p s g e z d
    exact oneParent L hk lim s p e g z f
  change R.length ≤ _
  by_cases pos : 0<R.length
  · obtain ⟨t,mt⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨p,v,_,_,e⟩ := ok _ mt
    exact False.elim (w ⟨.push p e,v⟩)
  omega

theorem wide (L : Law E A s k) (D : Data E s ps vs) (hk : 4 ≤ k)
    (lim : 2*m+3 ≤ k) (ma : a ∈ ps) (seed : Deep F ps vs B q (m+n) a) :
    B^m ≤ count ps (front F ps vs B q a m n) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.zero_add] at seed
    have z : a ∈ select ps (front F ps vs B q a 0 n) := sel.mpr ⟨ma,.zero,seed⟩
    exact List.length_pos_of_mem z
  | succ m ih =>
    rw [show m+1+n=m+(n+1) by omega] at seed
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right B (ih (by omega) seed)) (expansion L D hk (by omega))

theorem shallow (L : Law E A s k) (D : Data E s ps vs)
    (lim : 2*m+3 ≤ k) (pos : 0<m) (gap : h<B^m) (ma : a ∈ ps) (qa : A q a) :
    ¬Deep F ps vs B q m a := by
  intro seed
  have hk : 4 ≤ k := by omega
  have upper := width (F := F) L hk lim pos qa
    (show (select ps (front F ps vs B q a m 0)).Nodup from sub.nodup D.labels)
    (fun _ w => (sel.mp w).2.1)
  exact Nat.not_le_of_gt gap (Nat.le_trans (wide (n := 0) L D hk lim ma seed) upper)

end Bridge.Clean.Time.Nest.Scale.Iter

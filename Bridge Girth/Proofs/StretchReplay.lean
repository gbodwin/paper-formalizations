import StretchPrefix
set_option autoImplicit false
namespace Bridge.Clean.Stretch
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {n p a b j k m T K U B : Nat} {G H D l w : Arcs} {f g : Nat × Nat → Nat}
  {P : Type} {E : Edge P Nat} {A : P → P → Prop} {s : Rows P Nat} {ps rs : List P}
open Dye

theorem tidy (D : Arcs) : ∃ D' : Arcs, D'.Sublist D ∧ D⊆D' ∧ D'.Nodup := by
  induction D with
  | nil => exact ⟨[],List.Sublist.refl _,List.Subset.refl _,List.nodup_nil⟩
  | cons e D ih =>
    obtain ⟨L,t,h,d⟩ := ih
    by_cases i : e∈L
    · exact ⟨L,t.cons _,List.cons_subset.mpr ⟨i,h⟩,d⟩
    exact ⟨e::L,t.cons_cons _,List.cons_subset.mpr ⟨.head _,List.subset_cons_of_subset _ h⟩,
      List.nodup_cons.mpr ⟨i,d⟩⟩

theorem finish (cap : Cap n p a b m) (fit : p≤n*n)
    (u : Rigid G D f a b K) (pos : ∀ e∈G, 0<f e) (ng : G.Nodup)
    (v : Within G (List.range n)) (w : Within D (List.range n)) (le : D.length≤p) :
    G.length≤m := by
  obtain ⟨D',sub',includeD,nd⟩ := tidy D
  obtain ⟨F,t,h,y,z⟩ := Distance.pad nd (fun _ i => w _ (sub'.subset i))
    (Nat.le_trans sub'.length_le le) fit
  obtain ⟨H,subH,size,serve⟩ := cap G F f ng h v y z pos
  apply Nat.le_trans _ size
  apply ng.length_le_of_subset
  apply u
  intro d i l path small
  obtain ⟨u',walk,cost⟩ := serve K d (t (includeD i)) l path small
  exact ⟨u',walk,List.Subset.trans walk.subset subH.subset,cost⟩

theorem charge (cap : Cap n p a b m) (fit : p≤n*n) (hb : 0<b)
    (d : Data E s ps (List.range n)) (sep : Separated E A) (hn : 0<n)
    (sorted : rs.Pairwise A) (seen : ∀ r∈rs, SeenBy G E A r)
    (u : Rigid G D f a b K) (pos : ∀ e∈G, 0<f e) (ng : G.Nodup)
    (v : Within G (List.range n)) (w : Within D (List.range n))
    (le : D.length+rs.length≤p) :
    G.length + total rs (fun r => mass s Prod.fst r - 1) ≤ m := by
  induction rs generalizing G D f K with
  | nil =>
    rw [empty,Nat.add_zero]
    exact finish cap fit u pos ng v w (by simpa using le)
  | cons r rs ih =>
    obtain ⟨x,l,h,len,step⟩ := sortedRow d (rangeLive hn) r
    have cl : Clear G (x::l) := fun _ _ j c => sep (step j) (bypass (seen r (.head _)) c)
    obtain ⟨J,rigid⟩ := insertRow hb u cl
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have later : ∀ q∈rs, SeenBy (chain x l ++ G) E A q := by
      intro q i e z
      rcases List.mem_append.mp z with j|j
      · exact ⟨r,first q i,step (points j)⟩
      exact seen q (.tail _ i) e j
    have positive : ∀ e∈chain x l ++ G, 0<extendPrice G f a K e := by
      intro e _
      unfold extendPrice
      split
      · exact pos _ (by assumption)
      omega
    have loc : Within (chain x l ++ G) (List.range n) :=
      fun e z => (List.mem_append.mp z).elim (inside h e) (v e)
    have demands : Within ((x,last x l)::D) (List.range n) := by
      intro e i
      rcases List.mem_cons.mp i with rfl|j
      · exact ⟨h (.head _),h (arrives x l)⟩
      exact w _ j
    have t := ih rest later rigid positive ((clean cl).mpr ng) loc demands
      (by simp only [List.length_cons] at le ⊢;omega)
    rw [List.length_append,chainLen] at t
    rw [plus]
    omega

theorem priceBound (cap : Cap n p a b m) (fit : p≤n*n) (hb : 0<b)
    (hn : 0<n) : Bound (List.range n) p m := by
  intro P E A s ps d o sep eq
  obtain ⟨l,h,z⟩ := arrange o ps d.labels
  have j := Time.Trace.flatten s Prod.fst l (h.nodup_iff.mpr d.labels)
    (fun e i => h.mem_iff.mpr (d.row e i)) (fun _ => 1)
  simp only [const,Nat.mul_one] at j
  have bound := mon (s:=l) (f:=mass s Prod.fst) (g:=fun r => mass s Prod.fst r - 1 + 1)
    (fun _ _ => by omega)
  rw [add,const,Nat.mul_one,←j] at bound
  have t := charge (G:=[]) (D:=[]) (f:=fun _ => 1) (K:=0)
    cap fit hb d sep hn z (by simp [SeenBy]) (by simp [Rigid])
    (by simp) List.nodup_nil (by simp [Within]) (by simp [Within]) (by simp [h.length_eq,eq])
  rw [List.length_nil,Nat.zero_add] at t
  rw [h.length_eq,eq] at bound
  omega

theorem online (cap : Cap n p a b m) (fit : p≤n*n) (hb : 0<b)
    (hn : 0<n) (rp : GameValue n p k) : k≤m :=
  rp.2 _ (sufficesBound List.nodup_range (priceBound cap fit hb hn))

end Bridge.Clean.Stretch

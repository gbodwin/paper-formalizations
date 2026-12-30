import OffBase
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}

open Dye
def Pres (G H D : List (V × V)) :=
  ∀ d∈D, Connect G d.1 d.2 → Connect H d.1 d.2

def Uniform (n p k : Nat) :=
  ∀ G D : Arcs, G.Nodup → D.Nodup → Within G (List.range n) → Within D (List.range n) →
    D.length=p → ∃ H, H.Sublist G ∧ Pres G H D ∧ H.length≤k

def Value (n p k : Nat) := Uniform n p k ∧ ∀ j, Uniform n p j → k≤j

theorem existsValue (n p : Nat) : ∃ k, Value n p k := by
  apply leastSize (Uniform n p) (n*n)
  intro G D nd _ w _ _
  refine ⟨G,List.Sublist.refl _,fun _ _ a => a,?_⟩
  have h := nd.length_le_of_subset (l₂:=Distance.square (List.range n))
    (fun {e} m => squareMem.mpr (w e m))
  simpa [squareSize] using h

/-- The external graph X can contain all later rows. -/
theorem assembly (d : Data E s ps vs) (abs : Absolute E) (live : vs≠[]) (rs : List P)
    (nd : rs.Nodup) :
    ∃ G D : List (V × V), G.Nodup ∧ Within G vs ∧ Within D vs ∧ D.length=rs.length ∧
      total rs (fun r => mass s Prod.fst r) ≤ G.length+rs.length ∧
      (∀ e∈G, ∃ r∈rs, E r e.1 e.2) ∧
      ∀ X H, (∀ e∈X, ∃ r, r∉rs ∧ E r e.1 e.2) → H⊆G++X → Pres G H D → G⊆H := by
  induction rs with
  | nil =>
    exact ⟨[],[],List.nodup_nil,by simp [Within],by simp [Within],rfl,
      Nat.le_refl _,by simp,by simp⟩
  | cons r rs ih =>
    obtain ⟨ne,dd⟩ := List.nodup_cons.mp nd
    obtain ⟨G,D,j,v,w,z,t,g,b⟩ := ih dd
    obtain ⟨x,l,i,len,f⟩ := sortedRow d live r
    have old : SeenBy G E (· ≠ ·) r := by
      intro e m
      obtain ⟨q,a,u⟩ := g e m
      exact ⟨q,fun eq => ne (eq ▸ a),u⟩
    have clearG : Clear G (x::l) := fun _ _ m c => abs (f m) (Online.bypass old c)
    refine ⟨chain x l ++ G,(x,last x l)::D,(Online.clean clearG).mpr j,
      fun e h => (List.mem_append.mp h).elim (inside i e) (v e),?_,by simp [z],
      by rw [plus,List.length_append,chainLen,List.length_cons];omega,?_,?_⟩
    · intro e h
      rcases List.mem_cons.mp h with rfl|a
      · exact ⟨i List.mem_cons_self,i (arrives _ _)⟩
      exact w e a
    · intro e h
      rcases List.mem_append.mp h with a|a
      · exact ⟨r,List.mem_cons_self,f (points a)⟩
      obtain ⟨q,u,c⟩ := g e a
      exact ⟨q,.tail _ u,c⟩
    intro X H out subH keep
    have ext : SeenBy (G++X) E (· ≠ ·) r := by
      intro e h
      rcases List.mem_append.mp h with a|a
      · exact old e a
      obtain ⟨q,u,c⟩ := out e a
      exact ⟨q,fun eq => u (List.mem_cons.mpr (.inl eq)),c⟩
    have clearAll : Clear (G++X) (x::l) := fun _ _ m c => abs (f m) (Online.bypass ext c)
    obtain ⟨_,walk⟩ := keep _ List.mem_cons_self ((rowPath x l).grow (List.subset_append_left _ _))
    have first := compel clearAll walk (List.Subset.trans walk.subset (by
      rw [← List.append_assoc];exact subH))
    have rest : G⊆H := by
      apply b (chain x l ++ X)
      · intro e h
        rcases List.mem_append.mp h with a|a
        · exact ⟨r,ne,f (points a)⟩
        obtain ⟨q,u,c⟩ := out e a
        exact ⟨q,fun m => u (.tail _ m),c⟩
      · intro e m
        have k := subH m
        simp only [List.mem_append] at k ⊢
        exact k.elim (fun a => a.elim (fun u => .inr (.inl u)) Or.inl) (fun u => .inr (.inr u))
      exact fun e h c => keep e (.tail _ h) (c.grow (List.subset_append_right _ _))
    exact fun {_} h => (List.mem_append.mp h).elim (fun a => first a) (fun a => rest a)

theorem applyUniform {G D : Arcs} (v : Uniform n p k) (fit : p≤n*n)
    (j : G.Nodup) (a : Within G (List.range n)) (b : Within D (List.range n)) (len : D.length≤p) :
    ∃ H, H.Sublist G ∧ Pres G H D ∧ H.length≤k := by
  obtain ⟨U,nd,le,subD⟩ := distinctCover D
  let L := select U (fun e => e∈D)
  obtain ⟨Y,t,g,i,eq⟩ := Distance.pad (show L.Nodup from sub.nodup nd)
    (fun e m => b _ (sel.mp m).2) (Nat.le_trans sub.length_le (Nat.le_trans le len)) fit
  obtain ⟨H,s',u,h⟩ := v G Y j g a i eq
  exact ⟨H,s',fun e m => u e (t (sel.mpr ⟨subD m,m⟩)),h⟩

theorem lower (hn : 0<n) (fit : p≤n*n) (v : Uniform n p k) (z : Admits n p T) :
    T≤k+p := by
  obtain ⟨P,V,E,A,s,ps,vs,d,_,_,u,rfl,rfl,rfl⟩ := z
  obtain ⟨N⟩ := Link.naming hn
  have m := image d N
  obtain ⟨G,D,j,a,b,len,total',_,g⟩ := assembly m (transport d N u) (rangeLive hn) ps d.labels
  obtain ⟨H,s',h,l⟩ := applyUniform v fit j a b (Nat.le_of_eq len)
  have r := j.length_le_of_subset (g [] H (by simp) (by simpa using s'.subset) h)
  have f := Time.Trace.flatten _ _ _ m.labels m.row (fun _ => 1)
  simp only [Dye.const,Nat.mul_one,List.length_map] at f
  omega


theorem pairs (hn : 2≤n) (fit : p≤n*n) (v : Uniform n p k) : p≤9*k := by
  let m := n/2
  obtain ⟨g,f,l⟩ := Strong.H30.many m
  let G := (Strong.H30.bipartite m).take p
  have subG : G.Sublist (Strong.H30.bipartite m) := List.take_sublist _ _
  have j := subG.nodup g.1
  have a : Within G (List.range n) := by
    intro e h
    obtain ⟨i,b⟩ := g.2 e (subG.subset h)
    simp only [List.mem_range]
    unfold m at b
    omega
  have r : G.length=min p (m*m) := by simp [G,l]
  obtain ⟨H,s',keep,z⟩ := applyUniform v fit j a a (by omega)
  have each : G⊆H := by
    rintro ⟨x,y⟩ i
    have lt : x<y := (g.2 _ (subG.subset i)).1
    obtain ⟨w,h⟩ := keep _ i (direct i)
    change Path H x y w at h
    cases h with
    | nil => omega
    | step e rest =>
      cases rest with
      | nil => exact e
      | step u _ =>
        have b := subG.subset (s'.subset e)
        have c := subG.subset (s'.subset u)
        exact False.elim (f _ _ _ (g.2 _ b).1 (g.2 _ c).1 b c)
  have le := j.length_le_of_subset each
  have m3 : n ≤ 3*m := by unfold m;omega
  have sq := Nat.mul_le_mul m3 m3
  rw [Nat.mul_mul_mul_comm] at sq
  omega
end Bridge.Clean.Offline

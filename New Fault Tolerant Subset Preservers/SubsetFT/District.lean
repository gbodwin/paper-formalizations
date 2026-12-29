import SubsetFT.Escape
namespace SubsetFT.Multi
open Rect Directed Sharp
variable {n L : Nat} {G : Rel n} {s x y z v : Fin n} {p : Fin n → Fin n}

/-- All data here refer to one original shortest tree. -/
structure Frame (n : Nat) where
  G : Rel n
  s : Fin n
  p : Fin n → Fin n

namespace Frame
variable {F : Frame n}
abbrev anc (F : Frame n) := Below F.G (unit n) F.s F.p
noncomputable abbrev lev (F : Frame n) := level F.G F.s
noncomputable abbrev row (F : Frame n) := tier F.G (unit n) F.s F.p

open Classical in
noncomputable def patch (F : Frame n) (L : Nat) (x : Fin n) :=
  (List.finRange n).filter fun v => decide (F.anc x v ∧ near L (F.lev v) (F.lev x))

/- A hub at z must serve all small regions of its class that contain z. -/
open Classical in
noncomputable def pool (F : Frame n) (L r : Nat) (z : Fin n) :=
  (List.finRange n).filter fun v => decide
    (∃ y, F.row y = r ∧ z ∈ F.patch L y ∧ v ∈ F.patch L y)

open Classical in
noncomputable def bill (F : Frame n) (L : Nat) (x : Fin n) :=
  (List.finRange n).filter fun v => decide (near (3*L) (F.lev v) (F.lev x) ∧
    ∃ q, F.anc q x ∧ F.anc q v ∧ F.row q = F.row x)

theorem patch_mem : v ∈ F.patch L x ↔ F.anc x v ∧ near L (F.lev v) (F.lev x) := by
  simp [patch]

theorem pool_mem {r : Nat} : v ∈ F.pool L r z ↔
    ∃ y, F.row y = r ∧ z ∈ F.patch L y ∧ v ∈ F.patch L y := by simp [pool]

theorem bill_mem : v ∈ F.bill L x ↔ near (3*L) (F.lev v) (F.lev x) ∧
    ∃ q, F.anc q x ∧ F.anc q v ∧ F.row q = F.row x := by simp [bill]

theorem sandwich (h : z ∈ F.patch L x) :
    F.patch L x ⊆ F.pool L (F.row x) z ∧
    (F.pool L (F.row x) z).length ≤ (F.bill L x).length := by
  refine ⟨fun _ k => pool_mem.mpr ⟨x,rfl,h,k⟩,?_⟩
  have nd : (F.pool L (F.row x) z).Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  apply nd.length_le_of_subset
  intro v hv
  obtain ⟨y,eq,hz,hv⟩ := pool_mem.mp hv
  obtain ⟨xz,a⟩ := patch_mem.mp h
  obtain ⟨yz,b⟩ := patch_mem.mp hz
  obtain ⟨yv,c⟩ := patch_mem.mp hv
  apply bill_mem.mpr
  constructor
  · unfold near at *
    omega
  rcases xz.compare yz with xy|yx
  · exact ⟨x,xz.self,xy.trans yv,rfl⟩
  · exact ⟨y,yx,yv,eq⟩

theorem unique (a : v ∈ F.bill L x) (b : v ∈ F.bill L y)
    (eq : F.row x = F.row y) (d : F.lev x = F.lev y) : x = y := by
  obtain ⟨_,i,ix,iv,ri⟩ := bill_mem.mp a
  obtain ⟨_,j,jy,jv,rj⟩ := bill_mem.mp b
  have xx : F.anc x x := by
    obtain ⟨_,_,_,_,k⟩ := ix
    exact ⟨_,0,k,.nil,k⟩
  have yy : F.anc y y := by
    obtain ⟨_,_,_,_,k⟩ := jy
    exact ⟨_,0,k,.nil,k⟩
  have cmp : F.anc x y ∨ F.anc y x := by
    rcases iv.compare jv with ij|ji
    · exact branches_meet ix (ij.trans jy) ri.symm (eq.symm.trans ri.symm) xx yy
    · exact branches_meet (ji.trans ix) jy (eq.trans rj.symm) rj.symm xx yy
  exact cmp.elim (fun h => level_eq h d) (fun h => (level_eq h d.symm).symm)

theorem load (F : Frame n) (L : Nat) (v : Fin n) :
    loads (List.finRange n) (F.bill L) v ≤ height n * (2*(3*L)+1) := by
  classical
  let X := (List.finRange n).filter fun i => decide (v ∈ F.bill L i)
  let f := fun i => (F.row i,F.lev i)
  have nd : X.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have mem : ∀ i, i ∈ X → v ∈ F.bill L i :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have mapped : (X.map f).Nodup := by
    suffices ∀ A : Hit.V n, A.Nodup → A ⊆ X → (A.map f).Nodup from this _ nd (fun _ h => h)
    intro A
    induction A with
    | nil => simp
    | cons i A ih =>
      intro na sub
      obtain ⟨no,k⟩ := List.nodup_cons.mp na
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_,ih k (fun _ h => sub (List.mem_cons_of_mem _ h))⟩
      intro hi
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp hi
      have e := unique (mem j (sub (List.mem_cons_of_mem _ hj))) (mem i (sub List.mem_cons_self))
        (congrArg Prod.fst eq) (congrArg Prod.snd eq)
      exact no (e ▸ hj)
  have len := mapped.length_le_of_subset (l₂ := cross (List.range (height n))
      (List.range' (F.lev v-3*L) (2*(3*L)+1))) (by
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    obtain ⟨k,q,qi,_,_⟩ := bill_mem.mp (mem i hi)
    have ii : F.anc i i := by
      obtain ⟨_,_,_,_,h⟩ := qi
      exact ⟨_,0,h,.nil,h⟩
    unfold near at k
    exact cross_mem.mpr ⟨List.mem_range.mpr (tier_bound ii),
      List.mem_range'.mpr ⟨F.lev i-(F.lev v-3*L),by omega,by rw [Nat.one_mul];omega⟩⟩)
  rw [List.length_map,cross_len,List.length_range,List.length_range'] at len
  exact len

theorem budget (F : Frame n) (L : Nat) :
    ((List.finRange n).map fun x => (F.bill L x).length).sum ≤ n*(height n*(2*(3*L)+1)) := by
  have b := traffic (List.finRange n) (F.bill L) (List.finRange n)
    (fun _ _ => ⟨(List.nodup_finRange _).sublist List.filter_sublist,fun _ _ => List.mem_finRange _⟩)
  have m := sumBound (List.finRange n) (loads (List.finRange n) (F.bill L))
    (height n*(2*(3*L)+1)) (fun i _ => load F L i)
  rw [List.length_finRange] at m
  exact Nat.le_trans b m
end Frame
end SubsetFT.Multi

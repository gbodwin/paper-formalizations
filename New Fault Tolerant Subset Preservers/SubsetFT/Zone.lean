import SubsetFT.Middle
namespace SubsetFT.Sharp
open Directed Rect
variable {n L a b : Nat} {G : Rel n} {s t u v x z : Fin n} {d : Fin n → Nat}

theorem chain {i j k r : Nat} (h : near L i j) (e : near r j k) : near (L+r) i k := by
  unfold near at *
  omega

theorem across {i j : Nat} (h : near L i j) : near L j i := ⟨h.2,h.1⟩

instance (i j k : Nat) : Decidable (near i j k) := by unfold near; infer_instance

def zone (d : Fin n → Nat) (L : Nat) (x : Fin n) :=
  (List.finRange n).filter fun y => decide (near L (d y) (d x))

theorem zone_mem : v ∈ zone d L x ↔ near L (d v) (d x) := by simp [zone]
theorem zone_nd : (zone d L x).Nodup :=
  (List.nodup_finRange _).sublist List.filter_sublist

def inside (G : Rel n) (W : Hit.V n) : Rel n := fun i j => G i j ∧ i ∈ W ∧ j ∈ W

theorem restrictRoute (q : Walk G (unit n) u v a) (W : Hit.V n)
    (visits : ∀ y, Through G (unit n) u v a y → y ∈ W) :
    Walk (inside G W) (unit n) u v a := by
  induction q with
  | nil => exact .nil
  | @step i j c q e ih =>
    have p := ih (fun y h => by
      obtain ⟨a,b,l,r,eq⟩ := h
      exact visits y ⟨_,_,l,.step r e,by simp [eq,Nat.add_assoc]⟩)
    exact .step p ⟨e,visits i ⟨_,_,q,.step .nil e,by simp⟩,
      visits j ⟨_,0,.step q e,.nil,rfl⟩⟩

theorem localTrees (G : Rel n) (z : Fin n) (W : Hit.V n) :
    ∃ B : Edges n, B.length ≤ 2*W.length ∧ Base (inside G W) (unit n) z B := by
  obtain ⟨p,out⟩ := makeTree (positive (inside G W)) z
  obtain ⟨q,back⟩ := makeReverse (positive (inside G W)) z
  refine ⟨W.map (fun v => (p v,v)) ++ W.map (fun u => (u,q u)),
    by simp;omega,⟨_,out,?_⟩,_,back,?_⟩
  · rintro i j ⟨e,rfl⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j,e.2.2,rfl⟩)
  · rintro i j ⟨e,rfl⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i,e.2.1,rfl⟩)

theorem viaZone {B : Edges n} {W : Hit.V n}
    (base : Base (inside G W) (unit n) z B)
    (opt : Best G (unit n) u v a)
    (visits : ∀ y, Through G (unit n) u v a y → y ∈ W)
    (hit : Through G (unit n) u v a z) :
    Walk (keep G B) (unit n) u v a := by
  obtain ⟨b,c,l,r,rfl⟩ := hit
  have left := restrictRoute l W (fun y h => by
    obtain ⟨i,j,p,q,eq⟩ := h
    exact visits y ⟨_,_,p,q.append r,by omega⟩)
  have right := restrictRoute r W (fun y h => by
    obtain ⟨i,j,p,q,eq⟩ := h
    exact visits y ⟨_,_,l.append p,q,by omega⟩)
  have ok : Best (inside G W) (unit n) u v (b+c) :=
    ⟨left.append right,fun _ p => opt.2 (p.mono (fun _ _ e => e.1))⟩
  exact (hubWalk base ok ⟨_,_,left,right,rfl⟩).mono (fun _ _ e => ⟨e.1.1,e.2⟩)

theorem capacity {X : Hit.V n} (nd : X.Nodup)
    (inj : ∀ i, i ∈ X → ∀ j, j ∈ X → d i = d j → i = j)
    (z : Fin n) : loads X (zone d L) z ≤ 2*L+1 := by
  let E := X.filter fun x => decide (z ∈ zone d L x)
  have small : ∀ y, y ∈ E → y ∈ X := fun _ h => (List.mem_filter.mp h).1
  have nd' : (E.map d).Nodup := by
    have h : E.Nodup := nd.sublist List.filter_sublist
    suffices ∀ W : Hit.V n, W.Nodup → W ⊆ X → (W.map d).Nodup from this E h (fun _ a => small _ a)
    intro W
    induction W with
    | nil => simp
    | cons i W ih =>
      intro n' sub
      obtain ⟨notin,m⟩ := List.nodup_cons.mp n'
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_,ih m (fun _ h => sub (List.mem_cons_of_mem _ h))⟩
      intro hi
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp hi
      exact notin (inj j (sub (List.mem_cons_of_mem _ hj)) i (sub List.mem_cons_self) eq ▸ hj)
  have h := nd'.length_le_of_subset (l₂ := List.range' (d z-L) (2*L+1)) (by
    intro k hk
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp hk
    have b := zone_mem.mp (of_decide_eq_true (List.mem_filter.mp m).2)
    unfold near at b
    exact List.mem_range'.mpr ⟨d y-(d z-L),by omega,by rw [Nat.one_mul];omega⟩)
  rw [List.length_map,List.length_range'] at h
  exact h

theorem charge {X : Hit.V n} (nd : X.Nodup) (L : Nat)
    (inj : ∀ i, i ∈ X → ∀ j, j ∈ X → d i = d j → i = j) :
    (X.map fun i => (zone d L i).length).sum ≤ n*(2*L+1) := by
  have h := traffic X (zone d L) (List.finRange n)
    (fun _ _ => ⟨zone_nd,fun _ _ => List.mem_finRange _⟩)
  have m := sumBound (List.finRange n) (loads X (zone d L)) (2*L+1)
    (fun i _ => capacity nd inj i)
  rw [List.length_finRange] at m
  exact Nat.le_trans h m
end SubsetFT.Sharp

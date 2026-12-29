import Obstacle.Decode
namespace Obstacle
open AdditiveLB AdditiveLB.Base AdditiveLB.Exact SimpleGraph
variable {U Q : Type} {k : ℕ} (B : Base U Q k) (hk : 0 < k)
variable (A : Table (Arc U Q k)) (R : Table (Q × Q)) (cut : Q × Q → Bool)
variable (r : Q × Q)

def Request.expand (q : Request U Q k) : List (Node U Q k) :=
  q.path ×ˢ List.finRange (radius k+1)

theorem expanded :
    (request B hk cut r).expand.Nodup ∧ (request B hk cut r).expand.length = cost k + 1 := by
  refine ⟨(route_spec B r).2.product (List.nodup_finRange _),?_⟩
  have h := Nat.mul_pos (show 0 < 2*k by omega) (Nat.succ_pos (radius k))
  simp only [Request.expand,request,List.length_product,(route_spec B r).1,
    List.length_finRange,cost]
  exact (Nat.sub_add_cancel h).symm

private theorem block {α β : Type} (l : List α) (s : List β) (i j t : ℕ)
    (hi : i < l.length) (hj : j < s.length) (ht : t < (l ×ˢ s).length)
    (e : t = i*s.length + j) : (l ×ˢ s)[t] = (l[i],s[j]) := by
  induction l generalizing i t with
  | nil => simp at hi
  | cons a l ih =>
    simp only [List.product_cons] at ht ⊢
    cases i with
    | zero =>
      simp only [Nat.zero_mul,zero_add] at e
      subst t
      rw [List.getElem_append_left (by simpa using hj),List.getElem_map]
      rfl
    | succ i =>
      rw [Nat.succ_mul] at e
      rw [List.getElem_append_right (by simp; omega),List.getElem_cons_succ]
      exact ih i _ (by simpa using hi) _ (by simp; omega)

theorem at_block (i : Fin (2*k)) (j : Fin (radius k+1)) (t : ℕ)
    (ht : t < (request B hk cut r).expand.length) (e : t = i.val*(radius k+1)+j.val) :
    (request B hk cut r).expand[t] = (chain B r i,j) := by
  unfold Request.expand at ht ⊢
  simp only [request,route] at ht ⊢
  rw [block _ _ i.val j.val _ (by simp) (by rw [List.length_finRange]; exact j.isLt)
    ht (by simpa using e),List.getElem_ofFn,List.getElem_finRange]
  rfl

theorem boundaries :
    let q := request B hk cut r
    q.expand[0]'(by rw [(expanded B hk cut r).2]; omega) = q.ends.1 ∧
    q.expand[cost k]'(by rw [(expanded B hk cut r).2]; omega) = q.ends.2 := by
  constructor
  · exact at_block B hk cut r ⟨0,by omega⟩ ⟨0,by omega⟩ _ _ (by simp)
  · refine at_block B hk cut r ⟨2*k-1,by omega⟩ ⟨radius k,by omega⟩ _ _ ?_
    have e := Nat.succ_mul (2*k-1) (radius k+1)
    rw [show (2*k-1).succ = 2*k by omega] at e
    simp only [cost]
    omega

def Output.units (g : Output U Q k) :=
  g.rows.length + (g.queries.map (fun q ↦ 3 + q.path.length + q.turns.length)).sum

theorem size (d k m : ℕ) (h : 0 < k) (mask : Labels d k m → Bool) :
    let g := generate d k m h mask
    g.rows.length = aCount d k m ∧ g.queries.length = pCount d k m ^ 2 ∧
    g.units = aCount d k m + pCount d k m ^ 2 * (3+2*k+(2*k-1)) := by
  obtain ⟨_,_,q,a,_⟩ := counts d k m
  simp only [generate,emit,Output.units,List.length_map,a,q,List.map_map,
    Function.comp_def,request,route,changes,List.length_ofFn,List.map_const',
    List.sum_replicate,smul_eq_mul, and_self]

theorem labels :
    (emit B hk A R cut).queries.map Request.label = R.rows := by
  simp [emit,Function.comp_def,request]

variable [DecidableEq U] [DecidableEq Q]

def Output.decoded (g : Output U Q k) : SimpleGraph (Node U Q k) where
  Adj x y := x ≠ y ∧ (g.adj x y = true ∨ g.adj y x = true)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem decoded_eq : (emit B hk A R cut).decoded = paper B (maskSet cut) := by
  ext x y
  simp only [Output.decoded,adj_iff]
  exact ⟨fun h ↦ h.2.elim id Adj.symm,fun h ↦ ⟨h.ne,.inl h⟩⟩

theorem distances (q : Request U Q k) (hq : q ∈ (emit B hk A R cut).queries) :
    let D := (emit B hk A R cut).decoded.edist q.ends.1 q.ends.2
    (q.disabled = false → D = ↑(cost k)) ∧ (q.disabled = true → ↑(cost k + (2*k-1)) ≤ D) := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
  simp only [request,ends,decoded_eq]
  exact ⟨fun e ↦ claim_six B p _ hk (by simp [maskSet,e]),fun e ↦ claim_seven B p _ hk e⟩


theorem consecutive (on : cut r = false) (t : ℕ)
    (ht : t+1 < (request B hk cut r).expand.length) :
    (emit B hk A R cut).adj (request B hk cut r).expand[t]
      (request B hk cut r).expand[t+1] = true := by
  apply (adj_iff ..).mpr
  apply sandwich
  let n := radius k+1
  have hn : 0 < n := Nat.succ_pos _
  have ht' : t+1 < 2*k*n := by
    rw [(expanded B hk cut r).2] at ht
    unfold cost at ht
    exact lt_of_lt_of_eq ht (Nat.sub_add_cancel (Nat.mul_pos (by omega) hn))
  let i : Fin (2*k) := ⟨t/n,(Nat.div_lt_iff_lt_mul hn).mpr (by omega)⟩
  let j : Fin n := ⟨t%n,Nat.mod_lt _ hn⟩
  have eq : t = i.val*n+j.val := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod t n).symm
  rw [at_block B hk cut r i j t _ eq]
  by_cases h : j.val+1 < n
  · rw [at_block B hk cut r i ⟨j.val+1,h⟩ (t+1) _ (by rw [eq]; exact Nat.add_assoc ..)]
    refine ⟨?_,.inl (.step _ _ rfl rfl)⟩
    intro he
    have e : j.val = j.val+1 := congrArg (fun z : Node U Q k ↦ z.2.val) he
    omega
  · have last : j.val = radius k := by have := j.isLt; unfold n at *; omega
    have e : t+1 = (i.val+1)*n := by rw [Nat.add_mul,one_mul,eq,Nat.add_assoc,last]
    have hi : i.val+1 < 2*k :=
      Nat.lt_of_mul_lt_mul_right (e ▸ ht' : (i.val+1)*n < 2*k*n)
    let u : Fin (2*k) := ⟨i.val+1,hi⟩
    rw [at_block B hk cut r u ⟨0,hn⟩ (t+1) _ (by exact e)]
    have hj : j = ⟨radius k,Nat.lt_succ_self _⟩ := Fin.ext last
    rw [hj]
    refine ⟨apart _ _,.inl (.turn _ _ ?_ ?_)⟩
    · exact (chain_spec B r i).2.2.trans (chain_spec B r u).2.1.symm
    · rw [tag_of_turn B r _ _ (turn_sound B r ⟨i.val,by omega⟩)]
      simp [maskSet,on]

end Obstacle

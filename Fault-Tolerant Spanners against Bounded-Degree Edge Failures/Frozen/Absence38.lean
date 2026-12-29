prelude
import Sparse38
namespace Isolate38
open LocalGraph JointCover Fabric Sample Coins
variable {n b : Nat} {x y : V n}

def Absent (l : List (E n)) (f : State n) := ∀ e ∈ l, f e = false

theorem emptyEdges (hb : 0 < b) {l : List (E n)} (nd : l.Nodup) :
    count (samples n b) (Absent l)*b^l.length =
      (samples n b).length*(b-1)^l.length := by
  induction l with
  | nil => simp [count,Absent,mconst]
  | cons e l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have eq := heads (pool := allPairs n) (F := fun f => bit (Absent l f)) hb (pair e)
      (fun f g same => by
        have h : Absent l f ↔ Absent l g := forall_congr' fun x => forall_congr' fun hx =>
          by rw [same x (fun he => ne (he ▸ hx))]
        simp only [h])
    let H := mass (samples n b) (fun f => if f e then bit (Absent l f) else 0)
    change H*b = count (samples n b) (Absent l) at eq
    have split : count (samples n b) (Absent (e::l)) + H = count (samples n b) (Absent l) := by
      unfold count H
      rw [← mplus]
      apply Host.list_congr
      intro f _
      cases he : f e <;> simp [Absent,he]
    have step : count (samples n b) (Absent (e::l))*b = count (samples n b) (Absent l)*(b-1) := by
      rw [Nat.mul_sub,Nat.mul_one]
      have z := congrArg (fun r => r*b) split
      simp only [Nat.add_mul] at z
      omega
    rw [List.length_cons,Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc,step,
      Nat.mul_right_comm,ih nd]
    ac_rfl

def star (x : V n) := (row x).map (key x)
noncomputable def ind (x : V n) (f : State n) := bit (Absent (star x) f)
noncomputable def isolated (f : State n) := mass (vs n) fun x => ind x f

theorem degreeZero (f : State n) (x : V n) :
    Absent (star x) f ↔ load id (graph f) x = 0 := by
  rw [valence,List.length_eq_zero_iff,List.eq_nil_iff_forall_not_mem]
  simp [Absent,star,adj,LocalGraph.unit]

theorem starUnique (x : V n) : (star x).Nodup :=
  Grid.uniqMap (row_nd _) (fun _ _ h => Classical.byContradiction fun he => inject he h)

theorem first (hb : 0 < b) (x : V n) :
    mass (samples n b) (ind x)*b^(n-1) = (samples n b).length*(b-1)^(n-1) := by
  have h := emptyEdges hb (starUnique x)
  rw [show (star x).length = n-1 by simp [star,row_len]] at h
  exact h

theorem pairLaw (hb : 0 < b) (ne : x ≠ y) :
    mass (samples n b) (fun f => ind x f*ind y f) * (b^(n-1)*b^(n-1)) * (b-1) =
      (samples n b).length * ((b-1)^(n-1)*(b-1)^(n-1)) * b := by
  let l := star x ++ (rest y x).map (key y)
  have nd : l.Nodup := by
    unfold l;rw [List.nodup_append]
    refine ⟨starUnique _,Grid.uniqMap (rest_nd _ _) (fun _ _ h =>
      Classical.byContradiction fun he => inject he h),?_⟩
    intro e he t ht eq; subst t
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨u,hu,h⟩ := List.mem_map.mp ht
    rcases sides h with hv|hv
    · exact ne hv.1.symm
    · exact ((rest_mem _ _ _).mp hu).2 hv.2
  have len : l.length+1 = n-1+(n-1) := by
    unfold l rest star
    rw [List.length_append,List.length_map,List.length_map,
      List.length_erase_of_mem ((row_mem _ _).mpr ne),row_len,row_len]
    have := x.isLt
    have := y.isLt
    have hh : x.val ≠ y.val := fun h => ne (Fin.ext h)
    omega
  have same : ∀ f, Absent l f ↔ Absent (star x) f ∧ Absent (star y) f := by
    intro f
    constructor
    · intro h
      refine ⟨fun e he => h e (List.mem_append_left _ he),?_⟩
      intro e he
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
      by_cases hzx : z = x
      · subst z
        rw [commute]
        exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨y,(row_mem _ _).mpr ne.symm,rfl⟩))
      · exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨z,
          (rest_mem _ _ _).mpr ⟨(row_mem _ _).mp hz,hzx⟩,rfl⟩))
    · rintro ⟨p,q⟩ e he
      rcases List.mem_append.mp he with h|h
      · exact p e h
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact q _ (List.mem_map.mpr ⟨z,(row_mem _ _).mpr ((rest_mem _ _ _).mp hz).1,rfl⟩)
  have h : mass (samples n b) (fun f => ind x f*ind y f) = count (samples n b) (Absent l) := by
    apply Host.list_congr
    intro f _
    rw [same f]
    by_cases x0 : Absent (star x) f <;> simp [ind,x0]
  rw [h,← Nat.pow_add,← Nat.pow_add,← len,Nat.pow_succ,Nat.pow_succ,
    ← Nat.mul_assoc,emptyEdges hb nd]
  ac_rfl
end Isolate38

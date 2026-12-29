import SubsetFT.LocalBatch
namespace SubsetFT.Path
open Directed Sharp Rect Scale Std
variable {n : Nat} {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {s t x y u v : Fin n} {G : Rel n} {p : Fin n → Fin n}
variable {a b c : A} {w : Cost n A} {H : Edges n} {X S W : Hit.V n}

variable {K B : Nat} {F : Plan n A}
def entries (X : Hit.V n) (Y : Fin n → Hit.V n) : Edges n :=
  X.flatMap fun x => (Y x).map fun t => (x,t)

theorem entries_mem {Y : Fin n → Hit.V n} :
    (x,t) ∈ entries X Y ↔ x ∈ X ∧ t ∈ Y x := by simp [entries]

theorem mass (X : Hit.V n) (k : Nat) (Y : Fin n → Hit.V n)
    (hy : ∀ x, (Y x).length ≤ k) (f : Fin n → Nat) :
    (entries X Y).length ≤ X.length*k ∧
    ((entries X Y).map fun i => f i.1).sum ≤ k*(X.map f).sum := by
  constructor
  · rw [entries,List.length_flatMap]
    exact sumBound X _ k (fun i _ => by simpa using hy i)
  unfold entries
  induction X with
  | nil => simp
  | cons i X ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.mul_add]
    apply Nat.add_le_add _ ih
    apply Nat.le_trans (sumBound _ _ (f i) (by
      intro j hj
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hj
      exact Nat.le_refl _))
    rw [List.length_map]
    exact Nat.mul_le_mul_right _ (hy i)

theorem serve {goal : Edges n → Prop} (h : F.ReadyAt W x t goal)
    (mono : ∀ U V, U ⊆ V → goal U → goal V)
    (P : Fin n → Prop) (ok : F.anc x t → P x ∧
      ∀ v, F.anc x v → ¬F.anc v t → ¬P v) :
    ServiceAt (avoid F.G P) F.w W goal := by
  obtain ⟨Z,l,h⟩ := h
  rcases h with free|⟨xt,u,v,b,q,k,r⟩
  · exact ⟨Z,l,F.s,F.s,0,⟨.nil,fun _ w => w.ge (fun _ _ e => F.pos e.1)⟩,.nil,
      fun _ _ => mono _ _ (fun _ a => List.mem_append_left _ a) free⟩
  obtain ⟨px,no⟩ := ok xt
  have sub : Sub (avoid F.G P) (F.C x) :=
    fun _ _ e => ⟨e.1,fun eq => e.2.1 (eq.symm ▸ px),fun eq => e.2.2 (eq.symm ▸ px)⟩
  have m : Walk (inside (avoid F.G P) W) F.w u v b :=
    q.mono (fun _ _ e => ⟨⟨e.1.1.1,no _ e.1.2.1 e.1.1.2.1,no _ e.1.2.2 e.1.1.2.2⟩,e.2⟩)
  exact ⟨Z,l,u,v,b,⟨m.mono (fun _ _ e => e.1),fun _ p => k.2 (p.mono sub)⟩,m,
    fun U p => r U (p.mono (fun _ _ e => ⟨sub e.1,e.2⟩))⟩

def budget (N K B : Nat) := N*(2*(3*(K*B*B+2))+1)
theorem bill {k : Nat} (hK : 0 < K) (hB : 0 < B) (hk : k ≤ K*K)
    {a c u v : Nat} (ha : a ≤ n*k) (hc : c ≤ n*K)
    (hu : u*(K*B) ≤ K*n*(K*B)*(K*B) +
      2*(k*(n*((2*(3*(K*B*B+2))+1)))) + a*3*(K*B))
    (hv : v*B ≤ k*n*B*B +
      2*(K*(n*((2*(3*(K*B*B+2))+1)))) + c*3*B) :
    u+v ≤ 84*(n*K*K*B) := by
  let z := n*K*K*B
  have k1 : n*K ≤ n*K*K := by simpa using Nat.mul_le_mul_left (n*K) (show 1 ≤ K from hK)
  have k2 : n ≤ n*K := by simpa using Nat.mul_le_mul_left n (show 1 ≤ K from hK)
  have k3 : n*K*K*B ≤ z := Nat.le_refl _
  have k4 : n*K*K ≤ z := Nat.le_trans
    (by simpa using Nat.mul_le_mul_left (n*K*K) (show 1 ≤ B from hB)) k3
  have nk : n*k ≤ n*K*K := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left n hk
  have big : 0 < K*B*B := Nat.mul_pos (Nat.mul_pos hK hB) hB
  have bank := Nat.mul_le_mul_left n (
    (show 2*(3*(K*B*B+2))+1 ≤ 19*(K*B*B) by omega))
  have au : u ≤ 42*z := by
    have one : K*n*(K*B)*(K*B) = z*(K*B) := by unfold z; ac_rfl
    have two : 2*(k*(n*((2*(3*(K*B*B+2))+1)))) ≤ 38*(z*(K*B)) := by
      apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk bank))
      rw [show 38 = 2*19 by decide]
      exact Nat.le_of_eq (by unfold z; ac_rfl)
    have three : a*3*(K*B) ≤ 3*(z*(K*B)) := by
      rw [Nat.mul_comm a,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hK hB)
    rw [Nat.mul_assoc 42]
    omega
  have av : v ≤ 42*z := by
    have one : k*n*B*B ≤ z*B := by
      apply Nat.le_trans (Nat.mul_le_mul_right B (Nat.mul_le_mul_right B
        (Nat.mul_le_mul_right n hk)))
      exact Nat.le_of_eq (by unfold z; ac_rfl)
    have two : 2*(K*(n*((2*(3*(K*B*B+2))+1)))) ≤ 38*(z*B) := by
      apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K bank))
      rw [show 38 = 2*19 by decide]
      exact Nat.le_of_eq (by unfold z; ac_rfl)
    have three : c*3*B ≤ 3*(z*B) := by
      rw [Nat.mul_comm c,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    apply Nat.le_of_mul_le_mul_right _ hB
    rw [Nat.mul_assoc 42]
    omega
  omega

theorem regional (F : Plan n A) (W X S : Hit.V n) (district pool : Fin n → Hit.V n)
    (fee : Fin n → Nat) (g : Fin n → Fin n → Edges n → Prop)
    (mono : ∀ x t U V, U ⊆ V → g x t U → g x t V)
    (nd : S.Nodup) (pk : 0 < K) (pb : 0 < B) (lim : S.length < K*K)
    (qx : X.length ≤ W.length) (total : (X.map fee).sum ≤ budget W.length K B)
    (bounds : ∀ x, x ∈ X → ∀ z, z ∈ district x →
      z ∈ W ∧ district x ⊆ pool z ∧ (pool z).length ≤ fee x)
    (jobs : ∀ x, x ∈ X → ∀ t, t ∈ S → F.ReadyAt (district x) x t (g x t)) :
    ∃ U : Edges n, U.length ≤ 84*(W.length*K*K*B) ∧ ∀ x, x ∈ X → ∀ t, t ∈ S → g x t U := by
  classical
  have ex := exceptions F.anc S nd (fun a b => Below.trans a b)
    (fun a b => Below.compare a b) pk
  let Y := fun x => Classical.choose (ex x)
  let col := band F.anc S K
  let ordinary := fun x => S.filter fun t => !(Y x).contains t
  let special := fun x => (Y x).filter fun t => S.contains t
  let E := entries X ordinary
  let M := entries X special
  let cost := fun i : Fin n × Fin n => fee i.1
  let task := fun i : Fin n × Fin n => g i.1 i.2
  obtain ⟨D,ld,h⟩ := share W district pool cost E (List.range K)
    (fun c => avoid F.G (fun y => col y = c)) task (K*B) (Nat.mul_pos pk pb)
    (w := F.w) (fun _ _ _ e => F.pos e.1)
    (by rintro ⟨x,t⟩ hi;exact bounds x (entries_mem.mp hi).1) (by
      rintro ⟨x,t⟩ hi
      obtain ⟨hx,hm⟩ := entries_mem.mp hi
      obtain ⟨ht,h⟩ := List.mem_filter.mp hm
      have no : t ∉ Y x := by simpa using h
      refine ⟨col x,List.mem_range.mpr (bandSmall F.anc S pk lim x),
        serve (jobs x hx t ht) (mono x t) _ ?_⟩
      intro b
      exact ⟨rfl,fun v xv vt eq => vt ((Classical.choose_spec (ex x)).2 t ht b no v xv eq)⟩)
  obtain ⟨R,lr,k⟩ := share W district pool cost M S F.J task B pb
    (w := F.w) (fun _ _ _ e => F.pos e.1)
    (by rintro ⟨x,t⟩ hi;exact bounds x (entries_mem.mp hi).1) (by
      rintro ⟨x,t⟩ hi
      obtain ⟨hx,hm⟩ := entries_mem.mp hi
      have ht : t ∈ S := List.contains_iff_mem.mp (List.mem_filter.mp hm).2
      exact ⟨t,ht,serve (jobs x hx t ht) (mono x t) _ (fun b => ⟨b,fun _ _ a => a⟩)⟩)
  refine ⟨D ++ R,?_,?_⟩
  · obtain ⟨e1,e2⟩ := mass X S.length ordinary (fun _ => List.length_filter_le _ _) fee
    obtain ⟨m1,m2⟩ := mass X K special (fun x => Nat.le_trans (List.length_filter_le _ _)
      (Classical.choose_spec (ex x)).1) fee
    rw [List.length_range] at ld
    rw [List.length_append]
    apply bill pk pb (Nat.le_of_lt lim)
      (Nat.le_trans e1 (Nat.mul_le_mul_right _ qx)) (Nat.le_trans m1 (Nat.mul_le_mul_right _ qx))
    · exact Nat.le_trans ld (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
        (Nat.mul_le_mul_left 2 (Nat.le_trans e2 (Nat.mul_le_mul_left _ total)))) (Nat.le_refl _))
    · exact Nat.le_trans lr (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
        (Nat.mul_le_mul_left 2 (Nat.le_trans m2 (Nat.mul_le_mul_left _ total)))) (Nat.le_refl _))
  intro x hx t ht
  by_cases mem : t ∈ Y x
  · obtain ⟨U,sub,r⟩ := k (x,t) (entries_mem.mpr ⟨hx,List.mem_filter.mpr
      ⟨mem,List.contains_iff_mem.mpr ht⟩⟩)
    exact mono _ _ _ _ (fun _ h => List.mem_append_right _ (sub h)) r
  obtain ⟨U,sub,r⟩ := h (x,t) (entries_mem.mpr ⟨hx,List.mem_filter.mpr ⟨ht,by simp [mem]⟩⟩)
  exact mono _ _ _ _ (fun _ h => List.mem_append_left _ (sub h)) r
end SubsetFT.Path

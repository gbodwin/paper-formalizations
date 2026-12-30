import FlowAssemble
set_option autoImplicit false
namespace Bridge.Clean.Flow
open scoped Classical
open Offline Offline.Three Offline.Forest Offline.Forest.Vertex Matching
variable {V : Type} {G Y : V → V → Prop} {d : V × V} {b n p k N T K : Nat}
    {s : List Row} {D : Pad} {v : List (V × V)}

theorem unitGap (hp : 0<p) (fit : p<n) (bound : T^2≤n^3*K^2) :
    Gap n p T K := by
  let G := fun x y => x<p ∧ y=p
  let pairs := (List.range p).map (fun i => (i,p))
  let cap := fun _ _ : Nat => 1
  refine ⟨Nat,G,List.range n,pairs,[(0,p)],cap,1,by simp,?_,?_,?_,?_,by decide,?_,?_,?_⟩
  · intro x y h
    exact ⟨List.mem_range.mpr (Nat.lt_trans h.1 fit),List.mem_range.mpr (h.2.symm ▸ fit)⟩
  · exact mapDistinct List.nodup_range (fun _ _ _ _ e => (Prod.mk.inj e).1)
  · simp [pairs]
  · intro d i
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp i
    have := List.mem_range.mp j
    exact ⟨List.mem_range.mpr (by omega),List.mem_range.mpr fit,Nat.ne_of_lt this⟩
  · exact Nat.zero_lt_one
  · intro d i
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp i
    exact direct ⟨List.mem_range.mp j,rfl⟩ (Nat.le_refl _)
  intro Y h
  obtain ⟨k,w⟩ := h (0,p) (List.mem_map.mpr ⟨0,List.mem_range.mpr hp,rfl⟩)
  have y : Y 0 p := by
    change Travel _ 0 p k at w
    cases w with
    | nil => omega
    | step z _ => exact z.1.2 ▸ z.2
  simpa [price,Dye.total,cost,count,select,cap,y] using bound

theorem lowRange (hn : 0<n) (hp : 0<p) (small : p<n)
    (opt : Offline.Opt n p T) (big : 1728≤K^2) : Gap n p T K := by
  apply unitGap hp small
  have nt := (Origin.sizes hn hp opt).1
  apply Nat.le_of_mul_le_mul_right _ hn
  have hi : T^3≤1728*n^4 := by
    by_cases e : 6*n≤T
    · have h := Strong.Compare.theorem80 hn hp (Offline.dominates (k:=3) opt.1).2
        (by decide) e (by omega)
      apply Nat.le_trans h
      rw [show n^4=n^2*n^2 from Nat.pow_add _ 2 2,Nat.pow_two]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_self_le_mul_self (by omega)))
    have j := Nat.pow_le_pow_left (by omega : T≤6*n) 3
    rw [Nat.mul_pow] at j
    exact Nat.le_trans j (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hn (by decide)))
  apply Nat.le_trans (Nat.mul_le_mul_left _ nt)
  rw [← Nat.pow_succ]
  apply Nat.le_trans hi
  rw [Nat.pow_succ n 3,Nat.mul_right_comm,Nat.mul_comm 1728]
  exact Nat.mul_le_mul_left _ big

theorem theorem65 (hn : 40≤n) (large : 1024000*(n/20)≤M n)
    (hp : 0<p) (fit : K*M n≤(n/4)^2) (range : p≤K*M n)
    (opt : Offline.Opt n p T) : Gap n p T (4096000*(27+2*K)) := by
  by_cases small : p<n
  · apply lowRange (by omega) hp small opt
    have h := Nat.pow_le_pow_left (show 42≤4096000*(27+2*K) by omega) 2
    exact Nat.le_trans (by decide) h
  exact mainRange hn large (by omega) (Nat.le_trans range fit) range opt

def Eventually (P : Nat → Prop) := ∃ l, ∀ n, l≤n → P n

theorem theorem6 (K : Nat) (pk : 1≤K)
    (external : Eventually (fun n => 1024000*(n/20)≤M n ∧ K*M n≤(n/4)^2)) :
    Eventually (fun n => Gap n (M n) (M n) (4096000*27) ∧
      ∀ p T, 0<p → p≤K*M n → Offline.Opt n p T → Gap n p T (4096000*(27+2*K))) := by
  obtain ⟨l,t⟩ := external
  refine ⟨l+40,?_⟩
  intro n h
  obtain ⟨a,b⟩ := t n (by omega)
  have i := Nat.le_mul_of_pos_left (M n) pk
  exact ⟨peak (by omega) a (Nat.le_trans i b),fun _ _ hp r => theorem65 (by omega) a hp b r⟩
end Bridge.Clean.Flow

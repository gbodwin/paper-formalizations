import SubsetFT.Short
import SubsetFT.Hit
namespace SubsetFT
open Std Scale
def cross {α β : Type} (xs : List α) (ys : List β) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

theorem cross_len {α β : Type} (xs : List α) (ys : List β) :
    (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih => unfold cross at *; simp [ih,Nat.succ_mul,Nat.add_comm]

theorem cross_mem {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x,y) ∈ cross xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [cross]

variable {n : Nat} {s t : Fin n} {f : Fault n}
def faults (n : Nat) : List (Fault n) :=
  let pairs := cross (List.finRange n) (List.finRange n)
  .ok :: ((List.finRange n).map Fault.vertex ++
    ((pairs.map fun p => Fault.edge p.1 p.2) ++ (pairs.map fun p => Fault.pair p.1 p.2)))

theorem allFaults (f : Fault n) : f ∈ faults n := by
  cases f with
  | ok => exact List.mem_cons_self
  | vertex x => exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩))
  | edge x y => exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(x,y),cross_mem.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩)))
  | pair x y => exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(x,y),cross_mem.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩)))

def queryCount (n : Nat) := n*n*(n+(n*n+n*n)+1)
def depth (n : Nat) := (queryCount n).log2 + 1

variable {A : Type} [Zero A] [Add A] [LE A] [Scale A]
variable {G : Rel n} {w : Cost n A}

def SplitAt (G : Rel n) (w : Cost n A) (s t : Fin n) (a : Refined A) (x : Fin n) :=
  s ≠ x ∧ x ≠ t ∧ ∃ b c, Walk G (refineCost w) s x b ∧
    Walk G (refineCost w) x t c ∧ a = b+c ∧ b.hops < a.hops ∧ c.hops < a.hops

theorem interior {a} (pos : Positive G (refineCost w)) (best : Best G (refineCost w) s t a) :
    (s = t ∧ a = 0) ∨ (s ≠ t ∧ ∃ D : Hit.V n, D.Nodup ∧ D.length+1 = a.hops ∧
      ∀ x, x ∈ D → SplitAt G w s t a x) := by
  have q := best.1
  induction q with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @step u v b p e ih =>
    right
    have before : Best G (refineCost w) s u b :=
      ⟨p,fun _ r => (shift _ _ _).mp (best.2 (.step r e))⟩
    have hops : (b + refineCost w u v).hops = b.hops+1 := rfl
    have neq : ∀ x c, Best G (refineCost w) s x c → c.hops ≤ b.hops → x ≠ v := by
      rintro x c h le rfl
      have k := congrArg Refined.hops (h.unique best)
      omega
    have root : Best G (refineCost w) s s 0 := ⟨.nil,fun _ r => r.ge pos⟩
    refine ⟨neq _ _ root (Nat.zero_le _),?_⟩
    rcases ih before with ⟨rfl,rfl⟩|⟨su,D,nd,len,ok⟩
    · exact ⟨[],by simp,rfl,by simp⟩
    refine ⟨u::D,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_⟩
    · exact fun h => (ok u h).2.1 rfl
    · rw [List.length_cons,len]; rfl
    intro x hx
    rcases List.mem_cons.mp hx with rfl|k
    · exact ⟨su,neq _ _ before (Nat.le_refl _),b,_,p,.step .nil e,by rw [zero_add],
        Nat.lt_succ_self _,show 1 < b.hops + 1 by omega⟩
    · obtain ⟨sx,_,d,c,l,r,eq,hd,hc⟩ := ok x k
      have good := (show Best G (refineCost w) s u (d+c) from eq ▸ before).left l r
      exact ⟨sx,neq _ _ good (Nat.le_of_lt hd),d,_,l,.step r e,by rw [eq,assoc],
        by omega,show c.hops+1 < b.hops+1 by omega⟩

def Splits (G : Rel n) (w : Cost n A) (L : Nat) (R : Hit.V n) :=
  ∀ ⦃s t f a⦄, Best (cut G f) (refineCost w) s t a → L < a.hops →
    ∃ x, x ∈ R ∧ SplitAt (cut G f) w s t a x

theorem landmarks (pos : Positive G (refineCost w)) (hn : 0 < n) {k L : Nat}
    (budget : n ≤ k*L) :
    ∃ R : Hit.V n, R.length ≤ depth n * k ∧ Splits G w L R := by
  classical
  let I := (Fin n × Fin n) × Fault n
  let long := fun (i : I) (a : Refined A) =>
    Best (cut G i.2) (refineCost w) i.1.1 i.1.2 a ∧ L < a.hops
  let valid := fun i (D : Hit.V n) => D.Nodup ∧ L ≤ D.length ∧
    ∀ a, long i a → ∀ x, x ∈ D → SplitAt (cut G i.2) w i.1.1 i.1.2 a x
  have choose : ∀ i, ∃ o : Option (Hit.V n), (∀ D, o = some D → valid i D) ∧
      (∀ a, long i a → ∃ D, o = some D) := by
    intro i
    by_cases h : ∃ a, long i a
    · obtain ⟨a,ha,la⟩ := h
      rcases interior (fun _ _ e => pos e.1) ha with ⟨_,eq⟩|⟨_,D,nd,len,ok⟩
      · subst a; exact False.elim (Nat.not_lt_zero L la)
      refine ⟨some D,?_,fun _ _ => ⟨D,rfl⟩⟩
      intro D' eq; cases eq
      exact ⟨nd,by omega,fun b hb => by rw [hb.1.unique ha]; exact ok⟩
    · exact ⟨none,fun _ h => by contradiction,fun a ha => False.elim (h ⟨a,ha⟩)⟩
  let F := fun i => Classical.choose (choose i)
  let J := cross (cross (List.finRange n) (List.finRange n)) (faults n)
  have large : Hit.Large (J.filterMap F) L := by
    intro D h
    obtain ⟨i,_,eq⟩ := List.mem_filterMap.mp h
    have hd := (Classical.choose_spec (choose i)).1 D eq
    exact ⟨hd.1,hd.2.1⟩
  have small : (J.filterMap F).length < 2^depth n := by
    apply Nat.lt_of_le_of_lt (List.length_filterMap_le _ _)
    have len : J.length = queryCount n := by simp [J,queryCount,faults,cross_len]
    rw [len]
    exact Nat.lt_log2_self
  obtain ⟨R,len,hit⟩ := Hit.hit _ large hn budget small
  refine ⟨R,len,?_⟩
  intro s t f a ha l
  let i : I := ((s,t),f)
  have hi : i ∈ J := cross_mem.mpr ⟨cross_mem.mpr
    ⟨List.mem_finRange _,List.mem_finRange _⟩,allFaults f⟩
  obtain ⟨D,eq⟩ := (Classical.choose_spec (choose i)).2 a ⟨ha,l⟩
  obtain ⟨x,hx,hd⟩ := hit D (List.mem_filterMap.mpr ⟨i,hi,eq⟩)
  exact ⟨x,hx,((Classical.choose_spec (choose i)).1 D eq).2.2 a ⟨ha,l⟩ x hd⟩

end SubsetFT

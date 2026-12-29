import VeryFaulty.Owners

/-! Explicit B.8 parameters with δ = 1/6. This tests what follows from
the stated premise alone, independently of any other paper. -/
namespace VeryFaulty.Unit.Subdivision
set_option synthInstance.maxSize 256
open Finset Sum
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {d k : ℕ}
abbrev N (I J : Type) (d k : ℕ) := I ⊕ J ⊕ (I × J × Fin (d+1)) ⊕ Fin k
abbrev left (i : I) : N I J d k := inl i
abbrev right (j : J) : N I J d k := inr (inl j)
abbrev mid (i : I) (j : J) (a : Fin (d+1)) : N I J d k := inr (inr (inl (i,j,a)))

def arc : N I J d k → N I J d k → Prop
  | .inl i,.inr (.inr (.inl (x,_,a))) => i = x ∧ a = 0
  | .inr (.inr (.inl (i,j,a))),.inr (.inr (.inl (x,y,b))) =>
    i = x ∧ j = y ∧ b.val = a.val+1
  | .inr (.inr (.inl (_,j,a))),.inr (.inl y) => j = y ∧ a = Fin.last d
  | _,_ => False

noncomputable def net (I J : Type) [Fintype I] [Fintype J] (d k : ℕ) : Edges (N I J d k) := by
  classical
  exact univ.filter (fun e => arc e.1 e.2)

omit [DecidableEq I] [DecidableEq J] in
theorem mem {a b : N I J d k} : (a,b) ∈ net I J d k ↔ arc a b := by simp [net]

def gate (p : I × J) : N I J d k × N I J d k := (left p.1,mid p.1 p.2 0)
def owned (p : I × J) : Edges (N I J d k) := {gate p}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem distinct {p q : I × J} {e : N I J d k × N I J d k}
    (he : e ∈ owned p) (he' : e ∈ owned q) : p = q := by
  have eq := (mem_singleton.mp he).symm.trans (mem_singleton.mp he')
  simpa [gate,mid,left,Prod.ext_iff] using eq

omit [DecidableEq I] [DecidableEq J] in
theorem clean : Clean (net I J d k) := by
  rintro (i|j|⟨x,y,a⟩|u) (i'|j'|⟨x',y',b⟩|v) h g <;>
    simp only [mem,arc] at h g
  omega

def height : N I J d k → ℕ
  | .inl _ => 0
  | .inr (.inl _) => d+2
  | .inr (.inr (.inl (_,_,a))) => a.val+1
  | .inr (.inr (.inr _)) => 0

omit [DecidableEq I] [DecidableEq J] in
theorem separation : Separated (net I J d k) left right (d+2) := by
  have hf : Feasible (net I J d k) one height := by
    rintro (i|j|⟨x,y,a⟩|u) (i'|j'|⟨x',y',b⟩|v) h <;>
      simp only [mem,arc,height,one] at h ⊢
    · obtain ⟨_,rfl⟩ := h; simp
    · obtain ⟨_,rfl⟩ := h; simp
    · omega
  intro i j a p
  simpa [height,left,right] using potential hf p

def detour (p : I × J) : N I J d k → ℕ
  | .inl i => if i = p.1 then 0 else 2*(d+2)
  | .inr (.inl j) => if j = p.2 then 3*(d+2) else d+2
  | .inr (.inr (.inl (i,j,a))) =>
    if j = p.2 then 2*(d+2)+a.val+1
    else if i = p.1 then a.val+1 else 2*(d+2)-(a.val+1)
  | .inr (.inr (.inr _)) => 0

local instance eqN : DecidableEq (N I J d k) := inferInstance

theorem gap (p : I × J) :
    Far (net I J d k \ owned p) (left p.1) (right p.2) (3*(d+2)) := by
  have hf : Feasible (net I J d k \ owned p) one (detour p) := by
    rintro (i|j|⟨x,y,a⟩|u) (i'|j'|⟨x',y',b⟩|v) h <;>
      simp only [mem_sdiff,mem,arc,false_and] at h
    · obtain ⟨⟨rfl,rfl⟩,hn⟩ := h
      simp [owned,gate,left,mid] at hn
      simp only [detour,one]
      split_ifs <;> simp_all <;> omega
    · obtain ⟨⟨rfl,rfl⟩,_⟩ := h
      simp only [detour,one,Fin.val_last]
      split_ifs <;> omega
    · obtain ⟨⟨rfl,rfl,h⟩,_⟩ := h
      simp only [detour,one]
      split_ifs <;> omega
  intro a q
  simpa [detour,left,right] using potential hf q

omit [DecidableEq I] [DecidableEq J] in
theorem chain (p : I × J) (K : Edges (N I J d k))
    (incl : ∀ e ∈ net I J d k, (∀ q, e ∈ owned q → q = p) → e ∈ K) :
    Walk K one (left p.1) (right p.2) (d+2) := by
  have path (a : Fin (d+1)) : Walk K one (left p.1) (mid p.1 p.2 a) (a.val+1) := by
    induction a using Fin.induction with
    | zero =>
      have e : (left p.1,mid p.1 p.2 0) ∈ K :=
        incl _ (mem.mpr ⟨rfl,rfl⟩) (fun _ h => distinct h (mem_singleton_self _))
      exact Walk.forward .nil e
    | succ a ih =>
      have e : (mid p.1 p.2 a.castSucc,mid p.1 p.2 a.succ) ∈ K :=
        incl _ (mem.mpr ⟨rfl,rfl,rfl⟩) (by simp [owned,gate,mid,left])
      exact ih.forward e
  have e : (mid p.1 p.2 (Fin.last d),right p.2) ∈ K :=
    incl _ (mem.mpr ⟨rfl,rfl⟩) (by simp [owned,gate,mid,left])
  exact (path (Fin.last d)).forward e

theorem alternate (p : I × J) (i : I) (j : J) (hi : i ≠ p.1) (hj : j ≠ p.2) :
    Walk (net I J d k \ owned p) one (left p.1) (right p.2) (3*(d+2)) := by
  have q (r : I × J) (hne : r ≠ p) :
      Walk (net I J d k \ owned p) one (left r.1) (right r.2) (d+2) :=
    chain r _ fun e h m => mem_sdiff.mpr ⟨h,fun he => hne (m p he).symm⟩
  rw [show 3*(d+2) = (d+2)+(d+2)+(d+2) by omega]
  exact ((q (p.1,j) (fun e => hj (congrArg Prod.snd e))).append
    (q (i,j) (fun e => hi (congrArg Prod.fst e))).reverse).append
    (q (i,p.2) (fun e => hi (congrArg Prod.fst e)))

theorem instanceB8 :
    Ownership (net I J d k) left right Prod.fst Prod.snd (d+2) (2*(d+2)) owned := by
  refine ⟨clean,separation,fun _ _ _ => distinct,fun p => chain p _ (fun _ h _ => h),?_⟩
  intro p
  rw [show d+2+2*(d+2) = 3*(d+2) by omega]
  exact gap p

theorem exact_code :
    Code (pruning (net I J d k) owned) left right Prod.fst Prod.snd (d+2) (2*(d+2)) := by
  apply owned_code _ _ _ _ _ _ _ _ clean separation _ instanceB8.gap
  intro p
  apply chain p
  intro e he onlyp
  exact (pruning_iff _ _ _).mpr ⟨he,fun q h => decide_eq_true (onlyp q h)⟩

def used (d : ℕ) := d^2 + d^3 + d^5*(d+1)
def pad (d : ℕ) := (2*(d+2))^6 - used d
abbrev SideS (d : ℕ) := Fin (d^2)
abbrev SideT (d : ℕ) := Fin (d^3)
abbrev Vertices (d : ℕ) := N (SideS d) (SideT d) d (pad d)

theorem fits (hd : 2 ≤ d) : used d ≤ (2*(d+2))^6 := by
  have h (a : ℕ) (ha : a ≤ 6) : d^a ≤ d^6 := Nat.pow_le_pow_right (by omega) ha
  calc
    used d = d^2 + d^3 + d^6 + d^5 := by unfold used; ring
    _ ≤ 64*d^6 := by have := h 2 (by decide); have := h 3 (by decide); have := h 5 (by decide); omega
    _ = (2*d)^6 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

theorem vertices (hd : 2 ≤ d) : Fintype.card (Vertices d) = (2*(d+2))^6 := by
  simp only [Vertices,N,SideS,SideT,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  convert Nat.add_sub_of_le (fits hd) using 1
  unfold pad used; ring

theorem dimensions (hd : 2 ≤ d) :
    Fintype.card (Vertices d) = (2*(d+2))^6 ∧
    Fintype.card (SideS d) = d^2 ∧ Fintype.card (SideT d) = d^3 ∧
    Fintype.card (SideS d × SideT d) = d^5 ∧
    d^2 ≤ (2*(d+2))^2 ∧ (2*(d+2))^2 ≤ 16*d^2 ∧
    d^3 ≤ (2*(d+2))^3 ∧ (2*(d+2))^3 ≤ 64*d^3 ∧
    d^5*d ≤ Fintype.card (Vertices d) := by
  rw [vertices hd,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have bound (r : ℕ) : (2*(d+2))^r ≤ 4^r*d^r := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  refine ⟨rfl,rfl,rfl,by ring,Nat.pow_le_pow_left (by omega) _,bound 2,
    Nat.pow_le_pow_left (by omega) _,bound 3,?_⟩
  rw [← pow_succ]
  exact Nat.pow_le_pow_left (by omega) _

theorem full_b8 (hd : 2 ≤ d) :
    Ownership (net (SideS d) (SideT d) d (pad d)) left right Prod.fst Prod.snd
      (d+2) (2*(d+2)) owned ∧
    Code (pruning (net (SideS d) (SideT d) d (pad d)) owned)
      left right Prod.fst Prod.snd (d+2) (2*(d+2)) ∧
    ∀ p : SideS d × SideT d,
      Walk (net (SideS d) (SideT d) d (pad d) \ owned p) one
        (left p.1) (right p.2) (3*(d+2)) := by
  refine ⟨instanceB8,exact_code,?_⟩
  intro p
  have more (a : ℕ) (ha : 2 ≤ a) (x : Fin a) : ∃ y : Fin a, y ≠ x := by
    by_cases h : x.val = 0
    · exact ⟨⟨1,ha⟩,by intro he; have := congrArg Fin.val he; simp [h] at this⟩
    · exact ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e.symm)⟩
  obtain ⟨i,hi⟩ := more _ (hd.trans (Nat.le_pow (by decide : 0 < 2))) p.1
  obtain ⟨j,hj⟩ := more _ (hd.trans (Nat.le_pow (by decide : 0 < 3))) p.2
  exact alternate p i j hi hj

end VeryFaulty.Unit.Subdivision

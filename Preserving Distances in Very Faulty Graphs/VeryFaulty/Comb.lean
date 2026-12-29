import VeryFaulty.Unit
import Mathlib.Data.Fintype.Sigma
namespace VeryFaulty.Unit.Comb
open Finset Sum
variable {d : ℕ} (B : ℕ) (T : Tree)
def width (d B : ℕ) := d*(B+3)
def gap (i : Fin d) := (d-i.val)*(B+3)
abbrev Node (d : ℕ) (B : ℕ) (T : Tree) := (Σ i : Fin d, Fin (gap B i)) ⊕ (Fin d × T.V)
theorem gapPos (i : Fin d) : 0 < gap B i := Nat.mul_pos (by omega) (by omega)
def start (i : Fin d) : Node d B T := inl ⟨i,⟨0,gapPos B i⟩⟩
def sub (i : Fin d) (x : T.V) : Node d B T := inr (i,x)
def last (i : Fin d) : Fin (gap B i) :=
  ⟨gap B i-1,by have := gapPos B i; omega⟩

def Arc {d : ℕ} : Node d B T → Node d B T → Prop
  | .inl ⟨i,a⟩,.inl ⟨j,b⟩ =>
    (a.val = 0 ∧ b.val = 0 ∧ j.val = i.val+1) ∨ (j = i ∧ b.val = a.val+1)
  | .inl ⟨i,a⟩,.inr (j,y) => j = i ∧ a = last B i ∧ y = T.root
  | .inr _,.inl _ => False
  | .inr (i,x),.inr (j,y) => j = i ∧ (x,y) ∈ T.graph

noncomputable def graph (d : ℕ) : Edges (Node d B T) := by
  classical
  exact univ.filter fun (x,y) => Arc B T x y

theorem mem {x y : Node d B T} : (x,y) ∈ graph B T d ↔ Arc B T x y := by
  simp [graph]

noncomputable def next (hd : 0 < d) : Tree where
  V := Node d B T
  L := Fin d × T.L
  graph := graph B T d
  root := start B T ⟨0,hd⟩
  leaf z := sub B T z.1 (T.leaf z.2)

theorem clean (hs : Clean T.graph) : Clean (graph B T d) := by
  rintro (⟨i,a⟩|⟨i,x⟩) (⟨j,b⟩|⟨j,y⟩) h he <;>
    simp only [mem,Arc] at h he
  · omega
  · exact hs h.2 he.2

def Cut (r : Fin d) (F : Edges T.V) : Node d B T → Node d B T → Prop
  | .inl ⟨i,a⟩,.inl ⟨j,b⟩ => i = r ∧ a.val = 0 ∧ b.val = 0 ∧ j.val = r.val+1
  | .inr (i,x),.inr (j,y) => i = r ∧ j = r ∧ (x,y) ∈ F
  | _,_ => False

noncomputable def faults (r : Fin d) (F : Edges T.V) := by
  classical
  exact (graph B T d).filter fun (x,y) => Cut B T r F x y

theorem survives {x y : Node d B T} {r : Fin d} {F : Edges T.V} :
    (x,y) ∈ graph B T d \ faults B T r F ↔ Arc B T x y ∧ ¬ Cut B T r F x y := by
  simp [faults,mem]; tauto

theorem fault_count (r : Fin d) (F : Edges T.V) : (faults B T r F).card ≤ F.card+1 := by
  classical
  let A := (univ : Finset (Fin d)).filter fun j => j.val = r.val+1
  have ha : A.card ≤ 1 := card_le_one.mpr fun _ h _ g =>
    Fin.ext ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm)
  let f := fun j : Fin d => (start B T r,start B T j)
  have hsub : faults B T r F ⊆ lift (sub B T r) F ∪ A.image f := by
    rintro ⟨(⟨i,a⟩|⟨i,x⟩),(⟨j,b⟩|⟨j,y⟩)⟩ h
    all_goals have hh := (mem_filter.mp h).2
    · obtain ⟨rfl,ha,hb,hj⟩ := hh
      apply mem_union_right
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,by simp [f,start,Fin.ext_iff,ha,hb]⟩
    · exact False.elim hh
    · exact False.elim hh
    · obtain ⟨rfl,rfl,hf⟩ := hh
      exact mem_union_left _ (lift_mem _ hf)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_image_le.trans ha)))

theorem along {n : ℕ} (f : Fin n → Node d B T) (E : Edges (Node d B T))
    (z : Fin n) (step : ∀ u v : Fin n, v.val = u.val+1 → v ≤ z → (f u,f v) ∈ E) :
    Walk E one (f ⟨0,Nat.zero_lt_of_lt z.isLt⟩) (f z) z.val := by
  suffices ∀ j : Fin n, j ≤ z → Walk E one (f ⟨0,Nat.zero_lt_of_lt z.isLt⟩) (f j) j.val from this z le_rfl
  rintro ⟨j,hj⟩ h
  induction j with
  | zero => exact .nil
  | succ j ih =>
    exact (ih (by omega) (by simp only [Fin.le_def] at *; omega)).forward (step _ _ rfl h)

theorem reach (r : Fin d) (F : Edges T.V) (x : T.V) (a : ℕ)
    (p : Walk (T.graph \ F) one T.root x a) :
    Walk (graph B T d \ faults B T r F) one (start B T ⟨0,Nat.zero_lt_of_lt r.isLt⟩) (sub B T r x)
      (r.val + gap B r + a) := by
  let E := graph B T d \ faults B T r F
  have l := along B T (start B T) E r (by
    intro u v h hv
    apply (survives B T).mpr
    simp [start,Arc,Cut]; omega)
  let f := fun j : Fin (gap B r) => (inl ⟨r,j⟩ : Node d B T)
  have c := along B T f E (last B r) (by
    intro u v h _
    apply (survives B T).mpr
    simp [f,Arc,Cut,h])
  have h : (f (last B r),sub B T r T.root) ∈ E := by
    apply (survives B T).mpr
    simp [f,sub,Arc,Cut]
  have l' : Walk E one (start B T ⟨0,Nat.zero_lt_of_lt r.isLt⟩) (sub B T r T.root) (r.val + gap B r) := by
    have hh := (l.append c).forward h
    have he : r.val + (last B r).val + 1 = r.val + gap B r := by
      simp only [last]; have := gapPos B r; omega
    simpa only [one,he] using hh
  exact l'.append (walk_map p (sub B T r) (by
    intro u v he
    apply (survives B T).mpr
    simpa [sub,Arc,Cut] using he))

def base (r i : Fin d) := if i ≤ r then i.val else width d B
def potentialAt (r : Fin d) (φ : T.V → ℕ) : Node d B T → ℕ
  | inl ⟨i,a⟩ => base B r i + a.val
  | inr (i,x) => base B r i + gap B i + if i = r then φ x else 0

theorem feasible (r : Fin d) (F : Edges T.V) (φ : T.V → ℕ)
    (hf : Feasible (T.graph \ F) one φ) (h0 : φ T.root = 0) :
    Feasible (graph B T d \ faults B T r F) one (potentialAt B T r φ) := by
  rintro (⟨i,a⟩|⟨i,x⟩) (⟨j,b⟩|⟨j,y⟩) h <;>
    rw [survives] at h <;> simp only [Arc,Cut,potentialAt,one] at h ⊢
  · rcases h with ⟨⟨ha,hb,hj⟩|⟨rfl,hb⟩,h⟩
    · unfold base; split_ifs <;> omega
    · omega
  · obtain ⟨⟨rfl,rfl,rfl⟩,_⟩ := h
    have := gapPos B j
    simp [last,h0]; omega
  · exact h.1.elim
  · obtain ⟨⟨hji,he⟩,hn⟩ := h
    subst j
    by_cases hi : i = r
    · subst i
      have := hf (mem_sdiff.mpr ⟨he,fun h => hn ⟨rfl,rfl,h⟩⟩)
      simp only [one,ite_true] at this ⊢; omega
    · simp [hi]

theorem branch (r : Fin d) : r.val + gap B r ≤ width d B := by
  have h := Nat.mul_le_mul_right (B+3) (Nat.sub_add_cancel r.isLt.le).le
  rw [Nat.add_mul] at h
  have := Nat.mul_le_mul_left r.val (by omega : 1 ≤ B+3)
  unfold gap width
  omega

theorem earlier {r i : Fin d} (hi : i < r) :
    r.val + gap B r + B + 2 ≤ i.val + gap B i := by
  have h := Nat.mul_le_mul_right (B+3)
    (by omega : (d-r.val)+1+(r.val-i.val-1) ≤ d-i.val)
  rw [Nat.add_mul,Nat.add_mul,one_mul] at h
  have := Nat.mul_le_mul_left (r.val-i.val-1) (by omega : 1 ≤ B+3)
  unfold gap
  omega

theorem good (hd : 0 < d) {h : ℕ} (g : Good T h B) :
    Good (next B T hd) (h+1) (width d B+B) := by
  classical
  refine ⟨clean B T g.simple,?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hh := Prod.mk.inj (Sum.inr.inj he)
    exact Prod.ext hh.1 (g.inj hh.2)
  rintro ⟨r,x⟩
  obtain ⟨F,_,hc,a,ha,p,φ,hφ,h0,hx,hother⟩ := g.choose x
  refine ⟨faults B T r F,filter_subset _ _,(fault_count B T r F).trans (by omega),
    r.val + gap B r + a,Nat.add_le_add (branch B r) ha,reach B T r F _ _ p,
    potentialAt B T r φ,feasible B T r F φ hφ h0,?_,?_,?_⟩
  · simp [next,start,potentialAt,base,Fin.le_def]
  · simp [next,sub,potentialAt,base,hx]
  rintro ⟨i,y⟩ hne
  change _ ≤ potentialAt B T r φ (sub B T i (T.leaf y))
  simp only [sub,potentialAt,base]
  rcases lt_trichotomy i r with hi|rfl|hi
  · have := earlier B hi
    rw [ite_eq_left hi.le,ite_eq_right hi.ne]; omega
  · have := hother y (fun he => hne (by rw [he]))
    simp only [le_refl,ite_true]; omega
  · have hl : B+3 ≤ gap B i := by
      simpa only [one_mul,gap] using Nat.mul_le_mul_right (B+3) (by omega : 1 ≤ d-i.val)
    have := branch B r
    rw [ite_eq_right hi.not_ge,ite_eq_right hi.ne']
    omega

end VeryFaulty.Unit.Comb

namespace VeryFaulty.Unit
open Comb

def trivialTree : Tree where
  V := Fin 1
  L := Fin 1
  graph := ∅
  root := 0
  leaf _ := 0

theorem baseGood : Good trivialTree 0 0 := by
  have : Subsingleton trivialTree.L := (inferInstance : Subsingleton (Fin 1))
  refine ⟨fun _ _ h => (Finset.notMem_empty _ h).elim,fun _ _ _ => Subsingleton.elim _ _,?_⟩
  intro i
  exact ⟨∅,Finset.empty_subset _,by simp,0,le_rfl,.nil,fun _ => 0,
    fun _ _ _ => ⟨by exact Nat.zero_le _,by exact Nat.zero_le _⟩,rfl,rfl,fun _ h => (h (Subsingleton.elim _ _)).elim⟩

open Finset Sum
namespace Comb

variable {d h B : ℕ} {T : Tree}

/-- Summing the connector lengths in opposite orders. -/
theorem size_next (hd : 0 < d) (B : ℕ) (T : Tree) :
    2*Fintype.card (next B T hd).V =
      d*((d+1)*(B+3))+d*(2*Fintype.card T.V) := by
  have hs : 2*(∑ i : Fin d, gap B i) = d*((d+1)*(B+3)) := by
    have eq (i : Fin d) : gap B i + gap B (Fin.revPerm i) = (d+1)*(B+3) := by
      change (d-i.val)*(B+3) + (d-i.rev.val)*(B+3) = _
      rw [← add_mul,Fin.val_rev]
      congr 1
      omega
    have a := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
    rw [sum_add_distrib,Equiv.sum_comp Fin.revPerm (gap B),sum_const,card_univ,
      Fintype.card_fin] at a
    rwa [two_mul]
  change 2*Fintype.card (Node d B T) = _
  simp only [Node,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin]
  rw [mul_add,hs]
  ring

/-- A depth label with an attaining path to every vertex and a maximum at a leaf. -/
def Height (T : Tree) (B : ℕ) : Prop :=
  ∃ φ, Feasible T.graph one φ ∧ φ T.root = 0 ∧
    (∀ x, φ x ≤ B ∧ Walk T.graph one T.root x (φ x)) ∧ ∃ j, φ (T.leaf j) = B

theorem height_exact (z : Height T B) :
    (∀ x, Within T.graph one T.root x B) ∧ ∃ i, ∀ n, Walk T.graph one T.root (T.leaf i) n → B ≤ n := by
  obtain ⟨φ,hf,h0,hp,i,hi⟩ := z
  refine ⟨fun x => ⟨_,(hp x).2,(hp x).1⟩,i,?_⟩
  intro n p
  simpa [h0,hi] using potential hf p

def level (B : ℕ) (T : Tree) (φ : T.V → ℕ) : Node d B T → ℕ
  | inl ⟨i,a⟩ => i.val + a.val
  | inr (i,x) => i.val + gap B i + φ x

theorem height_next (hd : 0 < d) (z : Height T B) :
    Height (next B T hd) (width d B+B) := by
  obtain ⟨φ,hf,h0,hp,i,hi⟩ := z
  refine ⟨level B T φ,?_,rfl,?_,(⟨0,hd⟩,i),?_⟩
  · change Feasible (graph B T d) one (level B T φ)
    rintro (⟨i,a⟩|⟨i,x⟩) (⟨j,b⟩|⟨j,y⟩) he <;>
      rw [mem] at he <;> simp only [Arc,level,one] at he ⊢
    · rcases he with ⟨_,_,_⟩|⟨rfl,_⟩ <;> omega
    · obtain ⟨rfl,rfl,rfl⟩ := he
      have := gapPos B j
      simp only [last,h0]; omega
    · obtain ⟨rfl,he⟩ := he
      have ht := hf he
      simp only [one] at ht; omega
  · rintro (⟨r,a⟩|⟨r,x⟩)
    · change r.val + a.val ≤ _ ∧ Walk (graph B T d) one (start B T ⟨0,hd⟩) (inl ⟨r,a⟩) _
      have l := along B T (start B T) (graph B T d) r (by
        intro u v hv _
        simp [mem,start,Arc,hv])
      let f := fun j : Fin (gap B r) => (inl ⟨r,j⟩ : Node d B T)
      have c := along B T f (graph B T d) a (by
        intro u v hv _
        simp [f,mem,Arc,hv])
      exact ⟨by have := branch B r; omega,l.append c⟩
    · have p := reach B T r ∅ x _ (by simpa using (hp x).2 : Walk (T.graph \ ∅) one T.root x (φ x))
      exact ⟨Nat.add_le_add (branch B r) (hp x).1,p.mono sdiff_subset⟩
  · simp [next,sub,level,gap,width,hi]
end Comb

theorem baseHeight : Height trivialTree 0 := by
  refine ⟨fun _ => 0,fun _ _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩,rfl,?_,(0 : Fin 1),rfl⟩
  intro x
  have h : x = trivialTree.root := (inferInstance : Subsingleton (Fin 1)).allEq _ _
  rw [h]; exact ⟨le_rfl,.nil⟩

/-- Together with reachability in Height, the parent criterion gives a
rooted tree. A leaf is a vertex with no children. -/
structure Rooted (T : Tree) : Prop where
  first : ∀ x, (x,T.root) ∉ T.graph
  parents : ∀ x y z, (x,z) ∈ T.graph → (y,z) ∈ T.graph → x = y
  terminal : ∀ z, (∀ y, (z,y) ∉ T.graph) ↔ ∃ j, T.leaf j = z

theorem baseRooted : Rooted trivialTree := by
  refine ⟨fun _ => notMem_empty _,fun _ _ _ h => False.elim (notMem_empty _ h),?_⟩
  intro z
  exact ⟨fun _ => ⟨(0 : Fin 1),(inferInstance : Subsingleton (Fin 1)).allEq _ _⟩,fun _ _ => notMem_empty _⟩

theorem rooted_next {T : Tree} {d : ℕ} (B : ℕ) (hd : 0 < d) (z : Rooted T) :
    Rooted (next B T hd) := by
  constructor
  · change ∀ x, (x,start B T ⟨0,hd⟩) ∉ graph B T d
    rintro (⟨i,a⟩|⟨i,x⟩) h <;> simp [start,Comb.mem,Arc] at h
  · change ∀ x y z, (x,z) ∈ graph B T d → (y,z) ∈ graph B T d → x = y
    rintro (⟨i,a⟩|⟨i,x⟩) (⟨j,b⟩|⟨j,y⟩) (⟨k,c⟩|⟨k,t⟩) hx hy <;>
      simp only [Comb.mem,Arc] at hx hy
    · have e : i = j := by omega
      subst j
      have r : a = b := by omega
      rw [r]
    · obtain ⟨rfl,rfl,_⟩ := hx
      obtain ⟨rfl,rfl,_⟩ := hy
      rfl
    · obtain ⟨_,_,rfl⟩ := hx
      exact (z.first _ hy.2).elim
    · obtain ⟨_,_,rfl⟩ := hy
      exact (z.first _ hx.2).elim
    · obtain ⟨rfl,hx⟩ := hx
      obtain ⟨rfl,hy⟩ := hy
      rw [z.parents _ _ _ hx hy]
  · change ∀ x, (∀ y, (x,y) ∉ graph B T d) ↔ ∃ j : Fin d × T.L, sub B T j.1 (T.leaf j.2) = x
    rintro (⟨i,a⟩|⟨i,x⟩)
    · constructor
      · intro h
        exfalso
        by_cases he : a = last B i
        · exact h (inr (i,T.root)) (by simp [Comb.mem,Arc,he])
        have hb : a.val+1 < gap B i := by
          have : a.val ≠ gap B i-1 := fun e => he (Fin.ext e)
          omega
        exact h (inl ⟨i,⟨a.val+1,hb⟩⟩) (by simp [Comb.mem,Arc])
      · rintro ⟨⟨j,l⟩,he⟩
        cases he
    · constructor
      · intro h
        obtain ⟨j,rfl⟩ := (z.terminal x).mp fun y hy => h (inr (i,y)) (by simp [Comb.mem,Arc,hy])
        exact ⟨(i,j),rfl⟩
      · rintro ⟨⟨j,l⟩,he⟩
        change inr (j,T.leaf l) = (inr (i,x) : Node d B T) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
        rintro (⟨k,c⟩|⟨k,y⟩) hy <;> simp only [Comb.mem,Arc] at hy
        exact (z.terminal _).mpr ⟨l,rfl⟩ _ hy.2

/-- B.1 and B.2 with the individual connector lengths of the paper. -/
theorem lemmaB1 (d : ℕ) (hd : 0 < d) (h : ℕ) :
    ∃ (T : Tree) (B : ℕ), Good T h B ∧ Rooted T ∧ Height T B ∧ B+3 = 3*(d+1)^h ∧
      Fintype.card T.L = d^h ∧ 2*Fintype.card T.V ≤ 3*(h+1)*(d+1)^(h+1) := by
  induction h with
  | zero => exact ⟨trivialTree,0,baseGood,baseRooted,baseHeight,by simp,by rw [pow_zero]; exact Fintype.card_fin 1,
      by rw [show Fintype.card trivialTree.V = 1 from Fintype.card_fin 1]; simp; omega⟩
  | succ h ih =>
    obtain ⟨T,B,g,t,z,hb,hl,hc⟩ := ih
    refine ⟨next B T hd,_,good B T hd g,rooted_next B hd t,height_next hd z,?_,?_,?_⟩
    · unfold width
      rw [hb,pow_succ,add_assoc,hb]
      ring
    · change Fintype.card (Fin d × T.L) = _; rw [Fintype.card_prod,Fintype.card_fin,hl,pow_succ,mul_comm]
    · rw [size_next,hb]
      calc
        _ ≤ (d+1)*((d+1)*(3*(d+1)^h)) + (d+1)*(3*(h+1)*(d+1)^(h+1)) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
            (Nat.mul_le_mul (by omega) hc)
        _ = _ := by ring

theorem selectors (d : ℕ) (hd : 0 < d) (h : ℕ) :
    ∃ (T : Tree) (B : ℕ), Good T h B ∧ B+3 = 3*(d+1)^h ∧ Fintype.card T.L = d^h ∧
      Fintype.card T.V ≤ 3*(h+1)*(d+1)^(h+1) := by
  obtain ⟨T,B,g,_,_,hb,hl,hc⟩ := lemmaB1 d hd h
  exact ⟨T,B,g,hb,hl,by omega⟩
end VeryFaulty.Unit

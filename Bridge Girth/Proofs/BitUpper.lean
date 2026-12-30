import BitIntervals
set_option autoImplicit false
namespace Bridge.Clean.Offline
open Hop Hop.Core Distance Distance.Online
open scoped Classical
variable {P V Q W : Type} {E : Edge P V} {F : Edge Q W} {A : P → P → Prop}
  {s : Rows P V} {ps : List P} {vs : List V} {n p T k : Nat}
variable {G H D : Arcs} {d e : Nat × Nat} {x y z a b : Nat} {l : Arcs}
variable {b m h : Nat} {X Y : Type}
namespace Oracle

/-- A fixed dictionary, independent of the graph and the queries. -/
theorem dictionary [Inhabited Y] (xs : List X) (ys : List Y) (nd : xs.Nodup)
    (h : ys.length ≤ xs.length) :
    ∃ f : X → Y, ∀ y∈ys, ∃ x∈xs, f x=y := by
  induction ys generalizing xs with
  | nil => exact ⟨fun _ => default,by simp⟩
  | cons y ys ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      obtain ⟨no,u⟩ := List.nodup_cons.mp nd
      obtain ⟨f,t⟩ := ih xs u (Nat.le_of_succ_le_succ h)
      refine ⟨fun a => if a=x then y else f a,?_⟩
      intro z i
      rcases List.mem_cons.mp i with rfl|k
      · exact ⟨x,List.mem_cons_self,by simp⟩
      obtain ⟨a,j,r⟩ := t _ k
      have ne : a≠x := fun eq => no (eq ▸ j)
      exact ⟨a,.tail _ j,by simp [ne,r]⟩

def lists (s : List X) : Nat → List (List X)
| 0 => [[]]
| k+1 => [] :: s.flatMap (fun x => (lists s k).map (List.cons x))

theorem enumerate (s t : List X) (l' : t.length≤k) (i : t⊆s) : t∈lists s k := by
  induction k generalizing t with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : t.length=0)]
    simp [lists]
  | succ k ih =>
    cases t with
    | nil => exact .head _
    | cons a t =>
      obtain ⟨i,j⟩ := List.cons_subset.mp i
      exact .tail _ (List.mem_flatMap.mpr ⟨a,i,List.mem_map.mpr
        ⟨t,ih _ (Nat.le_of_succ_le_succ l') j,rfl⟩⟩)

theorem size (s : List X) (k : Nat) : (lists s k).length ≤ (s.length+1)^k := by
  induction k with
  | zero => simp [lists]
  | succ k ih =>
    have eq : ∀ u : List X, (u.flatMap (fun x => (lists s k).map (List.cons x))).length =
        u.length*(lists s k).length := by
      intro u
      induction u with
      | nil => simp
      | cons x u g =>
        rw [List.flatMap_cons,List.length_append,List.length_map,g,List.length_cons,Nat.succ_mul,
          Nat.add_comm]
    rw [lists,List.length_cons,eq,Nat.pow_succ,Nat.mul_comm ((s.length+1)^k),Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.pow_pos (by omega))

def width (n k : Nat) := ((n.log2+1)+(n.log2+1))*k

theorem book (n k : Nat) : ∃ f : List Bool → Arcs, ∀ H : Arcs, H.length≤k →
    Within H (List.range n) → ∃ w∈words (width n k), f w=H := by
  let s := Distance.square (List.range n)
  have cap : s.length+1 ≤ 2^((n.log2+1)+(n.log2+1)) := by
    have z : n<2^(n.log2+1) := Nat.lt_log2_self
    rw [Nat.pow_add]
    dsimp [s]
    rw [squareSize,List.length_range]
    have := Nat.mul_le_mul z z
    rw [Nat.succ_mul,Nat.mul_succ] at this
    omega
  have len : (lists s k).length ≤ (words (width n k)).length := by
    have t := Nat.le_trans (size s k) (Nat.pow_le_pow_left cap k)
    rw [← Nat.pow_mul] at t
    have v := wordsLen (width n k)
    rw [Nat.pow_succ] at v
    have pos : 0 < 2^(width n k) := Nat.pow_pos (by decide)
    unfold width at *
    omega
  obtain ⟨f,v⟩ := dictionary _ _ (wordsND _) len
  exact ⟨f,fun H l' i => v _ (enumerate s H l' (fun {_} h => squareMem.mpr (i _ h)))⟩

theorem suffixSimple {q : Nat} (a : Simple G x y l) (m : q∈x::l.map Prod.snd) :
    ∃ t, Simple G q y t := by
  obtain ⟨p',nd⟩ := a
  induction p' with
  | nil =>
    simp at m
    subst q
    exact ⟨[],.nil _,by simp⟩
  | step e p' ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨_,.step e p',nd⟩
    exact ih h (List.nodup_cons.mp nd).2

theorem simple (a : Connect G x y) : ∃ t, Simple G x y t := by
  obtain ⟨_,p'⟩ := a
  induction p' with
  | nil => exact ⟨[],.nil _,by simp⟩
  | @step x z y l e _ ih =>
    obtain ⟨t,j⟩ := ih
    by_cases m : x∈z::t.map Prod.snd
    · exact suffixSimple j m
    exact ⟨_,.step e j.1,List.nodup_cons.mpr ⟨m,j.2⟩⟩

noncomputable def answer (H : Arcs) (d : Nat × Nat) : Option Arcs :=
  if c : Connect H d.1 d.2 then some (simple c).choose else none

def Exact (n p b : Nat) :=
  ∃ read : Decoder, ∀ G D : Arcs, G.Nodup → D.Nodup → Within G (List.range n) →
    Within D (List.range n) → D.length=p →
    ∃ w∈words b, ∀ d∈D, Correct G d (read w d) ∧
      ∀ l, read w d=some l → Simple G d.1 d.2 l

theorem relax (v : Exact n p b) : Bound n p b := by
  obtain ⟨read,c⟩ := v
  refine ⟨read,?_⟩
  intro G D j t a i h
  obtain ⟨w,u,r⟩ := c G D j t a i h
  exact ⟨w,u,fun d m => (r d m).1⟩

theorem upper (rp : Value n p k) : Exact n p (width n k) := by
  obtain ⟨f,c⟩ := book n k
  refine ⟨fun w => answer (f w),?_⟩
  intro G D j t a i h
  obtain ⟨H,subH,keep,len⟩ := rp.1 _ _ j t a i h
  obtain ⟨w,u,eq⟩ := c _ len (fun _ m => a _ (subH.subset m))
  refine ⟨w,u,?_⟩
  intro d m
  simp only [eq,answer]
  split
  · rename_i ok
    have e := (simple ok).choose_spec
    have g := e.1.change (H:=G) (fun _ r => subH.subset (e.1.subset r))
    refine ⟨g,?_⟩
    intro l b
    cases b
    exact ⟨g,e.2⟩
  rename_i no
  exact ⟨fun r => no (keep d m r),by simp⟩

def Minimum (n p b : Nat) := Exact n p b ∧ ∀ j, Exact n p j → b≤j

theorem theorem43 (hn : 2≤n) (hp : 0<p) (fit : p≤n*n) (rp : Value n p k) :
    ∃ b, Minimum n p b ∧ k≤114*b ∧ b≤((n.log2+1)+(n.log2+1))*k := by
  obtain ⟨b,v,m⟩ := leastSize (Exact n p) _ (upper rp)
  exact ⟨b,⟨v,m⟩,lower hn hp fit (relax v) rp,m _ (upper rp)⟩
end Oracle
end Bridge.Clean.Offline

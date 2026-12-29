import SubsetFT.NoShortcut
namespace SubsetFT.Attach
open Rect Transfer
variable {n a b g : Nat} {dir : Bool}

variable {N m : Nat}
structure Expansion (n N : Nat) where
  up : Fin n → Fin N
  down : Fin N → Fin n
  same : ∀ v, down (up v) = v

namespace Expansion
variable {E : Expansion n N} {G : Rel n} {H : Rel N}
def mkPad (hn : 0 < n) (le : n ≤ N) : Expansion n N where
  up := Fin.castLE le
  down := fun i => if h : i.val < n then ⟨i.val,h⟩ else ⟨0,hn⟩
  same := by intro v; simp [v.isLt]

def net (E : Expansion n N) (G : Rel n) : Rel N :=
  fun i j => E.up (E.down i) = i ∧ E.up (E.down j) = j ∧ G (E.down i) (E.down j)
def pull (E : Expansion n N) (H : Rel N) : Rel n := fun i j => H (E.up i) (E.up j)
theorem forward (E : Expansion n N) {i j : Fin n} (e : G i j) : E.net G (E.up i) (E.up j) := by
  simp [net,E.same,e]
theorem shape (E : Expansion n N) (h : Shape dir G) : Shape dir (E.net G) := by
  constructor
  · intro d
    obtain ⟨r,k⟩ := h.1 d
    exact ⟨fun i => r (E.down i),fun _ _ e => k _ _ e.2.2⟩
  intro d
  exact ⟨fun _ _ e => ⟨e.2.1,e.1,(h.2 d).1 e.2.2⟩,fun _ e => (h.2 d).2 _ e.2.2⟩

def push (E : Expansion n N) (f : Fault n) : Fault N :=
  match f with
  | .vertex x => .vertex (E.up x)
  | _ => .ok

theorem restore {P : Rel n} {Q : Rel N}
    (pr : Preserves (E.net G) H (unit N) Q (single dir true))
    (pairs : ∀ i j, P i j → Q (E.up i) (E.up j)) :
    Preserves G (E.pull H) (unit n) P (single dir true) := by
  have sub : Sub (E.pull H) G := by
    intro i j e
    have h := (pr.1 e).2.2
    rwa [E.same,E.same] at h
  apply preserves_of_route sub
  rintro f hf i j pij d ⟨a,w,le⟩
  have hf' : single dir true (E.push f) := by cases f <;> simp [single,push]
  have forwardCut : ∀ u v, cut G f u v → cut (E.net G) (E.push f) (E.up u) (E.up v) := by
    intro u v e
    refine ⟨E.forward e.1,?_⟩
    cases f with
    | vertex x =>
      have inj : ∀ u v, E.up u = E.up v → u = v :=
        fun _ _ h => by simpa only [E.same] using congrArg E.down h
      exact ⟨fun h => e.2.1 (inj _ _ h),fun h => e.2.2 (inj _ _ h)⟩
    | _ => trivial
  obtain ⟨b,q,k⟩ := (pr.2 _ hf' _ _ (pairs _ _ pij) d).mp ⟨_,Code.embed E.up forwardCut w,le⟩
  have back : ∀ u v, cut H (E.push f) u v → cut (E.pull H) f (E.down u) (E.down v) := by
    intro u v e
    obtain ⟨l,r,_⟩ := pr.1 e.1
    refine ⟨by unfold pull;rw [l,r];exact e.1,?_⟩
    cases f with
    | vertex x =>
      exact ⟨fun h => e.2.1 (l.symm.trans (congrArg _ h)),
        fun h => e.2.2 (r.symm.trans (congrArg _ h))⟩
    | ok => trivial
    | edge | pair => simp [single] at hf
  have p := Code.embed E.down back q
  rw [E.same,E.same] at p
  exact ⟨_,p,k⟩

theorem cover (E : Expansion n N) (h : AtLeast dir (E.pull H) m) : AtLeast dir H m := by
  intro L k
  let f := fun e : Fin N × Fin N => (E.down e.1,E.down e.2)
  have lift : ∀ u v, (E.up u,E.up v) ∈ L → (u,v) ∈ L.map f :=
    fun u v he => List.mem_map.mpr ⟨_,he,by simp [f,E.same]⟩
  have le := h (L.map f) (fun _ _ e => (k e).imp (lift _ _)
    (fun z => ⟨z.1,lift _ _ z.2⟩))
  simpa using le
end Expansion

theorem enlarge (X : Hit.V n) (lo : X.length ≤ a) (hi : a ≤ n) :
    ∃ Y : Hit.V n, Y.Nodup ∧ Y.length = a ∧ X ⊆ Y := by
  let W := (List.finRange n).filter fun i => X.contains i
  have nd : W.Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  have sub : X ⊆ W := fun i h => List.mem_filter.mpr ⟨List.mem_finRange _,List.contains_iff_mem.mpr h⟩
  have small : W.length ≤ a := Nat.le_trans (nd.length_le_of_subset
    (l₂ := X) (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2)) lo
  suffices ∀ d, ∀ Z : Hit.V n, Z.Nodup → X ⊆ Z → Z.length+d = a →
      ∃ Y : Hit.V n, Y.Nodup ∧ Y.length = a ∧ X ⊆ Y from this (a-W.length) W nd sub (by omega)
  intro d
  induction d with
  | zero => exact fun Z nd sub h => ⟨Z,nd,h,sub⟩
  | succ d ih =>
    intro Z nd sub eq
    have missing : ∃ i : Fin n, i ∉ Z := by
      apply Classical.byContradiction
      intro no
      have le := (List.nodup_finRange n).length_le_of_subset
        (l₂ := Z) (fun i _ => Classical.byContradiction (fun h => no ⟨i,h⟩))
      rw [List.length_finRange] at le
      omega
    obtain ⟨i,h⟩ := missing
    exact ih (i::Z) (List.nodup_cons.mpr ⟨h,nd⟩) (fun _ k => List.mem_cons_of_mem _ (sub k))
      (by simp;omega)

def Result (dir : Bool) (N a m : Nat) :=
  ∃ (G : Rel N) (S : Hit.V N), Shape dir G ∧ S.Nodup ∧ S.length = a ∧
    ∀ H, Preserves G H (unit N) (productPairs S S) (single dir true) → AtLeast dir H m

theorem pad {G : Rel n} {S : Hit.V n} (hn : 0 < n) (le : n ≤ N) (lo : S.length ≤ a) (hi : a ≤ N)
    (shape : Shape dir G)
    (force : ∀ H, Preserves G H (unit n) (productPairs S S) (single dir true) → AtLeast dir H m) :
    Result dir N a m := by
  let E := Expansion.mkPad hn le
  obtain ⟨Y,nd,l,sub⟩ := enlarge (S.map E.up) (by simpa) hi
  refine ⟨_,Y,E.shape shape,nd,l,?_⟩
  intro H pr
  exact E.cover (force _ (Expansion.restore pr (fun i j ij =>
    ⟨sub (List.mem_map.mpr ⟨_,ij.1,rfl⟩),sub (List.mem_map.mpr ⟨_,ij.2,rfl⟩)⟩)))
end SubsetFT.Attach

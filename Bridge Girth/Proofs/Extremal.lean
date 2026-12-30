import Dense
set_option autoImplicit false
namespace Bridge.Clean
variable {P V : Type} {E : Edge P V} {s : Rows P V} {ps : List P} {vs : List V}

theorem Data.area (d : Data E s ps vs) : s.length ≤ ps.length * vs.length := by
  apply capacity s Prod.fst ps vs.length d.row
  intro p _
  apply cardMap (f := Prod.snd) (sub.nodup d.nd) vs
  · intro x hx; exact d.col x (sel.mp hx).1
  · intro x hx y hy eq
    exact Prod.ext ((sel.mp hx).2.trans (sel.mp hy).2.symm) eq

/-- Mode false = unordered, mode true = ordered. -/
def Mode (orderedMode : Bool) (A : P → P → Prop) : Prop :=
  if orderedMode then Strict A else A = All

def Feasible (o : Bool) (n p k T : Nat) : Prop :=
  ∃ (Q W : Type) (E : Edge Q W) (A : Q → Q → Prop)
    (s : Rows Q W) (qs : List Q) (ws : List W),
    Mode o A ∧ Data E s qs ws ∧ Free E A k ∧
      qs.length = p ∧ ws.length = n ∧ s.length = T

def Maximum (o : Bool) (n p k T : Nat) : Prop :=
  Feasible o n p k T ∧ ∀ t, Feasible o n p k t → t ≤ T

def CleanWitness (o : Bool) (n p k T : Nat) : Prop :=
  ∃ (Q W : Type) (E : Edge Q W) (A : Q → Q → Prop)
    (s : Rows Q W) (qs : List Q) (ws : List W),
    Mode o A ∧ Data E s qs ws ∧ Free E A k ∧
      s.length ≤ T ∧ T ≤ 16 * s.length ∧
      Regular s Prod.fst qs p T ∧ Regular s Prod.snd ws n T

theorem seed (o : Bool) (n p k : Nat) (hn : 0 < n) : Feasible o n p k p := by
  let l := List.range p
  let t := l.map (fun i => (i,0))
  let A : Nat → Nat → Prop := if o then (· < ·) else All
  refine ⟨Nat,Nat,fun _ _ _ => False,A,t,l,List.range n,?_,?_,?_,List.length_range,
    List.length_range,by simp [t,l]⟩
  · cases o
    · rfl
    · exact (show Strict (fun x y : Nat => x < y) from
        ⟨Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans,fun _ _ => Nat.lt_or_gt_of_ne⟩)
  · have mem : ∀ x ∈ t, x.1 ∈ l ∧ x.2 = 0 := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact ⟨hi,rfl⟩
    refine ⟨⟨fun a => a,fun a => a.elim,fun a => a.elim,?_⟩,
      mapDistinct List.nodup_range (fun i _ j _ eq => (Prod.mk.inj eq).1),
      List.nodup_range,List.nodup_range,fun x hx => (mem x hx).1,?_⟩
    · intro q x y a b ne
      exact False.elim (ne (((mem (q,x) a).2).trans (mem (q,y) b).2.symm))
    · intro x hx; rw [(mem x hx).2]; exact List.mem_range.mpr hn
  · intro _ _ _ _ _ w; exact w.river

theorem boundedMax (P : Nat → Prop) (n : Nat) (start : ∃ t, P t ∧ t ≤ n) :
    ∃ t, P t ∧ t ≤ n ∧ ∀ j, P j → j ≤ n → j ≤ t := by
  induction n with
  | zero =>
    obtain ⟨t,h,le⟩ := start
    exact ⟨t,h,le,by intros; omega⟩
  | succ n ih =>
    by_cases last : P (n+1)
    · exact ⟨n+1,last,Nat.le_refl _,fun _ _ h => h⟩
    have lt : ∀ t, P t → t ≤ n+1 → t ≤ n := by
      intro t ht le
      have ne : t ≠ n+1 := by intro e; subst t; exact last ht
      omega
    obtain ⟨a,ha,le⟩ := start
    obtain ⟨t,h,b,m⟩ := ih ⟨a,ha,lt a ha le⟩
    exact ⟨t,h,by omega,fun j hj le' => m j hj (lt j hj le')⟩

theorem maximumExists (o : Bool) (n p k : Nat) (hn : 0 < n) :
    ∃ T, p ≤ T ∧ Maximum o n p k T := by
  have bound : ∀ t, Feasible o n p k t → t ≤ p*n := by
    rintro _ ⟨_,_,_,_,_,_,_,_,d,_,rfl,rfl,rfl⟩
    exact d.area
  have small := seed o n p k hn
  obtain ⟨T,f,_,h⟩ := boundedMax (Feasible o n p k) (p*n) ⟨p,small,bound p small⟩
  exact ⟨T,h p small (bound p small),f,fun t ft => h t ft (bound t ft)⟩

theorem Solution.witness {o : Bool} {B : P × Nat → P × Nat → Prop} {k p n T : Nat}
    (sol : Solution s E B k p n T) (mode : Mode o B) : CleanWitness o n p k T := by
  obtain ⟨u,l,r,d,free,hi,lo,L,R,_⟩ := sol
  exact ⟨_,_,_,_,u,l,r,mode,d,free,hi,lo,L,R⟩

/-- Lemma 10 in the indicated finite ranges. T is exactly the attained
extremum on n vertices and p labelled paths, not a supplied upper bound. -/
theorem lemma10 (o : Bool) (n p k : Nat) (hn : 0 < n) (hp : 0 < p)
    (cut : k ≤ if o then 3 else 6) :
    ∃ T, Maximum o n p k T ∧ CleanWitness o n p k T := by
  obtain ⟨T,le,max⟩ := maximumExists o n p k hn
  refine ⟨T,max,?_⟩
  obtain ⟨Q,W,F,A,u,l,r,mode,d,free,rfl,rfl,rfl⟩ := max.1
  cases o with
  | false =>
    change A = All at mode
    subst A
    exact (d.unorderedSix (by omega) free cut).witness rfl
  | true =>
    change Strict A at mode
    exact (d.orderedThree (by omega) free cut).witness mode.lift
end Bridge.Clean

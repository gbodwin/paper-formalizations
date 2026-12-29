prelude
import Split36
namespace Flow36
open JointCover Host Fabric
variable {V E : Type}
def vertices (y : V) (p : Path V E) := p.map Arc.src ++ [y]

def Circuit (phys : E → V × V) (G : List E) (p : Path V E) : Prop :=
  p ≠ [] ∧ (p.map Arc.src).Nodup ∧ ∃ x, Chain phys G x x p

abbrev Parts (V E : Type) := Path V E × List (Path V E)

structure Cleaned (phys : E → V × V) (G : List E) (x y : V)
    (p : Path V E) (u : Parts V E) : Prop where
  chain : Chain phys G x y u.1
  simple : (vertices y u.1).Nodup
  shorter : u.1.length ≤ p.length
  cycles : ∀ c ∈ u.2, Circuit phys G c
  exactUses : ∀ w, mass p w = mass u.1 w + mass u.2 (fun c => mass c w)

variable [DecidableEq V] {phys : E → V × V} {G : List E} {x y v : V} {p : Path V E}

def cutAt (v : V) : Path V E → Path V E × Path V E
  | [] => ([],[])
  | a::p => if a.src = v then ([],a::p) else
    let u := cutAt v p
    (a::u.1,u.2)

theorem cut_ok (ht : Chain phys G x y p) (hv : v ∈ vertices y p) :
    let u := cutAt v p
    p = u.1 ++ u.2 ∧ Chain phys G x v u.1 ∧ Chain phys G v y u.2 := by
  induction ht with
  | nil x =>
    simp [vertices] at hv
    subst v
    exact ⟨rfl,.nil _,.nil _⟩
  | @cons a p y ha hp ih =>
    rw [cutAt]
    split
    next eq =>
      subst v
      exact ⟨rfl,.nil _,.cons ha hp⟩
    next ne =>
      obtain ⟨he,hf,hg⟩ := ih ((List.mem_cons.mp hv).resolve_left (Ne.symm ne))
      exact ⟨congrArg (List.cons a) he,.cons ha hf,hg⟩

def clean (y : V) : Path V E → Parts V E
  | [] => ([],[])
  | a::p =>
    let u := clean y p
    if a.src ∈ vertices y u.1 then
      let t := cutAt a.src u.1
      (t.2,(a::t.1)::u.2)
    else (a::u.1,u.2)

omit [DecidableEq V] in
theorem start (ht : Chain phys G x y p) : x ∈ vertices y p := by
  cases ht with
  | nil => exact List.mem_singleton_self _
  | cons => exact List.mem_cons_self

theorem erase_ok (ht : Chain phys G x y p) : Cleaned phys G x y p (clean y p) := by
  induction ht with
  | nil x => exact ⟨.nil _,by simp [clean,vertices],Nat.le_refl _,by simp [clean],fun _ => rfl⟩
  | @cons a p y ha hp ih =>
    let u := clean y p
    have hc : Cleaned phys G a.dst y p u := ih
    rw [clean]
    by_cases h : a.src ∈ vertices y u.1
    · let t := cutAt a.src u.1
      have hq : u.1 = t.1 ++ t.2 ∧ Chain phys G a.dst a.src t.1 ∧ Chain phys G a.src y t.2 :=
        cut_ok hc.chain h
      obtain ⟨he,hf,hg⟩ := hq
      have hn := hc.simple
      rw [he,vertices,List.map_append,List.append_assoc] at hn
      obtain ⟨h1,h2,h3⟩ := List.nodup_append.mp hn
      have hlen := hc.shorter
      rw [he,List.length_append] at hlen
      change Cleaned _ _ _ _ _ (if a.src ∈ vertices y u.1 then (t.2,(a::t.1)::u.2) else _)
      simp only [h,ite_true]
      refine ⟨hg,h2,?_,?_,?_⟩
      · change t.2.length ≤ p.length+1
        omega
      · intro c hm
        rcases List.mem_cons.mp hm with rfl|hm
        · refine ⟨List.cons_ne_nil _ _,List.nodup_cons.mpr ⟨?_,h1⟩,a.src,.cons ha hf⟩
          exact fun hh => h3 _ hh _ (start hg) rfl
        · exact hc.cycles _ hm
      · intro w
        simp only [mcons,hc.exactUses,he,appMass]
        omega
    · change Cleaned _ _ _ _ _ (if a.src ∈ vertices y u.1 then _ else (a::u.1,u.2))
      simp only [h,ite_false]
      exact ⟨.cons ha hc.chain,List.nodup_cons.mpr ⟨h,hc.simple⟩,Nat.succ_le_succ hc.shorter,
        hc.cycles,fun w => by simp only [mcons,hc.exactUses,Nat.add_assoc]⟩

end Flow36

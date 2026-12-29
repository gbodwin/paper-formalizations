prelude
import Regulated

/-! Test the actual terminal set passed to the sparsifier.
Use a clique of order n and one isolated vertex n. -/
namespace CallSite
open JointCover Moving Fabric
abbrev Arc := Nat × Nat
abbrev Job := Arc × Nat

def graph (n x y : Nat) := x < n ∧ y < n ∧ x ≠ y
def tip (s : Bool) (a : Arc) := if s then a.2 else a.1
def arm (s : Bool) (j : Job) : Arc := (tip s j.1,j.2)
def via (j : Job) := if j.1.1 = j.1.2 then [] else [arm false j,arm true j]

variable {n W h s K x y : Nat} {l : List Arc} {D : List Arc} {J : List Job}

theorem component (ht : Trail id x y l) (hl : ∀ e ∈ l, ValidArc (graph n) e) :
    x = y ∨ x < n ∧ y < n := by
  induction ht with
  | stay => exact .inl rfl
  | step a =>
    rcases hl a List.mem_cons_self with he|⟨ha,hb,_⟩
    · exact .inl he
    · exact .inr ⟨ha,hb⟩
  | flip _ ih =>
    rcases ih hl with he|h
    · exact .inl he.symm
    · exact .inr h.symm
  | join _ _ ih ij =>
    have h := ih (fun _ he => hl _ (List.mem_append_left _ he))
    have g := ij (fun _ he => hl _ (List.mem_append_right _ he))
    omega

theorem bound (hp : Palette.Proper tip J) (e : Arc) (t : Bool) :
    mass J (fun j => hit e (arm t j)) ≤ 1 := by
  have hn : (J.map (arm t)).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ (hp t)
    intro a z he eq
    exact he (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  simpa only [mapMass] using oneHit hn e

theorem traffic (hp : Palette.Proper tip J) (e : Arc) :
    mass (J.flatMap via) (physical e) ≤ 4 := by
  have aux (a : Arc) : mass (J.flatMap via) (hit a) ≤ 2 := by
    rw [mjoin]
    apply Nat.le_trans _ (show mass J (fun j => hit a (arm false j) + hit a (arm true j)) ≤ 2 by
      rw [mplus]; exact Nat.add_le_add (bound hp _ _) (bound hp _ _))
    apply mono
    intro j _
    unfold via
    split <;> simp
  unfold physical
  rw [mplus]; exact Nat.add_le_add (aux _) (aux _)

theorem clique_expansion (hw : W ≤ n) (hh : 4 ≤ s*h) (hk : 8 ≤ K) :
    Expansion (graph n) (WeightedUnit (fun _ => W)) h s 1 K := by
  apply route_to_expansion
  intro D hu hd
  obtain ⟨J,hJ,hp,hb⟩ := Palette.color tip D (b := W) hu
  refine ⟨J.map (fun j => (j.1,via j)),by simpa [Function.comp_def] using hJ,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have hm : j.1 ∈ D := hJ ▸ List.mem_map_of_mem (f := Prod.fst) hj
    obtain ⟨l,ht,hl,_⟩ := hd j.1 hm
    have hhx := component ht hl
    change Trail id j.1.1 j.1.2 (via j) ∧ (∀ e ∈ via j, ValidArc (graph n) e) ∧
      2*(via j).length ≤ s*h
    unfold via
    split
    next he => exact ⟨by rw [he]; exact .stay _,by simp,by simp⟩
    next he =>
      obtain ⟨ha,hb'⟩ := hhx.resolve_left he
      have hj' := Nat.lt_of_lt_of_le (hb j hj) hw
      have ok (z : Nat) (hz : z < n) : ValidArc (graph n) (z,j.2) := by
        by_cases hx : z = j.2
        · exact .inl hx
        · exact .inr ⟨hz,hj',hx⟩
      refine ⟨.join (.step (arm false j)) (.flip (.step (arm true j))),?_,hh⟩
      intro e em
      simp at em
      rcases em with rfl|rfl
      · exact ok _ ha
      · exact ok _ hb'
  · intro e
    rw [used,List.flatMap_map]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (traffic hp e)) hk

theorem isolate {r : Nat} (h : Near (graph n) (fun _ => 0) r (n,x)) : n = x := by
  obtain ⟨l,ht,hl,_⟩ := h
  exact (component ht hl).resolve_right (fun hc => Nat.lt_irrefl _ hc.1)

theorem forced_singleton {r : Nat} {cs : List (List Nat)}
    (covered : ∃ c ∈ cs, n ∈ c)
    (short : ∀ c ∈ cs, ∀ x ∈ c, ∀ y ∈ c, Near (graph n) (fun _ => 0) r (x,y))
    (unique : ∀ c ∈ cs, c.Nodup) : [n] ∈ cs := by
  obtain ⟨c,hc,hm⟩ := covered
  have hx : ∀ x ∈ c, x = n := fun x he => (isolate (short c hc n hm x he)).symm
  have he : c = [n] := by
    cases c with
    | nil => contradiction
    | cons x xs =>
      have hn := (List.nodup_cons.mp (unique _ hc)).1
      have hxn : x = n := hx x List.mem_cons_self
      cases xs with
      | nil => rw [hxn]
      | cons y ys =>
        have hy := hx y (List.mem_cons_of_mem _ List.mem_cons_self)
        exact False.elim (hn (List.mem_cons.mpr (.inl (hxn.trans hy.symm))))
  exact he ▸ hc

theorem no_degree {A : Type} (g : A → Arc) (H : List A)
    (sub : ∀ e ∈ H, graph n (g e).1 (g e).2) : load g H n = 0 := by
  induction H with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨hx,hy,_⟩ := sub e List.mem_cons_self
    have hz : incident g n e = 0 := by
      simp [incident,Nat.ne_of_lt hx,Nat.ne_of_lt hy]
    change incident g n e + load g l n = _
    rw [hz,ih (fun a ha => sub a (List.mem_cons_of_mem e ha)),Nat.zero_add]

theorem terminal_host {A : Type} (g : A → Arc) (D : List A) (h : ∀ a ∈ D,
    (g a).1 ∈ [n] ∧ (g a).2 ∈ [n]) {E : Type} [DecidableEq E]
    (phys : E → Arc) (G : List E) :
    Embeds g phys D G 1 1 (fun _ => []) := by
  refine ⟨?_,?_⟩
  · intro a ha
    obtain ⟨hx,hy⟩ := h a ha
    rw [List.mem_singleton] at hx hy
    exact ⟨by rw [hx,hy]; exact .stay _,by simp,by simp⟩
  · intro e
    rw [mjoin]
    simp [mconst]

/-- A legal cone of parameters for Theorem 3.7. The star at n in the
complete graph on 0 through n costs n deletions. -/
theorem cut_cost (hw : 0 < W) (hh : 0 < h) (K n : Nat) :
    n*K ≤ h*((n+1)*W)*K := by
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_mul_of_pos_right _ hw)
    (Nat.le_mul_of_pos_left _ hh))
end CallSite

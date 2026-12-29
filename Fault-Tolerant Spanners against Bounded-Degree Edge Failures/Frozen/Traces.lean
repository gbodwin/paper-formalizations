prelude
import Transfer

/-! Compress simultaneous routing to a matching of formal terminals.
Every occurrence of a surviving subwalk gives a new gap, possibly a loop. -/
namespace Traces
open JointCover Fabric Host Paper SparseHost Transfer
variable {E V : Type}
abbrev Pin (E : Type) := E × Bool
abbrev Gap (E : Type) := Pin E × Pin E
abbrev Job (E : Type) := E × Nat
abbrev Code (E : Type) := Job E → List (Pin E)

def opp (a : Pin E) : Pin E := (a.1,!a.2)
def loc (phys : E → V × V) (a : Pin E) : V :=
  if a.2 then (phys a.1).2 else (phys a.1).1

def gaps (x y : Pin E) : List (Pin E) → List (Gap E)
  | [] => [(x,y)]
  | a::xs => (x,a) :: gaps (opp a) y xs

def row (p : Code E) (j : Job E) := gaps (j.1,false) (j.1,true) (p j)
def graph (F : List E) (d : Nat) (p : Code E) := (names F d).flatMap (row p)

variable [DecidableEq E] {phys : E → V × V} {H F : List E}
    {x y z : V} {a b c : Pin E} {xs ys : List (Pin E)}
    {k l d L C f m u ell : Nat} {p : Code E}

structure Valid (F : List E) (d L C : Nat) (p : Code E) : Prop where
  support : ∀ j ∈ names F d, ∀ a ∈ p j, a.1 ∈ F
  bound : ∀ j ∈ names F d, (p j).length ≤ L
  cap : ∀ e, mass (names F d) (fun j => mass (p j) (fun a => hit e a.1)) ≤ C

/-- Hypothesis purely on lists of signed symbols, independent of original vertices. -/
def Repair (E : Type) [DecidableEq E] (M d L C ell : Nat) : Prop :=
  ∀ F : List E, F.Nodup → F.length ≤ M → ∀ p : Code E, Valid F d L C p →
    ∀ e ∈ F, AtMost id (graph F d p) ell ((e,false),(e,true))

inductive Scan (phys : E → V × V) (safe : List E) :
    V → V → Nat → List (Pin E) → Prop
  | done {x y : V} {k : Nat} (h : AtMost phys safe k (x,y)) : Scan phys safe x y k []
  | next {x y : V} {a : Pin E} {xs : List (Pin E)} {k l : Nat} (h : AtMost phys safe k (x,loc phys a))
      (r : Scan phys safe (loc phys (opp a)) y l xs) :
      Scan phys safe x y (k+l+1) (a::xs)

omit [DecidableEq E] in
theorem before (h : AtMost phys H k (x,y)) (r : Scan phys H y z l xs) :
    Scan phys H x z (k+l) xs := by
  cases r with
  | done hr => exact .done (chain h hr (Nat.le_refl _))
  | @next _ _ a xs i j ha hr =>
    rw [show k+(i+j+1) = (k+i)+j+1 by omega]
    exact .next (chain h ha (Nat.le_refl _)) hr

omit [DecidableEq E] in
theorem concat (h : Scan phys H x y k xs) (r : Scan phys H y z l ys) :
    Scan phys H x z (k+l) (xs++ys) := by
  induction h with
  | done h => exact before h r
  | @next _ _ a xs i j ha _ ih =>
    rw [show i+j+1+l = i+(j+l)+1 by omega]
    exact .next ha (ih r)

omit [DecidableEq E] in
theorem scan_size (h : Scan phys H x y k xs) : xs.length ≤ k := by
  induction h with
  | done => simp
  | next _ _ ih => rw [List.length_cons]; omega

omit [DecidableEq E] in
theorem project (h : Scan phys H (loc phys a) (loc phys b) k xs)
    {c' : Gap E} (hg : c' ∈ gaps a b xs) (hl : k ≤ L) :
    AtMost phys H L (loc phys c'.1,loc phys c'.2) := by
  induction xs generalizing a k with
  | nil =>
    cases h with
    | done h =>
      obtain rfl := List.mem_singleton.mp hg
      exact enlarge (fun _ h => h) hl h
  | cons t ts ih =>
    cases h with
    | next h r =>
      rcases List.mem_cons.mp hg with rfl|hg'
      · exact enlarge (fun _ h => h) (by omega) h
      · exact ih r hg' (by omega)

def Reads (phys : E → V × V) (H F : List E) (x y : V) (w : List E) :=
  ∃ xs : List (Pin E), Scan phys (avoid H F) x y w.length xs ∧
    (∀ a ∈ xs, a.1 ∈ F) ∧ (∀ e, mass xs (fun a => hit e a.1) ≤ mass w (hit e))

theorem add_reads {w t : List E} (r : Reads phys H F x y w) (s : Reads phys H F y z t) :
    Reads phys H F x z (w++t) := by
  obtain ⟨xs,hx,hs,hc⟩ := r
  obtain ⟨ys,hy,ht,hd⟩ := s
  refine ⟨xs++ys,by rw [List.length_append]; exact concat hx hy,?_,?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (hs a) (ht a)
  · intro e
    rw [appMass,appMass]
    exact Nat.add_le_add (hc e) (hd e)

theorem read_both {w : List E} (ht : Trail phys x y w) (sub : w ⊆ H) (F : List E) :
    Reads phys H F x y w ∧ Reads phys H F y x w := by
  induction ht with
  | stay v =>
    have h : Reads phys H F v v [] := ⟨[],.done (stay _ _ _ _),by simp,by simp⟩
    exact ⟨h,h⟩
  | step e =>
    by_cases he : e ∈ F
    · exact ⟨⟨[(e,false)],Scan.next (phys := phys) (a := (e,false)) (stay _ _ 0 _) (.done (stay _ _ 0 _)),by simp [he],by simp⟩,
        ⟨[(e,true)],Scan.next (phys := phys) (a := (e,true)) (stay _ _ 0 _) (.done (stay _ _ 0 _)),by simp [he],by simp⟩⟩
    · have h : AtMost phys (avoid H F) 1 (phys e) :=
        single_edge (avoid_iff.mpr ⟨sub (by simp),he⟩) (Nat.le_refl _)
      exact ⟨⟨[],.done h,by simp,by simp⟩,⟨[],.done (rev h),by simp,by simp⟩⟩
  | flip _ ih => exact (ih sub).symm
  | join _ _ ih ij =>
    obtain ⟨r,r'⟩ := ih (fun _ h => sub (List.mem_append_left _ h))
    obtain ⟨s,s'⟩ := ij (fun _ h => sub (List.mem_append_right _ h))
    obtain ⟨xs,hx,hs,hc⟩ := add_reads s' r'
    refine ⟨add_reads r s, xs,by simpa [Nat.add_comm] using hx,hs,?_⟩
    intro e
    simpa only [appMass,Nat.add_comm] using hc e

theorem compress (r : Job E → List E)
    (hr : Embeds (fun j : Job E => phys j.1) phys (names F d) H L C r) :
    ∃ p : Code E, Valid F d L C p ∧
    ∀ g ∈ graph F d p, AtMost phys (avoid H F) L (loc phys g.1, loc phys g.2) := by
  have h : ∀ j : Job E, ∃ xs : List (Pin E), j ∈ names F d →
      Scan phys (avoid H F) (loc phys (j.1,false)) (loc phys (j.1,true)) (r j).length xs ∧
      (∀ a ∈ xs, a.1 ∈ F) ∧ ∀ e, mass xs (fun a => hit e a.1) ≤ mass (r j) (hit e) := by
    intro j
    by_cases hj : j ∈ names F d
    · obtain ⟨xs,hxs⟩ := (read_both (hr.1 j hj).1 (fun _ he => (hr.1 j hj).2.2 _ he) F).1
      exact ⟨xs,fun _ => hxs⟩
    · exact ⟨[],fun h => False.elim (hj h)⟩
  obtain ⟨p,hp⟩ := Classical.skolem.mp h
  refine ⟨p,⟨fun j hj => (hp j hj).2.1,
    fun j hj => Nat.le_trans (scan_size (hp j hj).1) (hr.1 j hj).2.1,?_⟩,?_⟩
  · intro e
    have hc := hr.2 e
    rw [mjoin] at hc
    exact Nat.le_trans (mono (fun j hj => (hp j hj).2.2 e)) hc
  · intro g hg
    obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp hg
    exact project (hp j hj).1 he (hr.1 j hj).2.1

omit [DecidableEq E] in
theorem realize {J : Type} {ends : J → Pin E × Pin E} {gs : List J}
    (h : AtMost ends gs ell (a,b))
    (hproj : ∀ g ∈ gs, AtMost phys H L (loc phys (ends g).1,loc phys (ends g).2)) :
    AtMost phys H (ell*L) (loc phys a,loc phys b) := by
  obtain ⟨w,ht,hl,hs⟩ := h
  have aux {v v' : Pin E} {t : List J} (ht : Trail ends v v' t) (hs : t ⊆ gs) :
      AtMost phys H (t.length*L) (loc phys v,loc phys v') := by
    induction ht with
    | stay => exact stay _ _ _ _
    | step g => simpa using hproj g (hs (by simp))
    | flip _ ih => exact rev (ih hs)
    | join _ _ ih ij =>
      rw [List.length_append,Nat.add_mul]
      exact chain (ih (fun _ h => hs (List.mem_append_left _ h)))
        (ij (fun _ h => hs (List.mem_append_right _ h))) (Nat.le_refl _)
  exact enlarge (fun _ h => h) (Nat.mul_le_mul_right L hl) (aux ht (fun _ h => hs _ h))

variable [DecidableEq V] {vs : List V} {M : Nat}

theorem weighted (hr : Repair E M d L C ell) (hsize : ∀ D : List E, D.Nodup → D.length ≤ M)
    (hd : ∀ e, (phys e).1 ≠ (phys e).2) :
    WeightedRepair phys f (f*d) L C (ell*L) := by
  intro H host F hn hs hl
  let g := fun j : Job E => phys j.1
  have uniq : (names F d).Nodup := by
    apply Grid.uniqJoin hn Prod.fst
    · intro x
      exact Grid.uniqMap List.nodup_range (by intro i j h; simpa using h)
    · intro x a ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      rfl
  have supp : ∀ a ∈ names F d, a.1 ∈ F := by
    intro a ha
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact he
  have load_ok : ∀ v, load g (names F d) v ≤ f*d := by
    intro v
    change mass (names F d) (fun a => incident phys v a.1) ≤ _
    rw [name_mass]
    exact Nat.mul_le_mul_right d (hl v)
  obtain ⟨r,h⟩ := host _ g (names F d) uniq (fun a _ => hd a.1)
    (fun a ha => single_edge (hs (supp a ha)) (Nat.le_refl _)) load_ok
  obtain ⟨p,hp,hg⟩ := compress r h
  intro e he
  exact realize (hr F hn (hsize F hn) p hp e he) hg

theorem spanner (phys : E → V × V) (input : List E)
    (hv : ∀ v, v ∈ vs) (hn : vs.Nodup)
    (inj : ∀ e e', phys e = phys e' → e = e')
    (loopless : ∀ e, (phys e).1 ≠ (phys e).2)
    (hm : 1 < m) (hu : 0 < u) (hs : vs.length ≤ m^(20*u))
    (hf : 0 < f) (hpos : 1 ≤ ell)
    (repair : Repair E (vs.length*vs.length) (m*outC vs.length f m u)
      (outL u) (outC vs.length f m u) ell) :
    ∃ H, H.length ≤ sparsity vs.length f m u ∧
      FaultSpanner phys input H f (outL u*(ell*outL u)) := by
  have hl := (positive (n := vs.length) (m := m) (f := f) hu).2
  exact Transfer.conditional phys input hv hn hm hu hs hf (Nat.mul_pos hpos hl)
    (weighted repair (simple_size hv inj) loopless)

end Traces

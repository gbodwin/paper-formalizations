import EpicFail.Legs

namespace EpicFail.Search
open EpicFail.Odd
variable {V : Type*} [DecidableEq V] {J : Edges V} {xs : List V}
  {x y z v : V} {l : List V} {t : ℕ}

abbrev Table (V : Type*) := List (V × List V)

def lookup (T : Table V) (x : V) :=
  (T.find? fun p => decide (p.1 = x)).map Prod.snd

def extend (J : Edges V) (T : Table V) (x : V) : Option (V × List V) :=
  match lookup T x with
  | some l => some (x,l)
  | none => (T.find? fun p => decide (s(x,p.1) ∈ J)).map fun p => (x,p.1::p.2)

/-- Reverse breadth-first layers, one table entry per reachable vertex. -/
def table (J : Edges V) (xs : List V) (v : V) : ℕ → Table V
  | 0 => [(v,[])]
  | i+1 => let T := table J xs v i
           xs.filterMap (extend J T)

def search (J : Edges V) (xs : List V) (u v : V) (t : ℕ) :=
  lookup (table J xs v (min t xs.length)) u

structure Path (J : Edges V) (x v : V) (l : List V) : Prop where
  inc : Within J x l
  finish : l.getLastD x = v
  simple : (x::l).Nodup

variable {T : Table V}
theorem lookup_some (h : lookup T x = some l) : (x,l) ∈ T := by
  unfold lookup at h
  obtain ⟨⟨z,b⟩,he,rfl⟩ := Option.map_eq_some_iff.mp h
  have ez : z = x := by simpa using List.find?_some he
  subst z
  exact List.mem_of_find?_eq_some he

theorem lookup_none (h : lookup T x = none) (hl : (x,l) ∈ T) : False := by
  unfold lookup at h
  exact List.find?_eq_none.mp (Option.map_eq_none_iff.mp h) _ hl (by simp)

def Seen (T : Table V) (x : V) := ∃ l, (x,l) ∈ T

theorem seen_lookup (hs : Seen T x) : ∃ l, lookup T x = some l := by
  cases h : lookup T x with
  | none => obtain ⟨l,hl⟩ := hs; exact (lookup_none h hl).elim
  | some l => exact ⟨l,rfl⟩

theorem persist (hx : x ∈ xs) (hs : Seen T x) : Seen (xs.filterMap (extend J T)) x := by
  obtain ⟨l,hl⟩ := seen_lookup hs
  exact ⟨l,List.mem_filterMap.mpr ⟨x,hx,by simp [extend,hl]⟩⟩

theorem advance (hx : x ∈ xs) (he : s(x,y) ∈ J) (hs : Seen T y) :
    Seen (xs.filterMap (extend J T)) x := by
  obtain ⟨l,hl⟩ := hs
  cases h : lookup T x with
  | some b => exact ⟨b,List.mem_filterMap.mpr ⟨x,hx,by simp [extend,h]⟩⟩
  | none =>
    cases g : T.find? (fun p => decide (s(x,p.1) ∈ J)) with
    | none => exact (List.find?_eq_none.mp g _ hl (by simpa using he)).elim
    | some p => exact ⟨p.1::p.2,List.mem_filterMap.mpr ⟨x,hx,by rw [extend,h]; simp only [g]; rfl⟩⟩

theorem invariant (full : ∀ x, x ∈ xs) (hl : (x,l) ∈ table J xs v t) :
    Path J x v l ∧ l.length ≤ t ∧ ∀ y ∈ l, Seen (table J xs v t) y := by
  induction t generalizing l x with
  | zero =>
    simp only [table,List.mem_singleton,Prod.mk.injEq] at hl
    obtain ⟨rfl,rfl⟩ := hl
    exact ⟨⟨by simp [Within,edges],rfl,by simp⟩,by simp,by simp⟩
  | succ t ih =>
    rw [table] at hl ⊢
    obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hl
    unfold extend at ha
    cases h : lookup (table J xs v t) a with
    | some b =>
      simp only [h,Option.some.injEq,Prod.mk.injEq] at ha
      obtain ⟨rfl,rfl⟩ := ha
      obtain ⟨p,len,seen⟩ := ih (lookup_some h)
      exact ⟨p,len.trans (Nat.le_succ _),fun y hy => persist (full _) (seen _ hy)⟩
    | none =>
      rw [h] at ha
      obtain ⟨⟨y,b⟩,g,eq⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have he : s(a,y) ∈ J := by simpa using List.find?_some g
      have hb := List.mem_of_find?_eq_some g
      obtain ⟨p,len,seen⟩ := ih hb
      have old : ∀ z ∈ y::b, Seen (table J xs v t) z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨b,hb⟩
        exact seen _ hz
      refine ⟨⟨?_,?_,List.nodup_cons.mpr ⟨?_,p.simple⟩⟩,Nat.succ_le_succ len,
        fun z hz => persist (full _) (old _ hz)⟩
      · intro e hm
        rw [edges,List.mem_cons] at hm
        exact hm.elim (fun eq => eq.symm ▸ he) (p.inc e)
      · rw [List.getLastD_cons,p.finish]
      · intro ha
        obtain ⟨_,hm⟩ := old _ ha
        exact lookup_none h hm

theorem complete (full : ∀ x, x ∈ xs) (p : Path J x v l) (len : l.length ≤ t) :
    Seen (table J xs v t) x := by
  induction t generalizing x l with
  | zero =>
    have hl := List.eq_nil_of_length_eq_zero (by omega : l.length = 0)
    subst l
    have eq : x = v := p.finish
    exact ⟨[],by simp [table,eq]⟩
  | succ t ih =>
    rw [table]
    cases l with
    | nil => exact persist (full _) (ih p (by simp))
    | cons y b =>
      have inc := p.inc
      have fin := p.finish
      rw [List.getLastD_cons] at fin
      exact advance (full _) (inc _ (List.mem_cons_self ..))
        (ih (l := b) ⟨fun e he => inc e (List.mem_cons_of_mem _ he),fin,
          (List.nodup_cons.mp p.simple).2⟩ (by simpa using len))

theorem sound (full : ∀ x, x ∈ xs) (hl : search J xs x v t = some l) :
    Path J x v l ∧ l.length ≤ t := by
  obtain ⟨p,len,_⟩ := invariant full (lookup_some hl)
  exact ⟨p,len.trans (min_le_left ..)⟩

theorem absent (full : ∀ x, x ∈ xs) (none : search J xs x v t = .none)
    (p : Path J x v l) (len : l.length ≤ t) : False := by
  have le : (x::l).length ≤ xs.length := by
    rw [← List.toFinset_card_of_nodup p.simple]
    exact (Finset.card_le_card (show (x::l).toFinset ⊆ xs.toFinset from
      fun a _ => List.mem_toFinset.mpr (full _))).trans (List.toFinset_card_le _)
  obtain ⟨_,h⟩ := complete full p (le_min len (by simp at le; omega) : l.length ≤ min t xs.length)
  exact lookup_none none h
end EpicFail.Search

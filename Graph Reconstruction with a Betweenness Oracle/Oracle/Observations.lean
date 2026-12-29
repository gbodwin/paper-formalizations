import Oracle.DistanceLower
namespace Oracle
open SimpleGraph Finset Classical
noncomputable section
variable {V A : Type} {G : SimpleGraph V} {r a b : V} {X : Finset V} {T : V → V → Prop}

/-- The observation after Definition 6, with the center fixed. -/
theorem Spanning.geodetic_arc (s : Star G r X) (g : Geodetic G) (t : Spanning G r X T) :
    T a b ↔ SPG G r X a b ∧ G.dist r a < G.dist r b := by
  constructor
  · intro h
    obtain ⟨u,v,e,l⟩ := t.arc h
    exact ⟨⟨u,v,e,by omega⟩,by omega⟩
  · rintro ⟨⟨u,v,e,_⟩,l⟩
    have n : b ≠ r := by intro eq; simp [eq] at l
    obtain ⟨z,h,_⟩ := t.total v n
    obtain ⟨w,_,f,d⟩ := t.arc h
    obtain ⟨c,k⟩ := (upward s u l).mp e
    have q := uniqueLevel g c ((upward s w (by omega : G.dist r z < G.dist r b)).mp f).1 (by omega)
    exact q.symm ▸ h

theorem geodetic_tree (s : Star G r X) (g : Geodetic G) :
    (∃! U, Spanning G r X U) ∧
      ∀ U, Spanning G r X U → ∀ a b, SPG G r X a b ↔ U a b ∨ U b a := by
  obtain ⟨U,t⟩ := build s
  constructor
  · refine ⟨U,t,fun R k => ?_⟩
    funext a b
    exact propext ((k.geodetic_arc s g).trans (t.geodetic_arc s g).symm)
  · intro R k a b
    rw [k.geodetic_arc s g,k.geodetic_arc s g]
    have flip : SPG G r X b a ↔ SPG G r X a b :=
      ⟨fun p => ⟨p.2.1,p.1,p.2.2.1.symm,p.2.2.2.symm⟩,
       fun p => ⟨p.2.1,p.1,p.2.2.1.symm,p.2.2.2.symm⟩⟩
    rw [flip,← and_or_left]
    exact ⟨fun h => ⟨h,lt_or_gt_of_ne h.2.2.2⟩,And.left⟩

/-- A distance reply explicitly records unreachable pairs as none. -/
def reply (G : SimpleGraph V) (a b : V) := if G.Reachable a b then some (G.dist a b) else none

def decode : Option ℕ → Option ℕ → Option ℕ → Prop
  | some i, some j, some l => i+j = l
  | _,_,_ => False

theorem simulate_bit (G : SimpleGraph V) (a m b : V) :
    decode (reply G a m) (reply G m b) (reply G a b) ↔ Bet G a m b := by
  by_cases x : G.Reachable a m
  · by_cases y : G.Reachable m b
    · simp [reply,decode,Bet,x,y,x.trans y]
    · simp [reply,decode,Bet,x,y]
  · simp [reply,decode,Bet,x]

inductive DistanceProgram (V A : Type) : ℕ → Type
  | ret {k : ℕ} (a : A) : DistanceProgram V A k
  | ask {k : ℕ} (a b : V) (f : Option ℕ → DistanceProgram V A k) : DistanceProgram V A (k+1)
  | draw {k : ℕ} (s : Finset V) (h : s.Nonempty)
      (f : V → DistanceProgram V A k) : DistanceProgram V A k

def DistanceProgram.E (G : SimpleGraph V) (u : A → ℚ) : {k : ℕ} → DistanceProgram V A k → ℚ
  | _,.ret x => u x
  | _,.ask a b f => (f (reply G a b)).E G u
  | _,.draw s _ f => (∑ x ∈ s, (f x).E G u) / s.card

def Program.simulate : {k : ℕ} → Program V A k → DistanceProgram V A (3*k)
  | _,.ret x => .ret x
  | _,.ask a m b t v =>
    .ask a m fun x => .ask m b fun y => .ask a b fun z =>
      if decode x y z then t.simulate else v.simulate
  | _,.draw s h f => .draw s h fun x => (f x).simulate

theorem Program.simulation {k : ℕ} (t : Program V A k) (G : SimpleGraph V) (u : A → ℚ) :
    t.simulate.E G u = t.E G u := by
  induction t with
  | ret => rfl
  | ask a m b t v h j =>
    simp only [simulate,DistanceProgram.E,Program.E,simulate_bit]
    split <;> assumption
  | draw s h f ih => simp only [simulate,DistanceProgram.E,Program.E,ih]

theorem distance_transfer {P : SimpleGraph V → Prop} {R : SimpleGraph V → A → Prop}
    {k : ℕ} {ε : ℚ} (q : Solves P R k ε) :
    ∃ t : DistanceProgram V A (3*k), ∀ H, P H → t.E H (fun a => bit (¬R H a)) ≤ ε := by
  obtain ⟨t,h⟩ := q
  exact ⟨t.simulate,fun H p => by rw [t.simulation]; exact h H p⟩

end
end Oracle

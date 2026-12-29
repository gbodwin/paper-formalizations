import GreedyShortcuts.ChainCoverFlowTransport

/-! The sparse sweep for a topologically indexed integral flow. Each
outgoing list is scanned once and every supported vertex is claimed once. -/
namespace GreedyShortcuts.ChainCoverFlow.Transport

open Finset DirectedPaths ChainUnion

variable {n k h : ℕ}

def weight (row : List (Fin n × ℕ)) : ℕ := (row.map Prod.snd).sum

def weightTo (row : List (Fin n × ℕ)) (v : Fin n) : ℕ :=
  (row.map (fun p => if p.1=v then p.2 else 0)).sum

theorem weight_eq_sum_weightTo (row : List (Fin n × ℕ)) :
    weight row = ∑ v : Fin n, weightTo row v := by
  induction row with
  | nil => simp [weight,weightTo]
  | cons q qs ih =>
    change q.2+weight qs=∑ v : Fin n, ((if q.1=v then q.2 else 0)+weightTo qs v)
    rw [Finset.sum_add_distrib,ih]
    simp

private theorem weightTo_zero {row : List (Fin n × ℕ)} {v : Fin n}
    (hn : ∀ q∈row, q.1≠v) : weightTo row v=0 := by
  induction row with
  | nil => rfl
  | cons q qs ih =>
    change (if q.1=v then q.2 else 0)+weightTo qs v=0
    rw [ite_eq_right (hn q List.mem_cons_self),ih (fun x hx => hn x (List.mem_cons_of_mem _ hx)),zero_add]

private theorem weightTo_pos_of_mem {row : List (Fin n × ℕ)} {v : Fin n} {q : ℕ}
    (hq : (v,q)∈row) (hp : 0<q) : 0<weightTo row v := by
  induction row with
  | nil => simp at hq
  | cons r rs ih =>
    rcases List.mem_cons.mp hq with he | hm
    · subst r
      simp [weightTo,hp]
    · exact (ih hm).trans_le (Nat.le_add_left _ _)

theorem weightTo_positive_iff (row : List (Fin n × ℕ)) (v : Fin n)
    (hpos : ∀ q∈row, 0<q.2) : 0<weightTo row v ↔ ∃ q, (v,q)∈row := by
  constructor
  · intro hp
    by_contra hn
    have hzero := weightTo_zero (row:=row) (v:=v) (by
      rintro ⟨w,q⟩ hm he
      change w=v at he
      subst w
      exact hn ⟨q,hm⟩)
    omega
  · rintro ⟨q,hq⟩
    exact weightTo_pos_of_mem hq (hpos _ hq)

private theorem weight_pos_of_mem {row : List (Fin n × ℕ)} {v : Fin n} {q : ℕ}
    (hq : (v,q)∈row) (hp : 0<q) : 0<weight row := by
  induction row with
  | nil => simp at hq
  | cons r rs ih =>
    rcases List.mem_cons.mp hq with he | hm
    · subst r
      simp [weight,hp]
    · exact (ih hm).trans_le (Nat.le_add_left _ _)

/-- Sparse positive arcs indexed by their original topological positions.
Only the source, sink and lists are computational inputs. -/
structure Plan (n k : ℕ) where
  source : Fin n
  sink : Fin n
  outgoing : Vector (List (Fin n × ℕ)) n
  distinct : source≠sink
  forward : ∀ (u : Fin n) (q : Fin n × ℕ), q∈outgoing[u.val] → u<q.1
  positive : ∀ (u : Fin n) (q : Fin n × ℕ), q∈outgoing[u.val] → 0<q.2
  balance : ∀ v : Fin n, weight outgoing[v.val]+(if v=sink then k else 0) =
    (∑ u : Fin n, weightTo outgoing[u.val] v)+(if v=source then k else 0)

namespace Plan

variable (P : Plan n k)

def edge (u v : Fin n) : Prop := ∃ q, (v,q) ∈ P.outgoing[u.val]

def supported (v : Fin n) : Prop := ∃ u, P.edge v u ∨ P.edge u v

private def supplies (v : Fin n) : ℕ := if v=P.source then k else 0

private def incoming (p : ℕ) (v : Fin n) : ℕ :=
  ∑ u : Fin n, if u.val<p then weightTo P.outgoing[u.val] v else 0

private theorem incoming_succ (p : Fin n) (v : Fin n) :
    P.incoming (p.val+1) v=P.incoming p.val v+weightTo P.outgoing[p.val] v := by
  unfold incoming
  have hone (u : Fin n) :
      (if u.val<p.val+1 then weightTo P.outgoing[u.val] v else 0) =
        (if u.val<p.val then weightTo P.outgoing[u.val] v else 0)+
        if u=p then weightTo P.outgoing[p.val] v else 0 := by
    by_cases he : u=p
    · subst u
      simp
    · have hne : u.val≠p.val := fun heq => he (Fin.ext heq)
      by_cases hlt : u.val<p.val
      · simp [he,hlt,Nat.lt_succ_of_lt hlt]
      · have hn : ¬u.val<p.val+1 := by omega
        simp [he,hlt,hn]
  simp only [hone,Finset.sum_add_distrib,Finset.sum_ite_eq',mem_univ,ite_true]

private theorem incoming_complete (v : Fin n) :
    P.incoming v.val v = ∑ u : Fin n, weightTo P.outgoing[u.val] v := by
  apply Finset.sum_congr rfl
  intro u _
  by_cases hlt : u.val<v.val
  · simp [hlt]
  · simp only [ite_eq_right hlt]
    symm
    apply weightTo_zero
    rintro ⟨w,q⟩ hmem he
    change w=v at he
    subst w
    exact hlt (P.forward u (v,q) hmem)

private theorem positive_arrival (v : Fin n) :
    0<P.supplies v+(∑ u : Fin n, weightTo P.outgoing[u.val] v) ↔ P.supported v := by
  classical
  constructor
  · intro hp
    by_contra hn
    have ho : P.outgoing[v.val]=[] := by
      cases he : P.outgoing[v.val] with
      | nil => rfl
      | cons q qs =>
        exact False.elim (hn ⟨q.1,Or.inl ⟨q.2,he ▸ List.mem_cons_self⟩⟩)
    have hi (u : Fin n) : weightTo P.outgoing[u.val] v=0 := by
      apply weightTo_zero
      rintro ⟨w,q⟩ hmem he
      change w=v at he
      subst w
      exact hn ⟨u,Or.inr ⟨q,hmem⟩⟩
    simp only [hi,Finset.sum_const_zero,add_zero] at hp
    have hb := P.balance v
    simp only [ho,weight,List.map_nil,List.sum_nil,hi,Finset.sum_const_zero,zero_add] at hb
    by_cases hs : v=P.source
    · have ht : v≠P.sink := hs.trans_ne P.distinct
      simp only [ite_eq_right ht,ite_eq_left hs] at hb
      simp [supplies,hs,← hb] at hp
    · simp [supplies,hs] at hp
  · rintro ⟨u,⟨q,hq⟩ | ⟨q,hq⟩⟩
    · have hw := weight_pos_of_mem hq (P.positive v (u,q) hq)
      have hb := P.balance v
      unfold supplies
      omega
    · have hw := weightTo_pos_of_mem hq (P.positive u (v,q) hq)
      exact hw.trans_le ((Finset.single_le_sum (f := fun x => weightTo P.outgoing[x.val] v)
        (fun _ _ => Nat.zero_le _) (mem_univ u)).trans (Nat.le_add_left _ _))

end Plan

def scatter (u : Fin n) (s : State n k h) (row : List (Fin n × ℕ)) : Option (State n k h) :=
  match row with
  | [] => some s
  | (v,q)::rest =>
    if hq : q≤(s.atVertex u).mass then
      scatter u (s.move u v q (hq.trans (Buckets.Slots.mass_eq_card _).le)) rest
    else none

/-- The successful scatter visits one mass scan and one counted move
per outgoing row. The final list test is charged separately. -/
def scatterCounted (u : Fin n) (s : State n k h) (row : List (Fin n × ℕ)) :
    Option (State n k h × ℕ) :=
  match row with
  | [] => some (s,1)
  | (v,q)::rest =>
    if hq : q≤(s.atVertex u).mass then
      let move := s.moveCounted u v q (hq.trans (Buckets.Slots.mass_eq_card _).le)
      (scatterCounted u move.1 rest).map (fun last => (last.1,last.2+move.2+(h+2)+3))
    else none

theorem scatterCounted_spec (u : Fin n) (s : State n k h) (row : List (Fin n × ℕ)) :
    (scatterCounted u s row).map Prod.fst = scatter u s row ∧
    ∀ t visits, scatterCounted u s row = some (t,visits) →
      visits ≤ 1+(5*h+20)*row.length := by
  induction row generalizing s with
  | nil =>
    simp [scatterCounted,scatter]
  | cons entry rest ih =>
    obtain ⟨v,q⟩ := entry
    by_cases hq : q≤(s.atVertex u).mass
    · let hp := hq.trans (Buckets.Slots.mass_eq_card _).le
      let move := s.moveCounted u v q hp
      obtain ⟨he,hw⟩ := s.moveCounted_spec u v q hp
      obtain ⟨hpure,hcount⟩ := ih move.1
      rw [scatterCounted,scatter,dite_eq_left hq,dite_eq_left hq]
      constructor
      · rw [Option.map_map,← he]
        exact hpure
      · intro t visits hresult
        obtain ⟨⟨old,work⟩,hstep,heq⟩ := Option.map_eq_some_iff.mp hresult
        have hrest := hcount old work hstep
        have hvisits : work+move.2+(h+2)+3 = visits := congrArg Prod.snd heq
        rw [List.length_cons,Nat.mul_succ]
        change move.2 ≤ 4*h+15 at hw
        omega
    · rw [scatterCounted,scatter,dite_eq_right hq,dite_eq_right hq]
      simp

structure ScatterResult (R : Fin n → Fin n → Prop) (u : Fin n) (s t : State n k h)
    (row : List (Fin n × ℕ)) : Prop where
  correct : t.Correct R
  histories : ∀ i, t.history i=s.history i
  source_mass : (t.atVertex u).contents.card+weight row=(s.atVertex u).contents.card
  other_mass : ∀ w, w≠u → (t.atVertex w).contents.card=(s.atVertex w).contents.card+weightTo row w

theorem scatter_spec {R : Fin n → Fin n → Prop} (u : Fin n) (s : State n k h) (row : List (Fin n × ℕ))
    (hs : s.Correct R) (hcap : k<2^(h+1)) (hedge : ∀ q∈row, u≠q.1 ∧ R u q.1)
    (hvol : weight row≤(s.atVertex u).contents.card) :
    ∃ t, scatter u s row=some t ∧ ScatterResult R u s t row := by
  induction row generalizing s with
  | nil => exact ⟨s,rfl,⟨hs,fun _ => rfl,by simp [weight],fun _ _ => by simp [weightTo]⟩⟩
  | cons a rest ih =>
    obtain ⟨v,q⟩ := a
    obtain ⟨hne,huv⟩ := hedge (v,q) List.mem_cons_self
    have hsum : q+weight rest≤(s.atVertex u).contents.card := hvol
    have hq : q≤(s.atVertex u).contents.card := by omega
    let m := s.move u v q hq
    have hm : m.Correct R := hs.move hne huv hcap q hq
    have hsource : (m.atVertex u).contents.card=(s.atVertex u).contents.card-q := s.move_mass_source hne q hq
    have hrest : weight rest≤(m.atVertex u).contents.card := by omega
    obtain ⟨t,ht,htspec⟩ := ih m hm (fun z hz => hedge z (List.mem_cons_of_mem _ hz)) hrest
    refine ⟨t,?_,⟨htspec.correct,htspec.histories,?_,?_⟩⟩
    · unfold scatter
      simpa only [Buckets.Slots.mass_eq_card,dite_eq_left hq,m] using ht
    · have hz := htspec.source_mass
      change (t.atVertex u).contents.card+(q+weight rest)=(s.atVertex u).contents.card
      omega
    · intro w hwu
      rw [htspec.other_mass w hwu]
      by_cases hwv : w=v
      · subst w
        have hh := hs.move_mass_target hne hcap q hq
        change (m.atVertex v).contents.card=(s.atVertex v).contents.card+q at hh
        simp [weightTo,hh,Nat.add_assoc]
      · have hh : m.atVertex w=s.atVertex w := by simp [m,s.move_at hne q hq,hwu,hwv]
        simp [weightTo,hh,Ne.symm hwv]

/-- Run the first `p` positions of the supplied topological order. -/
def sweepPrefix (source : Fin n) (outgoing : Vector (List (Fin n × ℕ)) n) (h : ℕ) :
    (p : ℕ) → p≤n → Option (State n k h)
  | 0,_ => some (State.initial source)
  | p+1,hp => do
    let state ← sweepPrefix source outgoing h p (Nat.le_of_succ_le hp)
    let v : Fin n := ⟨p, Nat.lt_of_succ_le hp⟩
    scatter v (state.claim v) outgoing[v.val]

def sweep (k : ℕ) (source : Fin n) (outgoing : Vector (List (Fin n × ℕ)) n) :
    Option (Vector (List (Fin n)) k) :=
  (sweepPrefix source outgoing k.log2 n le_rfl).map fun s => Vector.ofFn (fun i => (s.history i).reverse)

private def sweepVertex (outgoing : Vector (List (Fin n × ℕ)) n) (state : State n k h) (v : Fin n) :=
  scatter v (state.claim v) outgoing[v.val]

private theorem sweepPrefix_eq_fold (source : Fin n) (outgoing : Vector (List (Fin n × ℕ)) n)
    (h p : ℕ) (hp : p≤n) : sweepPrefix (k:=k) source outgoing h p hp =
      ((List.finRange n).take p).foldlM (sweepVertex outgoing) (State.initial source) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hpos : p < (List.finRange n).length := by simpa using hp
    have hv : (List.finRange n)[p] = (⟨p,Nat.lt_of_succ_le hp⟩ : Fin n) := by
      apply Fin.ext
      simp
    rw [List.take_succ_eq_append_getElem hpos,List.foldlM_append,hv,← ih (Nat.le_of_succ_le hp)]
    simp [sweepPrefix,sweepVertex]

/-- The executable iterator keeps only the current state in the sweep. -/
def sweepLinear (k : ℕ) (source : Fin n) (outgoing : Vector (List (Fin n × ℕ)) n) :
    Option (Vector (List (Fin n)) k) :=
  ((List.finRange n).foldlM (sweepVertex outgoing) (State.initial (h:=k.log2) source)).map
    fun s => Vector.ofFn (fun i => (s.history i).reverse)

theorem sweepLinear_eq_sweep (k : ℕ) (source : Fin n) (outgoing : Vector (List (Fin n × ℕ)) n) :
    sweepLinear k source outgoing=sweep k source outgoing := by
  unfold sweepLinear sweep
  rw [sweepPrefix_eq_fold]
  rw [List.take_of_length_le (by simp)]

/-- Count the main loop of the executable sweep. The vertex-local
charge includes the row lookup and the loop dispatch. -/
def sweepMainCounted (outgoing : Vector (List (Fin n × ℕ)) n) (state : State n k h)
    (vertices : List (Fin n)) : Option (State n k h × ℕ) :=
  match vertices with
  | [] => some (state,1)
  | v::rest =>
    let claim := state.claimCounted v
    (scatterCounted v claim.1 outgoing[v.val]).bind fun moved =>
      (sweepMainCounted outgoing moved.1 rest).map fun final =>
        (final.1,final.2+moved.2+claim.2+3)

theorem sweepMainCounted_spec (outgoing : Vector (List (Fin n × ℕ)) n) (state : State n k h)
    (vertices : List (Fin n)) :
    (sweepMainCounted outgoing state vertices).map Prod.fst =
        vertices.foldlM (sweepVertex outgoing) state ∧
    ∀ t visits, sweepMainCounted outgoing state vertices = some (t,visits) →
      visits ≤ 1+(h+12)*vertices.length+
        (5*h+20)*(vertices.map fun v => outgoing[v.val].length).sum := by
  induction vertices generalizing state with
  | nil => simp [sweepMainCounted]
  | cons v rest ih =>
    let claim := state.claimCounted v
    obtain ⟨he,hw⟩ := state.claimCounted_spec v
    obtain ⟨hsc,hscWork⟩ := scatterCounted_spec v claim.1 outgoing[v.val]
    change claim.1 = state.claim v at he
    change claim.2 = h+8 at hw
    rw [sweepMainCounted]
    constructor
    · rw [List.foldlM_cons,sweepVertex,← he,← hsc,Option.map_bind]
      rw [Option.bind_apply,Option.bind_map]
      apply Option.bind_congr
      intro moved _
      dsimp only [Function.comp_apply]
      rw [Option.map_map]
      exact (ih moved.1).1
    · intro t visits hresult
      obtain ⟨⟨moved,moveWork⟩,hs,hm⟩ := Option.bind_eq_some_iff.mp hresult
      have hb := hscWork moved moveWork hs
      obtain ⟨⟨final,restWork⟩,hr,heq⟩ := Option.map_eq_some_iff.mp hm
      have hh := (ih moved).2 final restWork hr
      have hvisits : restWork+moveWork+claim.2+3 = visits := congrArg Prod.snd heq
      rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons,Nat.mul_add]
      omega

/-- The counted main loop uses the same reversed histories as the
executable sweep. Its workload includes input rows actually scanned. -/
def sweepLinearCounted (k : ℕ) (source : Fin n) (outgoing : Vector (List (Fin n × ℕ)) n) :
    Option (Vector (List (Fin n)) k × ℕ) :=
  (sweepMainCounted outgoing (State.initial (h:=k.log2) source) (List.finRange n)).map
    fun s => (Vector.ofFn (fun i => (s.1.history i).reverse),s.2)

theorem sweepLinearCounted_spec (k : ℕ) (source : Fin n) (outgoing : Vector (List (Fin n × ℕ)) n) :
    (sweepLinearCounted k source outgoing).map Prod.fst = sweepLinear k source outgoing ∧
    ∀ out visits, sweepLinearCounted k source outgoing = some (out,visits) →
      visits ≤ 1+(k.log2+12)*n+
        (5*k.log2+20)*(∑ v : Fin n, outgoing[v.val].length) := by
  obtain ⟨he,hw⟩ := sweepMainCounted_spec outgoing (State.initial (k:=k) (h:=k.log2) source)
    (List.finRange n)
  unfold sweepLinearCounted sweepLinear
  rw [← he]
  cases hs : sweepMainCounted outgoing (State.initial (k:=k) (h:=k.log2) source)
      (List.finRange n) with
  | none => simp
  | some result =>
    obtain ⟨t,w⟩ := result
    have h := hw t w hs
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq]
    refine ⟨trivial,?_⟩
    rintro _ _ ⟨rfl,rfl⟩
    simpa only [List.length_finRange,← List.sum_toFinset _ (List.nodup_finRange _),
      List.toFinset_finRange] using h

namespace Plan

variable (P : Plan n k)

def executePrefix (h p : ℕ) (hp : p≤n) : Option (State n k h) := sweepPrefix P.source P.outgoing h p hp

structure Invariant (p : ℕ) (s : State n k h) : Prop where
  correct : s.Correct P.edge
  earlier : ∀ i v, v∈s.history i → v.val<p
  covered : ∀ v : Fin n, v.val<p → ((∃ i, v∈s.history i) ↔ P.supported v)
  mass : ∀ v : Fin n, p≤v.val → (s.atVertex v).contents.card=P.supplies v+P.incoming p v

theorem invariant_start {s : State n k h} (hCorrect : s.Correct P.edge)
    (hEmpty : ∀ i, s.history i = [])
    (hMass : ∀ v : Fin n, (s.atVertex v).contents.card = if v=P.source then k else 0) :
    P.Invariant 0 s := by
  refine ⟨hCorrect,?_,?_,?_⟩
  · intro i v hv
    simp [hEmpty i] at hv
  · intro v hv
    omega
  · intro v _
    simpa [supplies,incoming] using hMass v

theorem Invariant.current {s : State n k h} {v : Fin n} (hinv : P.Invariant v.val s) :
    (∀ i, v∉s.history i) ∧ weight P.outgoing[v.val] ≤ (s.atVertex v).contents.card ∧
      (0 < (s.atVertex v).contents.card ↔ P.supported v) := by
  have hMass := hinv.mass v le_rfl
  rw [P.incoming_complete] at hMass
  have hBalance := P.balance v
  exact ⟨fun i hm => (Nat.lt_irrefl v.val) (hinv.earlier i v hm),by unfold supplies at hMass; omega,
    by rw [hMass,P.positive_arrival]⟩

theorem Invariant.advance {s claimed t : State n k h} {v : Fin n}
    (hinv : P.Invariant v.val s) (hClaim : State.ClaimResult P.edge v s claimed)
    (hScatter : ScatterResult P.edge v claimed t P.outgoing[v.val]) :
    P.Invariant (v.val+1) t := by
  refine ⟨hScatter.correct,?_,?_,?_⟩
  · intro i w hw
    rw [hScatter.histories] at hw
    by_cases he : w=v
    · subst w
      exact Nat.lt_succ_self _
    · exact (hinv.earlier i w ((hClaim.others i w he).mp hw)).trans (Nat.lt_succ_self _)
  · intro w hw
    simp only [hScatter.histories]
    by_cases he : w=v
    · subst w
      exact hClaim.recorded.trans (hinv.current P).2.2
    · have hlt : w.val<v.val := by
        have hn : w.val≠v.val := fun heq => he (Fin.ext heq)
        omega
      simpa only [hClaim.others _ w he] using hinv.covered w hlt
  · intro w hw
    have hne : w≠v := fun he => by subst w; exact (Nat.not_succ_le_self _) hw
    rw [hScatter.other_mass w hne,hClaim.buckets,hinv.mass w (by omega),add_assoc]
    exact congrArg _ (P.incoming_succ v w).symm

theorem executePrefix_spec {p : ℕ} (hp : p≤n) (hcap : k<2^(h+1)) :
    ∃ s : State n k h, P.executePrefix h p hp=some s ∧ P.Invariant p s := by
  induction p with
  | zero =>
    refine ⟨State.initial P.source,rfl,P.invariant_start (State.initial_correct P.edge _ hcap)
      (fun i => State.initial_history _ i) ?_⟩
    intro v
    by_cases he : v=P.source <;> simp [he,hcap]
  | succ p ih =>
    obtain ⟨s,hs,hinv⟩ := ih (Nat.le_of_succ_le hp)
    let v : Fin n := ⟨p,Nat.lt_of_succ_le hp⟩
    let claimed := s.claim v
    obtain ⟨hfresh,hReady,_⟩ := hinv.current P (v := v)
    have hvol : weight P.outgoing[v.val]≤(claimed.atVertex v).contents.card := by
      simpa only [claimed,State.claim_at] using hReady
    have hedges (q : Fin n × ℕ) (hq : q∈P.outgoing[v.val]) : v≠q.1 ∧ P.edge v q.1 :=
      ⟨ne_of_lt (P.forward v q hq),q.2,by cases q; exact hq⟩
    obtain ⟨t,ht,hout⟩ := scatter_spec v claimed P.outgoing[v.val]
      (hinv.correct.claim v hfresh) hcap hedges hvol
    refine ⟨t,?_,hinv.advance P (hinv.correct.claimResult v hfresh) hout⟩
    change (P.executePrefix h p (Nat.le_of_succ_le hp) >>= fun s => scatter v (s.claim v) P.outgoing[v.val])=some t
    rw [hs]
    exact ht

/-- Correctness of the actual ordered lists returned by the sparse sweep. -/
structure Output (out : Vector (List (Fin n)) k) : Prop where
  chains : ∀ i : Fin k, out[i.val].Pairwise (fun u v => u≠v ∧ Reachable P.edge u v)
  disjoint : ∀ (i j : Fin k), i≠j → ∀ v, v∈out[i.val] → v∈out[j.val] → False
  covered : ∀ v, (∃ i : Fin k, v∈out[i.val]) ↔ P.supported v

/-- Across all histories, the reversal and mark decoding scan at most
one list entry for each packed vertex. -/
theorem output_sum_length_le {out : Vector (List (Fin n)) k} (ho : P.Output out) :
    (∑ i : Fin k, out[i.val].length) ≤ n := by
  let vertices (i : Fin k) := out[i.val].toFinset
  have hcard (i : Fin k) : (vertices i).card = out[i.val].length :=
    List.toFinset_card_of_nodup ((ho.chains i).imp (fun h => h.1))
  have hdis : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint vertices := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    exact ho.disjoint i j hij v (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
  simp only [← hcard,← Finset.card_biUnion hdis]
  simpa only [Fintype.card_fin] using
    Finset.card_le_univ ((Finset.univ : Finset (Fin k)).biUnion vertices)

theorem output_of_final_invariant {s : State n k h} (hinv : P.Invariant n s) :
    P.Output (Vector.ofFn fun (i : Fin k) => (s.history i).reverse) := by
  let out : Vector (List (Fin n)) k := Vector.ofFn (fun i => (s.history i).reverse)
  have ho (i : Fin k) : out[i.val]=(s.history i).reverse := by simp [out]
  change P.Output out
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [ho,List.pairwise_reverse]
    exact (hinv.correct.reverseChains i).imp (fun h => ⟨h.1.symm,h.2⟩)
  · intro i j hne v hi hj
    exact hinv.correct.disjoint i j hne v (by simpa only [ho,List.mem_reverse] using hi)
      (by simpa only [ho,List.mem_reverse] using hj)
  · intro v
    simpa only [ho,List.mem_reverse] using hinv.covered v v.isLt

theorem sweep_spec : ∃ out : Vector (List (Fin n)) k, sweep k P.source P.outgoing=some out ∧ P.Output out := by
  obtain ⟨s,hs,hinv⟩ := P.executePrefix_spec (h:=k.log2) le_rfl Nat.lt_log2_self
  refine ⟨Vector.ofFn (fun i => (s.history i).reverse),?_,P.output_of_final_invariant hinv⟩
  change (P.executePrefix k.log2 n le_rfl).map _=some _
  rw [hs]
  rfl

theorem sweepLinear_spec :
    ∃ out : Vector (List (Fin n)) k, sweepLinear k P.source P.outgoing=some out ∧ P.Output out := by
  rw [sweepLinear_eq_sweep]
  exact P.sweep_spec

end Plan

end GreedyShortcuts.ChainCoverFlow.Transport

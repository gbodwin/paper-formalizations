prelude
import Color
/-! Deterministic integral routing by successive common choices.
The only structural hypotheses concern ports and endpoints, never traffic. -/
namespace Fabric
open JointCover
variable {E A V X Y : Type}

theorem mapMass (l : List X) (g : X → Y) (w : Y → Nat) :
    mass (l.map g) w = mass l (fun x => w (g x)) := by
  simp [mass, Function.comp_def]

theorem appMass (l r : List X) (w : X → Nat) :
    mass (l ++ r) w = mass l w + mass r w := by
  simp only [mass, List.map_append, List.sum_append]

theorem oneHit [DecidableEq X] {l : List X} (hn : l.Nodup) (x : X) :
    mass l (hit x) ≤ 1 := by
  apply one_owner hn (j := x)
  · intro i _
    unfold hit; split <;> decide
  · intro i _ hi
    simp [hit, Ne.symm hi]

theorem small_choice {colors : List X} {w : X → Nat} {T : Nat}
    (h : mass colors w < colors.length * T) : ∃ i ∈ colors, w i < T := by
  apply Classical.byContradiction
  intro no
  have lower : mass colors (fun _ => T) ≤ mass colors w :=
    mono (fun i hi => Nat.le_of_not_gt (fun hi' => no ⟨i,hi,hi'⟩))
  rw [mconst] at lower
  exact Nat.not_le_of_lt h lower

structure Packet (E V A : Type) where
  tag : E
  x : V
  y : V
  left : List A
  right : List A

abbrev Batch (E V A : Type) := List (Packet E V A)

def Valid (phys : E → V × V) (virt : A → V × V) (links : List A)
    (rel : V → V → Prop) (s : Nat) (p : Packet E V A) : Prop :=
  rel p.x p.y ∧ Connects virt links s ((phys p.tag).1,p.x) p.left ∧
    Connects virt links s ((phys p.tag).2,p.y) p.right

def traffic [DecidableEq V] (v : V) (p : Packet E V A) :=
  hit v p.x + hit v p.y

def volume [DecidableEq A] (a : A) (p : Packet E V A) :=
  mass p.left (hit a) + mass p.right (hit a)

/-- A layer lets both ends of each packet choose the same color.
Every list of choices for a source is duplicate-free. -/
structure Stage [DecidableEq V] (virt : A → V × V) (links : List A)
    (rel next : V → V → Prop) (b : Nat) where
  colors : List Nat
  port : V → Nat → A
  edges : List A
  size : colors.length = b
  subset : ∀ a ∈ edges, a ∈ links
  distinct : ∀ v, (colors.map (port v)).Nodup
  palette : colors = List.range b
  inject : ∀ v i j, port v i = port v j → i = j
  source : ∀ v i, (virt (port v i)).1 = v
  endpoints : ∀ x y, rel x y → ∀ i ∈ colors,
    port x i ∈ edges ∧ port y i ∈ edges ∧
      next (virt (port x i)).2 (virt (port y i)).2
  incoming : ∀ v, mass edges (fun a => hit v (virt a).2) ≤ b

variable [DecidableEq V] {virt : A → V × V} {links : List A} {rel next : V → V → Prop}
    {b u s : Nat} {phys : E → V × V}

def advance (st : Stage virt links rel next b) (p : Packet E V A) (i : Nat) : Packet E V A :=
  ⟨p.tag, (virt (st.port p.x i)).2, (virt (st.port p.y i)).2,
   p.left ++ [st.port p.x i], p.right ++ [st.port p.y i]⟩

omit [DecidableEq V] in
theorem extend {v x : V} {w : List A} {a : A}
    (hw : Connects virt links s (v,x) w)
    (ha : a ∈ links) (hx : (virt a).1 = x) :
    Connects virt links (s+1) (v,(virt a).2) (w ++ [a]) := by
  refine ⟨.join hw.1 (by rw [← hx]; exact .step a), ?_, ?_⟩
  · simpa using Nat.add_le_add_right hw.2.1 1
  · intro e he
    rcases List.mem_append.mp he with h|h
    · exact hw.2.2 e h
    · simpa [List.mem_singleton.mp h] using ha

theorem advanced (st : Stage virt links rel next b) {p : Packet E V A} {i : Nat}
    (hp : Valid phys virt links rel s p) (hi : i ∈ st.colors) :
    Valid phys virt links next (s+1) (advance st p i) := by
  obtain ⟨hx,hy,hn⟩ := st.endpoints _ _ hp.1 i hi
  exact ⟨hn, extend hp.2.1 (st.subset _ hx) (st.source _ _),
    extend hp.2.2 (st.subset _ hy) (st.source _ _)⟩


variable [DecidableEq A]


def side (s : Bool) (p : Packet E V A) := if s then p.y else p.x

def Balanced [DecidableEq V] (ps : Batch E V A) (b : Nat) : Prop :=
  ∀ s v, mass ps (fun p => hit v (side s p)) ≤ b

theorem balanced_round (st : Stage virt links rel next b) (ps : Batch E V A)
    (hv : ∀ p ∈ ps, Valid phys virt links rel s p)
    (hl : Balanced ps b) :
    ∃ qs : Batch E V A, qs.map Packet.tag = ps.map Packet.tag ∧
      (∀ q ∈ qs, Valid phys virt links next (s+1) q) ∧ Balanced qs b ∧
      ∀ a, mass qs (volume a) ≤ mass ps (volume a) + 2 := by
  obtain ⟨jobs,hjs,hp,hb⟩ := Palette.color side ps hl
  let wire := fun r (a : Packet E V A × Nat) => st.port (side r a.1) a.2
  let send := fun a : Packet E V A × Nat => advance st a.1 a.2
  have valid (a) (ha : a ∈ jobs) : Valid phys virt links rel s a.1 :=
    hv _ (hjs ▸ List.mem_map_of_mem (f := Prod.fst) ha)
  have mem (a) (ha : a ∈ jobs) : a.2 ∈ st.colors := by
    rw [st.palette]; exact List.mem_range.mpr (hb _ ha)
  have uniq (r) : (jobs.map (wire r)).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ (hp r)
    intro a z hn he
    change st.port (side r a.1) a.2 = st.port (side r z.1) z.2 at he
    have h := congrArg (fun e => (virt e).1) he
    simp only [st.source] at h
    rw [h] at he
    exact hn h (st.inject _ _ _ he)
  refine ⟨jobs.map send,?_,?_,?_,?_⟩
  · rw [← hjs]; simp [send,advance,Function.comp_def]
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact advanced st (valid a ha) (mem a ha)
  · intro r v
    have sub : ∀ a ∈ jobs.map (wire r), a ∈ st.edges := by
      intro a ha
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      obtain ⟨hx,hy,_⟩ := st.endpoints _ _ (valid z hz).1 _ (mem z hz)
      cases r
      · exact hx
      · exact hy
    have h := charge sub (oneHit (uniq r)) (fun a => hit v (virt a).2)
    rw [Nat.mul_one,mapMass] at h
    rw [mapMass]
    cases r <;> exact Nat.le_trans h (st.incoming _)
  · intro a
    have hx := oneHit (uniq false) a
    have hy := oneHit (uniq true) a
    rw [mapMass] at hx hy
    rw [mapMass,← hjs,mapMass]
    have he : mass jobs (fun z => volume a (send z)) =
        mass jobs (fun z => volume a z.1) +
          (mass jobs (fun z => hit a (wire false z)) + mass jobs (fun z => hit a (wire true z))) := by
      rw [← mplus,← mplus]
      have aux (z : Packet E V A × Nat) : volume a (send z) =
          volume a z.1 + (hit a (wire false z) + hit a (wire true z)) := by
        simp [volume,send,advance,appMass,wire,side]
        omega
      exact congrArg (mass jobs) (funext aux)
    rw [he]
    omega

/-- Synchronizing a pair after h rounds is a property of port endpoints only. -/
inductive Network (virt : A → V × V) (links : List A) (b : Nat) :
    (V → V → Prop) → Nat → Prop
  | done {rel : V → V → Prop} (eq : ∀ x y, rel x y → x = y) : Network virt links b rel 0
  | more {rel next : V → V → Prop} {t : Nat} (st : Stage virt links rel next b)
      (tail : Network virt links b next t) : Network virt links b rel (t+1)

def finish (p : Packet E V A) : E × List A := (p.tag,p.left ++ p.right)

omit [DecidableEq V] [DecidableEq A] in
theorem completed {p : Packet E V A}
    (hv : Valid phys virt links rel s p) (h : p.x = p.y) :
    Connects virt links (2*s) (phys p.tag) (finish p).2 := by
  obtain ⟨_,⟨ht,hl,hs⟩,⟨ht',hl',hs'⟩⟩ := hv
  change Trail virt (phys p.tag).1 p.x p.left at ht
  rw [h] at ht
  refine ⟨.join ht (.flip ht'), ?_, ?_⟩
  · simp only [finish, List.length_append]; omega
  · intro a ha
    exact (List.mem_append.mp ha).elim (hs a) (hs' a)

variable {t : Nat}
theorem route_network (net : Network virt links b rel t) (ps : Batch E V A)
    (hv : ∀ p ∈ ps, Valid phys virt links rel s p)
    (hl : Balanced ps b) :
    ∃ plan : Plan E A, plan.map Prod.fst = ps.map Packet.tag ∧
      (∀ j ∈ plan, Connects virt links (2*(s+t)) (phys j.1) j.2) ∧
      (∀ a, mass (used plan) (hit a) ≤ mass ps (volume a) + 2*t) := by
  induction net generalizing ps s with
  | done eq =>
    refine ⟨ps.map finish, ?_, ?_, ?_⟩
    · simp [finish,Function.comp_def]
    · intro j hj
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
      exact completed (hv p hp) (eq _ _ (hv p hp).1)
    · intro a
      unfold used
      rw [mjoin,mapMass]
      simp only [finish,appMass]
      simp; exact Nat.le_refl _
  | @more rel next t st _ ih =>
    obtain ⟨qs,htags,hv',hl',hc⟩ := balanced_round st ps hv hl
    obtain ⟨plan,ht,hp,hc'⟩ := ih qs hv' hl'
    refine ⟨plan, ht.trans htags, ?_, ?_⟩
    · rw [show s+(t+1) = s+1+t by omega]; exact hp
    · intro a
      have h := hc' a
      have h' := hc a
      omega

def start (phys : E → V × V) (e : E) : Packet E V A :=
  ⟨e,(phys e).1,(phys e).2,[],[]⟩

theorem to_router [DecidableEq E] {S : V → Bool} (net : Network virt links b rel t)
    (hrel : ∀ x y, S x = true → S y = true → rel x y) :
    Router phys virt S links b (2*t) (2*t) := by
  intro D hsup hcap
  let ps : Batch E V A := D.map (start phys)
  have hv : ∀ p ∈ ps, Valid phys virt links rel 0 p := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    have hin := Bool.and_eq_true_iff.mp (hsup e he)
    exact ⟨hrel _ _ hin.1 hin.2, ⟨.stay _, Nat.le_refl _, by simp [start]⟩,
      ⟨.stay _, Nat.le_refl _, by simp [start]⟩⟩
  have hl : Balanced ps b := by
    intro r v
    unfold ps
    rw [mapMass]
    apply Nat.le_trans _ (hcap v)
    apply mono
    intro e _
    cases r <;> by_cases hx : (phys e).1 = v <;> by_cases hy : (phys e).2 = v <;>
      simp [side,start,hit,incident,hx,hy]
  obtain ⟨plan,ht,hp,hc⟩ := route_network net ps hv hl
  refine ⟨plan, ?_, ?_, ?_⟩
  · simpa using hp
  · intro e
    have h : plan.map Prod.fst = D := by simpa [ps, start, Function.comp_def] using ht
    have hi := congrArg (fun es => mass es (hit e)) h
    simp only [mapMass] at hi
    exact Nat.le_of_eq hi.symm
  · intro a
    have h := hc a
    have hz : mass ps (volume a) = 0 := by
      unfold ps
      rw [mapMass]
      simp only [volume,start,mnil,Nat.zero_add,mconst,Nat.mul_zero]
    simpa only [hz,Nat.zero_add] using h
end Fabric

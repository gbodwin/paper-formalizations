prelude
import Rational37
namespace Twin
open JointCover Host Fabric Flow36
variable {V E A : Type} [DecidableEq V] [DecidableEq E] {phys : E → V × V}
  {G : List E} {x y : V} {L n : Nat} {p : Word E} {T : Table V (Edge E)}

omit [DecidableEq E] in
theorem continuing {f out : V → Nat}
    (hb : Balance (endpoint phys) (keys G) out T f) (v : V) :
    Suffix (endpoint phys) (keys G) v out T f 0 := by
  induction T generalizing f with
  | nil => exact ⟨rfl,hb⟩
  | cons r T ih =>
    rw [Balance] at hb
    rw [Suffix]
    have hz : launch v f r = 0 := by rw [launch,hb.1,Nat.sub_self]
    simp only [hz]
    refine ⟨Nat.le_refl _,?_,hb.2.1,ih hb.2.2⟩
    rw [hb.1]
    funext i;simp [Plus,Flow36.delta]

omit [DecidableEq E] in
theorem initial (hl : 0 < T.length)
    (hb : Balance (endpoint phys) (keys G) (delta y n) T (delta x n)) :
    Suffix (endpoint phys) (keys G) x (delta y n) T (fun _ => 0) n := by
  cases T with
  | nil => contradiction
  | cons r T =>
    rw [Balance] at hb
    rw [Suffix]
    have hz : launch x (fun _ => 0) r = n := by simp [launch,hb.1,Flow36.delta,hit]
    simp only [hz,Nat.sub_self]
    refine ⟨Nat.le_refl _,?_,hb.2.1,continuing hb.2.2 _⟩
    rw [hb.1]
    funext i;simp [Plus]

def physical (phys : E → V × V) (b : Edge E) : Arc V (Edge E) :=
  ⟨(endpoint phys b).1,(endpoint phys b).2,some b⟩

omit [DecidableEq V] [DecidableEq E] in
theorem mapped (hw : Walk phys G x y p) :
    Chain (endpoint phys) (keys G) x y (p.map (physical phys)) := by
  induction hw with
  | nil => exact .nil _
  | @step b p y he _ ih =>
    exact .cons (a := physical phys b) ⟨mem_keys.mpr he,.inl rfl⟩ ih

def records (phys : E → V × V) (y : V) (L : Nat) (Q : Bag E) :=
  stack y L (Q.map (fun z => (z.1,z.2.map (physical phys))))

theorem fromZip {X : Type} {l r : List (List X)} {w : List X}
    (h : w ∈ List.zipWith (· ++ ·) l r) :
    ∃ u ∈ l, ∃ v ∈ r, u ++ v = w := by
  induction l generalizing r with
  | nil => contradiction
  | cons a l ih =>
    cases r with
    | nil => contradiction
    | cons b r =>
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨a,List.mem_cons_self,b,List.mem_cons_self,rfl⟩
      · obtain ⟨u,hu,v,hv,rfl⟩ := ih h
        exact ⟨_,List.mem_cons_of_mem _ hu,_,List.mem_cons_of_mem _ hv,rfl⟩

theorem tally {Q : Bag E} (hl : 0 < L)
    (h : ∀ z ∈ Q, Walk phys G x y z.2 ∧ z.2.length ≤ L) :
    Directed phys G x y L (mass Q Prod.fst) (records phys y L Q) ∧
    ∀ b, bill (records phys y L Q) (fun _ => cost b) =
      mass Q (fun z => z.1 * mass z.2 (hit b)) := by
  let F := Q.map (fun z => (z.1,z.2.map (physical phys)))
  have good : ∀ z ∈ F, Chain (endpoint phys) (keys G) x y z.2 ∧ z.2.length ≤ L := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    exact ⟨mapped (h r hr).1,by simpa using (h r hr).2⟩
  obtain ⟨len,bal,hw⟩ := represent good
  have hv : mass F Prod.fst = mass Q Prod.fst := mapMass _ _ _
  rw [hv] at bal
  refine ⟨⟨Nat.le_of_eq len,initial (by rw [show records phys y L Q = stack y L F from rfl,len];exact hl) bal,?_⟩,?_⟩
  · have ok : ∀ r ∈ stack y L F, ∀ a ∈ r, wrong phys a.1 = 0 := by
      unfold F
      clear good hv hw bal len
      induction Q with
      | nil =>
        simp only [List.map_nil,stack]
        intro r hr
        obtain rfl := (List.mem_replicate.mp hr).2
        simp
      | cons z Q ih =>
        rw [List.map_cons,stack]
        intro r hr
        obtain ⟨u,hu,v,hv,eq⟩ := fromZip hr
        subst r
        intro a ha
        rcases List.mem_append.mp ha with ha|ha
        · rcases List.mem_append.mp hu with hu|hu
          · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
            obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
            obtain rfl := List.mem_singleton.mp ha
            simp [wrong,physical]
          · obtain rfl := (List.mem_replicate.mp hu).2
            obtain rfl := List.mem_singleton.mp ha
            rfl
        · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) v hv a ha
    have fact (S : Table V (Edge E)) (hs : ∀ r ∈ S, ∀ a ∈ r, wrong phys a.1 = 0) :
        bill S (fun _ => wrong phys) = 0 := by
      induction S with
      | nil => rfl
      | cons r S ih =>
        rw [bill,ih (fun _ hm => hs _ (List.mem_cons_of_mem _ hm)),Nat.add_zero,sum]
        rw [list_congr (g := fun _ => 0) (fun a ha => by rw [hs r List.mem_cons_self a ha,Nat.mul_zero])]
        simp [mconst]
    exact fact _ ok
  · intro b
    rw [show records phys y L Q = stack y L F from rfl,hw]
    simp [F,mapMass,physical,cost,hit];rfl

end Twin

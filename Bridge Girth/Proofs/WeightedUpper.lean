import WeightedPacket
set_option autoImplicit false
namespace Bridge.Clean.Distance.Oracle36
open scoped Classical
open Online Offline Offline.Oracle

variable {R : Type} {s : Scale R} {f : Pair → R} {G H A D l m : Arcs} {C : Costs Nat}
  {d e : Pair} {x y z n p b k : Nat} {r t : Pair → Arcs}

noncomputable def present (A : Arcs) (r : Pair → Arcs) (d : Pair) :=
  if d∈A then some (r d) else none

theorem reader : ∃ read : Arcs → Pair → Option Arcs,
    ∀ (H A : Arcs) (r : Pair → Arcs), Feasible H A r →
    ∃ t, Feasible H A t ∧ counts H A r=counts H A t ∧ read (packet H A r)=present A t := by
  have pick : ∀ l : Arcs, ∃ j : Pair → Option Arcs,
      ∀ (H A : Arcs) (r : Pair → Arcs), Feasible H A r → packet H A r=l →
      ∃ t, Feasible H A t ∧ counts H A r=counts H A t ∧ j=present A t := by
    intro l
    by_cases a : ∃ J B t, Feasible J B t ∧ packet J B t=l
    · obtain ⟨J,B,t,ok,rfl⟩ := a
      refine ⟨present B t,?_⟩
      intro H A r _ eq
      obtain ⟨rfl,rfl,e⟩ := unpack eq
      exact ⟨t,ok,e,rfl⟩
    exact ⟨fun _ => none,fun H A r h e => False.elim (a ⟨H,A,r,h,e⟩)⟩
  exact ⟨fun l => (pick l).choose,fun H A r h => (pick _).choose_spec H A r h rfl⟩

theorem tuple (subH : H⊆G) (keep : Preserves C G H D) (att : Defined C G D) :
    ∃ A r, A.Sublist D ∧ (∀ d∈D, d∈A ↔ Connect G d.1 d.2) ∧ Feasible H A r ∧
      ∀ d∈A, Min C G d.1 d.2 (r d) := by
  let A := select D (fun d => Connect G d.1 d.2)
  have pick : ∀ d : Pair, ∃ w : Arcs, d∈A → Simple H d.1 d.2 w ∧ Min C G d.1 d.2 w := by
    intro d
    by_cases h : d∈A
    · obtain ⟨a,⟨l,g⟩⟩ := sel.mp h
      obtain ⟨m,v⟩ := att d a l g
      have k : Keeps C G H D := fun _ i _ b => keep _ i _ b.1
      obtain ⟨w,j,le⟩ := k.short subH a v
      exact ⟨w,fun _ => ⟨⟨j.1.1,clean j⟩,v.weaken
        (j.1.1.change (fun _ i => subH (j.1.1.subset i))) le⟩⟩
    exact ⟨[],fun i => False.elim (h i)⟩
  exact ⟨A,fun d => (pick d).choose,sub,fun d i => by simp [A,i],
    fun d i => ((pick d).choose_spec i).1,fun d i => ((pick d).choose_spec i).2⟩

theorem upper36 (u : DenseScale s) (hn : 2≤n) (hp : 0<p) (fit : p≤n*n)
    (dp : DP s (attained s) n p k) :
    Exact36 s n p (Oracle.width (n*n+1) (5*k)) := by
  obtain ⟨book',get⟩ := book (n*n+1) (5*k)
  obtain ⟨read,q⟩ := reader
  refine ⟨fun w => read (book' w),?_⟩
  intro G D f g j a i len att
  obtain ⟨H,h,keep,bound⟩ := dp.1 G D f g j a i len att
  obtain ⟨A,r,m,e,ok,opt⟩ := tuple h.subset keep att
  have l := m.length_le
  have costBound : (packet H A r).length≤5*k := by
    have := pairHalf u dp fit hn
    simp only [packet,counts,List.length_cons,List.length_append,List.length_map]
    omega
  have v := fits ok (fun _ z => a _ (h.subset z)) (fun _ z => i _ (m.subset z)) hn (by omega)
  obtain ⟨w,short,code⟩ := get _ costBound v
  obtain ⟨t,simple,eq,ans⟩ := q H A r ok
  refine ⟨w,short,?_⟩
  intro d z
  change Reply _ _ _ (read (book' w) d)
  rw [code,ans,present]
  split
  · exact reconstruct u f h.subset ok opt simple eq ‹_›
  next no => exact fun v => no ((e d z).mpr v)

theorem budget (hn : 2≤n) :
    Oracle.width (n*n+1) (5*k) ≤ (20*(n.log2+1))*k := by
  have a : n < 2^(n.log2+1) := Nat.lt_log2_self
  have b := Nat.mul_le_mul a a
  rw [Nat.succ_mul,Nat.mul_succ,← Nat.pow_add] at b
  have g := (Nat.log2_lt (show n*n+1≠0 by omega)).mpr
    (show n*n+1 < 2^((n.log2+1)+(n.log2+1)) by omega)
  unfold Oracle.width
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)
end Bridge.Clean.Distance.Oracle36

import BanksService
namespace DynamicSpanners.Regroup.Link.Cycle
open Finset Buffered
variable {V : Type*} [LinearOrder V] [Fintype V]

def reason (f : Finset V → Finset V) (g : Scene V) (e : Edge V) :=
  decide (∃ j ∈ ports g e, e.2 ∈ f (g.cells e.1 j))

theorem reason_ok (f : Finset V → Finset V) (sub : ∀ X, f X ⊆ X) (g : Scene V) (e : Edge V) :
    reason f g e = true ↔ e ∈ (collect g).biUnion (fun q => addr q.1 (f q.2)) := by
  obtain ⟨u,v⟩ := e
  rw [reason,decide_eq_true_eq]
  simp only [ports,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨j,⟨a,_⟩,p⟩
    exact ⟨_,mem_image.mpr ⟨(u,j),mem_product.mpr ⟨mem_univ _,a⟩,rfl⟩,mem_image.mpr ⟨v,p,rfl⟩⟩
  · rintro ⟨r,m,h⟩
    obtain ⟨⟨x,j⟩,a,rfl⟩ := mem_image.mp m
    obtain ⟨y,b,eq⟩ := mem_image.mp h
    change (x,y)=(u,v) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨j,⟨(mem_product.mp a).2,sub _ b⟩,b⟩

def emits (S : Finset V) (w : Worker V) (e : Edge V) :=
  reason (lamp S) w.state e ||
    decide (∃ p ∈ inv w.table e, p.1 ∈ S ∧ p.2 ∈ S ∧ e ∈ pick (w.table p))

theorem emits_ok (S : Finset V) (w : Worker V) (e : Edge V) :
    emits S w e = true ↔ e ∈ read S w := by
  have sub (X : Finset V) : lamp S X ⊆ X :=
    (first_sub 1 _).trans inter_subset_left
  simp only [emits,Bool.or_eq_true,reason_ok _ sub,inv,mem_filter,mem_univ,
    true_and,decide_eq_true_eq,read,mem_union,spokes,mem_biUnion,mem_product]
  apply or_congr_right
  
  exact ⟨fun ⟨p,_,a,b,m⟩ => ⟨p,⟨a,b⟩,m⟩,fun ⟨p,⟨a,b⟩,m⟩ => ⟨p,pick_sub _ m,a,b,m⟩⟩

def directed (d : ℕ) (w : Replica V) (e : Edge V) :=
  let q := w.machine.core
  emits w.palette q.1 e || (emits w.palette q.2 e || reason (first d) q.2.state e)

def expense (w : Replica V) (e : Edge V) :=
  let q := w.machine.core
  5 + (ports q.1.state e).card + (ports q.2.state e).card*2 +
    (inv q.1.table e).card + (inv q.2.table e).card

theorem direct_eq (d : ℕ) (w : Replica V) (e : Edge V) :
    directed d w e = true ↔ e ∈ output w.palette d w.machine.core := by
  simp only [directed,Bool.or_eq_true,emits_ok,reason_ok _ (first_sub d),output,mem_union,residual]

theorem expense_le {w : Replica V} (h : Valid w.machine) (e : Edge V) :
    expense w e ≤ 5+3*92+2*(92*92) := by
  have a : (ports w.machine.core.1.state e).card ≤ 92 := (here h.2.2).1 e
  have b : (ports w.machine.core.2.state e).card ≤ 92 := (here h.2.2).2 e
  have c := h.1.1 e
  have f := h.1.2 e
  dsimp only [expense];omega

def choose : List (Replica V) → Option (Replica V) × ℕ
  | [] => (none,1)
  | w::ws => if w.debt=0 then (some w,1) else
      let q := choose ws
      (q.1,1+q.2)

def shown (d : ℕ) : Option (Replica V) → Graph V
  | none => ∅
  | some w => output w.palette d w.machine.core

def probe (d : ℕ) (o : Option (Replica V)) (e : Edge V) :=
  match o with
  | none => (false,1)
  | some w => (directed d w e || directed d w e.swap,expense w e + expense w e.swap)

def queryBudget := 2*(5+3*92+2*(92*92))

theorem choice (d : ℕ) (ws : List (Replica V)) (h : ∀ w ∈ ws, Valid w.machine) :
    let q := choose ws
    q.2 ≤ ws.length+1 ∧ shown d q.1 = chooseLive d ws ∧
    ∀ e : Edge V, ((probe d q.1 e).1 = true ↔ Adj (shown d q.1) e.1 e.2) ∧
      (probe d q.1 e).2 ≤ queryBudget := by
  induction ws with
  | nil => exact ⟨le_rfl,rfl,fun e => ⟨by simp [probe,choose,Adj,shown],by change 1 ≤ queryBudget;decide⟩⟩
  | cons w ws ih =>
    obtain ⟨l,m,q⟩ := ih (fun a b => h a (List.mem_cons_of_mem _ b))
    dsimp only
    rw [choose,chooseLive,List.length_cons]
    split
    · refine ⟨by simp,rfl,fun e => ⟨?_,?_⟩⟩
      · simp [probe,direct_eq,Adj,shown,Prod.swap]
      · have hw := h w (List.mem_cons_self ..)
        rw [queryBudget,Nat.two_mul]
        exact Nat.add_le_add (expense_le hw e) (expense_le hw e.swap)
    · exact ⟨by dsimp;omega,m,q⟩

end DynamicSpanners.Regroup.Link.Cycle

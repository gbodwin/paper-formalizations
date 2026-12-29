import OptimalInner.Emulator
import OptimalInner.InnerBounds

/-! Pages 18–20. Pruned obstacle product on the merged inner graph.
Only inner edges of a lifted critical traversal survive. The outer arc
set was already pruned, so the full subdivisions remain. -/
namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe

abbrev Base (m ν : ℕ) := Vertex × Attach.Site m ν

variable {m ν f d ψ : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {p : Label}

def root (d : ℕ) (s : Bool) (v : Vertex) (w : ℤ) : Base m ν :=
  (v,Attach.port d s (A.port w))

def send (d : ℕ) (e : Arc) := root A d true e.1 e.2
def receive (d : ℕ) (e : Arc) := root A d false (advance e.1 e.2) e.2

noncomputable def pipes (a r : ℤ) (d : ℕ) (hp : 0 < ψ) : Bundle (Base m ν) :=
  ⟨arcs a r (labels c h),send A d,receive A d,ψ,hp⟩

theorem over (a r : ℤ) (d : ℕ) (hp : 0 < ψ) :
    Over (pipes A a r d hp) Prod.fst a r (labels c h) := by
  obtain ⟨out,inc⟩ := claim_6_8 A a r
  refine ⟨rfl,fun _ => rfl,fun _ => rfl,single_of_ports ?_ ?_ ?_⟩
  · intro e he g hg eq
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    exact out he hg (Prod.ext u (Attach.port_inj d true v))
  · intro e he g hg eq
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    exact inc he hg (Prod.ext u (Attach.port_inj d false v))
  · intro e _ g _ eq
    have h := (Prod.mk.inj eq).2
    simp [Attach.port] at h

def enter (d : ℕ) (p : Label) (i : ℕ) := root A d false (atV p i) (before p i)
def leave (d : ℕ) (p : Label) (i : ℕ) := root A d true (atV p i) (after p i)
theorem enter_eq (d : ℕ) (p : Label) (i : ℕ) :
    enter A d p (i+1) = receive A d (arc p i) := by rw [enter,before_arc]; rfl

theorem leave_eq (d : ℕ) (p : Label) (i : ℕ) :
    leave A d p i = send A d (arc p i) := rfl

theorem aligned (hd : p ∈ family a r (labels c h)) (d i : ℕ) :
    (enter A d p i).2 = Attach.Site.branch
      (Attach.src (visit A p i).1 (visit A p i).2.1) (Tree.root d) ∧
    (leave A d p i).2 = Attach.Site.branch
      (Attach.dst (visit A p i).1 (visit A p i).2.2) (Tree.root d) := by
  refine ⟨rfl,?_⟩
  have e := (matching_visit A hd i).2.2
  change Attach.port d true (A.port (after p i)) = Attach.port d true
    ((A.port (before p i)).1,(A.port (after p i)).2)
  rw [e]

def OnVisit (f d : ℕ) (p : Label) (i : ℕ) (π : ℕ → Attach.Site m ν) :=
  Runs (Attach.Edge f d) π (Attach.length m ν f d) ∧
  π 0 = (enter A d p i).2 ∧ π (Attach.length m ν f d) = (leave A d p i).2

def Pruned (a r : ℤ) (f d : ℕ) (x y : Base m ν) :=
  ∃ p ∈ family a r (labels c h), ∃ i, 0 < i ∧ i < steps a r p ∧
    ∃ π, OnVisit A f d p i π ∧ ∃ k < Attach.length m ν f d,
      x.1 = atV p i ∧ y.1 = atV p i ∧
      ((x.2 = π k ∧ y.2 = π (k+1)) ∨ (x.2 = π (k+1) ∧ y.2 = π k))

theorem pruned_symm {x y : Base m ν} (e : Pruned A a r f d x y) :
    Pruned A a r f d y x := by
  obtain ⟨p,hp,i,ip,hi,π,run,k,hk,u,v,eq⟩ := e
  refine ⟨p,hp,i,ip,hi,π,run,k,hk,v,u,?_⟩
  exact eq.elim (fun z => Or.inr z.symm) (fun z => Or.inl z.symm)

theorem pruned_info (hr : 0 < r) (ha : 8*r ≤ a) (hv : Valid r (labels c h))
    {x y : Base m ν} (e : Pruned A a r f d x y) :
    x.1 = y.1 ∧ x.1 ∈ vertices a r ∧ Attach.Edge f d x.2 y.2 := by
  obtain ⟨p,hp,i,ip,hi,π,run,k,hk,u,v,eq⟩ := e
  have step := run.1 k hk
  obtain ⟨⟨hs,hz⟩,-⟩ := family_iff.mp hp
  refine ⟨u.trans v.symm,?_,?_⟩
  · rw [u]
    exact vertex_iff.mpr (track_in_box hr (hv _ hz).1 (hv _ hz).2 (start_info hr ha hs).2 hi.le)
  · rcases eq with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [hx,hy]; exact step
    · rw [hx,hy]; exact Attach.edge_reverse _ _ _ _ step

end OptimalInner.Obstacle

namespace OptimalInner.Obstacle
open Outer Stripe Product Pipe

variable {m ν f d ψ : ℕ} {a r c h : ℤ} (A : Assignment m ν c h)
variable {p : Label}

structure Good (m ν f d ψ : ℕ) (a r c h : ℤ) : Prop where
  inner : Attach.Size m ν f d
  cp : 0 < c
  hp : 0 < h
  rad : r = radius c h
  large : 8*r ≤ a
  pipe : 0 < ψ

variable (g : Good m ν f d ψ a r c h)

theorem Good.rp (g : Good m ν f d ψ a r c h) : 0 < r := by
  have e := g.rad
  have := radius_pos g.cp g.hp
  omega

theorem Good.dirs (g : Good m ν f d ψ a r c h) : Valid r (labels c h) := by
  rw [g.rad]
  exact valid g.cp g.hp

noncomputable def graph (g : Good m ν f d ψ a r c h) : Graph (Point (Base m ν)) where
  nodes := (pipes A a r d g.pipe).nodes (vertices a r ×ˢ Attach.vertices m ν f d)
  adj := (pipes A a r d g.pipe).Edge (Pruned A a r f d)
  symm := by
    rintro x y (link | ⟨u,v,rfl,rfl,e⟩)
    · exact Or.inl ((pipes A a r d g.pipe).link_symm link)
    · exact Or.inr ⟨_,_,rfl,rfl,pruned_symm A e⟩
  loopless := by
    apply Bundle.loopless
    · intro e he
      have info := arc_info g.rp g.large g.dirs he
      have hne : e.1.z < (advance e.1 e.2).z := z_inc g.rp info.2.2
      exact fun eq => hne.ne (congrArg (fun x : Base m ν => x.1.z) eq)
    · intro u e
      exact Attach.no_loop g.inner _ (pruned_info A g.rp g.large g.dirs e).2.2
  endpoints := by
    intro x y e
    refine (pipes A a r d g.pipe).endpoints (R := Pruned A a r f d) ?_ ?_ e
    · intro arc' he
      obtain ⟨u,v,-⟩ := arc_info g.rp g.large g.dirs he
      exact ⟨Finset.mem_product.mpr ⟨u,Attach.root_mem g.inner (true,A.port arc'.2)⟩,
        Finset.mem_product.mpr ⟨v,Attach.root_mem g.inner (false,A.port arc'.2)⟩⟩
    · intro u v h
      obtain ⟨eq,hu,inside⟩ := pruned_info A g.rp g.large g.dirs h
      obtain ⟨l,r⟩ := Attach.endpoints g.inner inside
      exact ⟨Finset.mem_product.mpr ⟨hu,l⟩,Finset.mem_product.mpr ⟨eq ▸ hu,r⟩⟩

theorem order_exact (g : Good m ν f d ψ a r c h) :
    (graph A g).nodes.card = (vertices a r).card * (Attach.vertices m ν f d).card +
      (undirected a r (labels c h)).card*(ψ-1) := by
  unfold graph
  dsimp only
  rw [Bundle.count,Finset.card_product,count_undirected g.rp g.large g.dirs]
  rfl

theorem order_upper (g : Good m ν f d ψ a r c h)
    (ec : c = 4*(m : ℤ)^3) (eh : h+1 = ν) (lg : d*m^3 ≤ ν)
    (ep : (m : ℤ)^2*ψ = (ν : ℤ)^3) :
    ((graph A g).nodes.card : ℤ) ≤ 322056*a^3*r*m*(ν : ℤ)^4 := by
  have hp := g.pipe
  have hm : 0 < (m : ℤ) := by exact_mod_cast g.inner.mpos
  apply Product.order_upper hm ec eh g.hp g.rad g.large ep (by omega)
  rw [order_exact,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_one]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  have up := (Attach.cardinalities g.inner lg).1.2
  have eq : (m : ℤ)^3*f^2 = m*(ν : ℤ)^4 := by
    calc
      _ = m*((m : ℤ)*f)^2 := by ring
      _ = _ := by rw [Attach.square g.inner]; ring
  linarith only [up,eq]

theorem inner_walk (g : Good m ν f d ψ a r c h)
    (hd : p ∈ family a r (labels c h)) {i : ℕ} (ip : 0 < i) (hi : i < steps a r p) :
    Travel (Pruned A a r f d) (enter A d p i) (leave A d p i) (Attach.length m ν f d) := by
  let e := visit A p i
  obtain ⟨π,es,et,walk⟩ := Attach.realization g.inner e.1 e.2.1 e.2.2
  obtain ⟨u,v⟩ := aligned A hd d i
  have s : π 0 = (enter A d p i).2 := es.trans u.symm
  have t : π (Attach.length m ν f d) = (leave A d p i).2 := et.trans v.symm
  exact ⟨fun j => (atV p i,π j),Prod.ext rfl s,Prod.ext rfl t,
    fun k hk => ⟨p,hd,i,ip,hi,π,⟨walk,s,t⟩,k,hk,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩⟩

theorem segment (g : Good m ν f d ψ a r c h) (hd : p ∈ family a r (labels c h))
    (i len : ℕ) (ip : 0 < i) (le : i+len ≤ steps a r p) :
    Travel (graph A g).adj (.inl (enter A d p i)) (.inl (enter A d p (i+len)))
      (len*(Attach.length m ν f d+ψ)) := by
  induction len with
  | zero => rw [zero_mul]; exact Travel.stay _ _
  | succ len ih =>
    have base := ih (by omega)
    have walk := inner_walk A g hd (i := i+len) (by omega) (by omega)
    have inner := Travel.map (Sum.inl : Base m ν → Point (Base m ν))
      (T := (graph A g).adj) (fun u v he => Or.inr ⟨u,v,rfl,rfl,he⟩) walk
    have hp : arc p (i+len) ∈ arcs a r (labels c h) := arc_iff.mpr ⟨p,hd,_,by omega,rfl⟩
    have cross := (pipes A a r d g.pipe).traverse (Pruned A a r f d) hp
    rw [Nat.succ_mul,Nat.add_succ,enter_eq]
    exact Travel.join base (Travel.join inner cross)

end OptimalInner.Obstacle

prelude
import MixBank
namespace Mixing
open JointCover Fabric Rounding
variable {V E I A : Type} [DecidableEq E] [DecidableEq V]
  {G : List E} {vs : List V} {S : List I} {phys : E → V × V}
  {D : List A} {virt : A → V × V} {T K L C j : Nat}

structure Bank (phys : E → V × V) (G : List E) (vs : List V) (S : List I) (T K : Nat) where
  nonempty : 0 < S.length
  center : I → V
  leg : V → I → List E
  ok : ∀ x, ∀ i ∈ S, Connects phys G T (x,center i) (leg x i)
  budget : ∀ e, mass vs (fun x => mass S (fun i => mass (leg x i) (hit e))) ≤ K

def Demand (virt : A → V × V) (D : List A) (L : Nat) :=
  ∀ t : Bool, ∀ v, mass D (fun a => hit v (if t then (virt a).2 else (virt a).1)) ≤ L

variable (B : Bank phys G vs S T K)
def link (B : Bank phys G vs S T K) (virt : A → V × V) (a : A) (i : I) :=
  B.leg (virt a).1 i ++ B.leg (virt a).2 i

omit [DecidableEq V] in
theorem path (a : A) (i : I) (hi : i ∈ S) :
    Connects phys G (T+T) (virt a) (link B virt a i) := by
  obtain ⟨h1,l1,g1⟩ := B.ok (virt a).1 i hi
  obtain ⟨h2,l2,g2⟩ := B.ok (virt a).2 i hi
  refine ⟨.join h1 (.flip h2),by rw [link,List.length_append]; exact Nat.add_le_add l1 l2,?_⟩
  exact fun e he => (List.mem_append.mp he).elim (g1 e) (g2 e)

theorem total_load (hv : ∀ v, v ∈ vs) (hd : Demand virt D L) (e : E) :
    total D (fun a i => mass (link B virt a i) (hit e)) S ≤ K*L+K*L := by
  let w := fun x => mass S fun i => mass (B.leg x i) (hit e)
  have bound (t : Bool) : mass D (fun a => w (if t then (virt a).2 else (virt a).1)) ≤ K*L := by
    let tip := fun a => if t then (virt a).2 else (virt a).1
    have hh : ∀ v, mass (D.map tip) (hit v) ≤ L := by
      intro v; rw [mapMass]; exact hd t v
    have h := charge (fun x (_ : x ∈ D.map tip) => hv x) hh w
    rw [mapMass] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (B.budget e))
  simp only [total,link,appMass,mplus]
  exact Nat.add_le_add (bound false) (bound true)

include B
theorem options (hv : ∀ v, v ∈ vs) (hd : Demand virt D L) (hc : K*L+K*L ≤ C*S.length) :
    ∃ paths, Options virt phys D G (T+T) C S paths := by
  classical
  have h (a : A) (i : I) : ∃ p, i ∈ S →
      Connects phys G (T+T) (virt a) p ∧ p.Nodup ∧ p ⊆ link B virt a i := by
    by_cases hi : i ∈ S
    · obtain ⟨ht,hl,hp⟩ := path B (virt := virt) a i hi
      obtain ⟨p,tp,nd,hsub,hlen⟩ := trim ht
      exact ⟨p,fun _ => ⟨⟨tp,Nat.le_trans hlen hl,fun _ he => hp _ (hsub he)⟩,nd,hsub⟩⟩
    · exact ⟨[],fun hi' => False.elim (hi hi')⟩
  let paths := fun a i => Classical.choose (h a i)
  have hp := fun a i => Classical.choose_spec (h a i)
  refine ⟨paths,B.nonempty,fun a _ i hi => (hp a i hi).1,fun a _ i hi => (hp a i hi).2.1,?_⟩
  intro e _
  apply Nat.le_trans _ (Nat.le_trans (total_load B hv hd e) hc)
  apply mono
  intro a _
  apply mono
  intro i hi
  by_cases he : e ∈ paths a i
  · have hl := summand ((hp a i hi).2.2 he) (hit e)
    exact Nat.le_trans (oneHit (hp a i hi).2.1 e) (by simpa [hit] using hl)
  · simp only [Host.no_hit he]; exact Nat.zero_le _

variable [DecidableEq A]
theorem sampled (d : I) (hv : ∀ v, v ∈ vs) (nd : D.Nodup) (hd : Demand virt D L)
    (hc : K*L+K*L ≤ C*S.length) (hp : 0 < C) (hj : 400*j ≤ C) :
    ∃ paths, Options virt phys D G (T+T) C S paths ∧
      Sample.count (draw d S D) (fun f => ¬ Embeds virt phys D G (T+T) (11*C/10)
        (pick paths f))*2^j ≤ G.length*(draw d S D).length := by
  obtain ⟨paths,opt⟩ := options B hv hd hc
  exact ⟨paths,opt,rounded (fun _ h => h) nd hp hj opt⟩

theorem exists_route (hv : ∀ v, v ∈ vs) (nd : D.Nodup) (hd : Demand virt D L)
    (hc : K*L+K*L ≤ C*S.length) (hp : 0 < C) (hj : 400*j ≤ C) (he : G.length < 2^j) :
    ∃ p, Embeds virt phys D G (T+T) (11*C/10) p := by
  obtain ⟨d,_⟩ := List.exists_mem_of_length_pos B.nonempty
  obtain ⟨paths,_,ht⟩ := sampled B d hv nd hd hc hp hj
  apply Classical.byContradiction
  intro h
  have bad (f : A → I) : ¬ Embeds virt phys D G (T+T) (11*C/10) (pick paths f) :=
    fun e => h ⟨_,e⟩
  simp only [Sample.count,Sample.yes (bad _),mconst,Nat.mul_one,length_draw,Nat.mul_comm _ (2^j)] at ht
  exact Nat.not_lt_of_ge ht (Nat.mul_lt_mul_of_pos_right he (Nat.pow_pos B.nonempty))
end Mixing

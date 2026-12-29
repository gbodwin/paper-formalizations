import VFTEmulators.QuotaOnline
namespace VFTEmulators.Aggregate
open Finset Live VFTEmulators.Inter Chrono
open scoped Classical ENNReal
noncomputable section
variable {V B : Type} [DecidableEq V] [DecidableEq B]
  {k d f b L j τ : ℕ} {S : Graph V} (D : View B S k)
  {G : Graph V} {W : Sym2 V → ℝ≥0∞} {H : Sym2 B → Graph V}
  {P : Sym2 B → Fin k → Finset (Finset V)}
local notation "N" => Fintype.card V

variable [Fintype V] (X : Input V) (hd : 0 < d)
theorem unrestricted (pk : 0<k) (hk : k ≤ N) (hf : 0<f) (df : 4*f ≤ d) :
   let b := 32*k*d
   let L := Inter.logN N
   ∃ E : Finset (Length.Tape V d k), 2^(9*L)* E.card ≤ Fintype.card (Length.Tape V d k) ∧
     ∀ t ∉ E, 16*k*d*N ≤ (Length.span X f b hd t).card →
        ∀ τ, quotaBase k L f ≤ τ → enough (buckets X f b hd t) τ d := by
  intro b L
  have hl : N+1 ≤ 2^L := Nat.le_pow_clog (by decide) _
  have pl : 0 < L := Nat.clog_pos (by decide) (by omega)
  obtain ⟨E,rare,all⟩ := Record.simultaneous X b hd hf hl hk
  refine ⟨E,rare,?_⟩
  intro t good dense τ bound
  have ok : Quiet X f b hd t L := all t good _ (Dual.graph_order (Length.span X f b hd t))
  have real := realized X f b hd t
  apply onlineCount real pk hf df pl hl (by omega) bound _ ok dense
  rw [real.size]
  exact bucket_bound b _ (Inter.nodup X f b hd t)

omit [Fintype V] in
theorem insideList (l : List V) : support id (chainEdges l) ⊆ l.toFinset := by
  induction l with
  | nil => simp [chainEdges,support]
  | cons x l ih =>
    cases l with
    | nil => simp [chainEdges,support]
    | cons y l =>
      change support id (s(x,y)::chainEdges (y::l)) ⊆ _
      rw [support,List.toFinset_cons,biUnion_insert,parents_pair]
      exact union_subset (by simp) (ih.trans (by simp))

def projected (g : List (Sym2 V)) (b τ d : ℕ) :=
  ∃ T : Finset (List V), N*d^k ≤ T.card ∧ ∀ l ∈ T,
    l.length = k+1 ∧ l.Nodup ∧ l.IsChain (Adj S) ∧ localAt b g l ∧
    ∃ p : Word B, ∃ uv : V × V, chainEdges l = p.map (projectEdge D.π) ∧ l.head? = some uv.1 ∧
      l.getLast? = some uv.2 ∧ SALA D.G D.π D.rank D.F k p ∧ p ∈ chosen D τ k uv

theorem projectCount {g : List (Sym2 V)} (loc : Local D b g)
    (eq : g.toFinset = S) (simple : ∀ x, s(x,x) ∉ S)
    (many : enough D τ d) : projected D g b τ d := by
  obtain ⟨T,lo,all⟩ := many
  have inc (p) (hp : p ∈ T) : ∀ a ∈ p, a ∈ D.G := by
    obtain ⟨_,_,alt⟩ := (all p hp).1.1
    exact (alternating_info alt).2.2.2.1
  have pick (p) (hp : p ∈ T) : ∃ l : List V, chainEdges l = p.map (projectEdge D.π) ∧
      l.length = k+1 ∧ l.Nodup ∧ l.IsChain (Adj S) ∧ localAt b g l ∧
      ∃ uv : V × V, l.head? = some uv.1 ∧ l.getLast? = some uv.2 ∧ p ∈ chosen D τ k uv := by
    obtain ⟨sal,uv,⟨x,y,trav,rfl⟩,ad⟩ := all p hp
    obtain ⟨_,_,alt⟩ := sal.1
    obtain ⟨l,n,last,key⟩ := follow D trav
    have len : (D.π x::l).length = k+1 := by simp [n,(alternating_info alt).1]
    have old : ∀ a ∈ p, projectEdge D.π a ∈ g := fun a ha =>
      List.mem_toFinset.mp (eq.symm ▸ D.inc a (inc p hp a ha))
    refine ⟨_,key,len,?_,?_,locality D (List.prefix_refl g) loc trav old key,_,rfl,last,ad⟩
    · have s := card_le_card (insideList (D.π x::l))
      rw [key,supportMap,sal.2.1,← len] at s
      exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (D.π x::l : Multiset V))).mp (le_antisymm (List.toFinset_card_le _) s)
    have hx : (D.π x::l).IsChain (Adj g.toFinset) → (D.π x::l).IsChain (Adj S) := fun h => by simpa only [eq] using h
    apply hx
    apply chain
    · rw [key]
      intro a ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      exact old _ hv
    rw [key]
    intro v hv
    obtain ⟨a,ha,t⟩ := List.mem_map.mp hv
    exact simple v (t ▸ D.inc a (inc p hp a ha))
  choose! decode h using pick
  have inj : Set.InjOn decode ↑T := by
    intro p hp q hq e
    apply map_inj_on D.unique (inc p hp) (inc q hq)
    rw [← (h p hp).1,← (h q hq).1,e]
  refine ⟨T.image decode,by rwa [card_image_of_injOn inj],?_⟩
  intro l hl
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
  obtain ⟨key,len,nd,ch,lcl,uv,a,z,pick1⟩ := h p hp
  exact ⟨len,nd,ch,lcl,p,uv,key,a,z,(all p hp).1,pick1⟩

theorem originalLists (pk : 0<k) (hk : k ≤ N) (hf : 0<f) (df : 4*f ≤ d) :
   let b := 32*k*d
   let L := Inter.logN N
   ∃ E : Finset (Length.Tape V d k), 2^(9*L)* E.card ≤ Fintype.card (Length.Tape V d k) ∧
     ∀ t ∉ E, 16*k*d*N ≤ (Length.span X f b hd t).card →
        ∀ τ, quotaBase k L f ≤ τ → projected (buckets X f b hd t)
          (Length.state X f b hd t X.order).1 b τ d := by
  intro b L
  obtain ⟨E,rare,all⟩ := unrestricted X hd pk hk hf df
  refine ⟨E,rare,?_⟩
  intro t good dense τ bound
  apply projectCount _ (realized X f b hd t).loc rfl _ (all t good dense τ bound)
  exact fun x hx => X.simple x x (Length.input X f b hd t hx) rfl

end
end VFTEmulators.Aggregate

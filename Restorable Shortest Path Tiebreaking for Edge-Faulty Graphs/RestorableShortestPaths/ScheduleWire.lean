import RestorableShortestPaths.ScheduleParameters
import RestorableShortestPaths.CoreDecoder

/-! # Bit serialization on each physical directed port

A block of cap physical rounds carries at most cap packets. Silence has
its own representation. The recipient decodes each actual wire word before
consulting the job/round tag.
-/

namespace RestorableShortestPaths.Schedule.Wire

open Parameters
variable {n m d K p a c C : Nat}

def packet (x : Fin K × Option (Fin p)) : Fin (K*(p+1)) :=
  finProdFinEquiv (x.1,(finSuccEquiv p).symm x.2)
def unpack (z : Fin (K*(p+1))) : Fin K × Option (Fin p) :=
  let x := finProdFinEquiv.symm z
  (x.1,finSuccEquiv p x.2)

def encode (x : Fin K × Option (Fin p)) : Binary.Bits := Binary.vertexCode (packet x)
def parse (bs : Binary.Bits) : Option (Fin K × Option (Fin p)) :=
  (Label.readID (K*(p+1)) bs).map unpack

theorem parse_encode (x : Fin K × Option (Fin p)) : parse (encode x) = some x := by
  simp [parse,encode,Label.readID_code,packet,unpack]

def send (cap : Nat) (f : Fin K → Option (Fin p)) := (BlackBox.batch cap f).map encode

theorem decoded (cap : Nat) (f : Fin K → Option (Fin p)) :
    (send cap f).filterMap parse = BlackBox.batch cap f := by
  simp [send,List.filterMap_map,parse_encode]

theorem one_per_slot (cap : Nat) (f : Fin K → Option (Fin p)) :
    (send cap f).length ≤ cap := by simpa [send] using BlackBox.batch_length cap f

/-- Execute the original update on messages decoded from the wire. -/
def run {S : Type*} (B : BlackBox.Program n m S (Fin p)) (A : Padding.Flood.Ports n)
    (T : BlackBox.Times n m) (d cap : Nat) : Nat → BlackBox.Inbox n m (Fin p)
  | 0 => fun _ _ _ _ => none
  | t+1 =>
    let H := run B A T d cap t
    fun v u i r => if hr : r < d then
      if u ∈ A v then
        let msgs := send cap (BlackBox.offer (d := d) B A T H t u v)
        (((msgs.filterMap parse).lookup (finProdFinEquiv (i,(⟨r,hr⟩ : Fin d)))).join).or (H v u i r)
      else none
    else none

theorem run_eq {S : Type*} (B : BlackBox.Program n m S (Fin p)) (A : Padding.Flood.Ports n)
    (T : BlackBox.Times n m) (d cap t : Nat) : run B A T d cap t = BlackBox.run B A T d cap t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run,BlackBox.run,ih,decoded]

theorem width_of_le {X t : Nat} (h : X ≤ 2^t) : ell X ≤ t+1 := by
  by_cases hx : X=0
  · simp [hx,ell]
  · unfold ell
    apply Nat.succ_le_succ
    have hh := (Nat.log2_lt hx).mpr (show X < 2^(t+1) by rw [pow_succ]; have := Nat.two_pow_pos t;omega)
    omega

theorem packet_width (hm : m ≤ n^a) (hd : d ≤ n^a) {b : Nat}
    (hp : p ≤ 2^(b*ell n)) (x : Fin (m*d) × Option (Fin p)) :
    (encode x).length ≤ (2*a+b+2)*ell n := by
  rw [encode,Binary.vertex_width]
  have ht : n ≤ 2^ell n := Nat.le_of_lt Nat.lt_log2_self
  have hn' : n^a ≤ 2^(a*ell n) := by
    rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left ht _
  have hpos : 0 < 2^(b*ell n) := pow_pos (by decide) _
  have h : m*d*(p+1) ≤ 2^(a*ell n+a*ell n+(b*ell n+1)) := by
    rw [pow_add,pow_add,pow_succ]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hm.trans hn') (hd.trans hn')) (by omega)
  have he := width_of_le h
  change ell (m*d*(p+1)) ≤ _
  have hl : 1 ≤ ell n := Nat.le_add_left 1 _
  nlinarith only [he,hl]

def setupAlphabet (n m a c d C : Nat) := max 2 (max ((radius n d+1)*n) (modulus n m a c C))

theorem setup_width (hn : 2 ≤ n) (hm : m ≤ n^a) (hd : d ≤ n^a) (hc : C ≤ n^a) :
    ell (setupAlphabet n m a c d C) ≤ (a+100*(c+2)+10)*ell n := by
  let h := n^a
  have hh : 1 ≤ h := Nat.one_le_pow _ _ (by omega)
  have ht : ell n ≤ 2*n := by unfold ell;have := Nat.log2_le_self n;omega
  have hq : buckets n a c C ≤ 17*h := by
    have he : buckets n a c C ≤ 16*C+1 := Nat.succ_le_succ (Nat.div_le_self ..)
    change C ≤ h at hc
    omega
  have hcopies : Private.copiesPer n c ≤ 4*(c+2)*n := by
    change 2*((c+2)*ell n) ≤ _
    nlinarith only [Nat.mul_le_mul_left (2*(c+2)) ht]
  have hmax : max m (buckets n a c C*Private.copiesPer n c) ≤ 68*(c+2)*h*n := by
    apply max_le
    · change m ≤ h at hm
      have hle : h ≤ h*n := by simpa using Nat.mul_le_mul_left h (by omega : 1≤n)
      exact hm.trans (by nlinarith only [hle,Nat.zero_le (c*h*n)])
    · exact (Nat.mul_le_mul hq hcopies).trans (by ring_nf;rfl)
  have hprime := (prime_spec (max m (buckets n a c C*Private.copiesPer n c))).2.2
  change modulus n m a c C ≤ _ at hprime
  have hb : Padding.Execution.bits n ≤ 2*n := by
    unfold Padding.Execution.bits;have := Nat.log2_le_self n;omega
  have hr : radius n d ≤ 6*h*n := by
    unfold radius
    exact (Nat.mul_le_mul (by dsimp [h] at hh ⊢;omega : 2*d+1 ≤ 3*h) hb).trans (by ring_nf;rfl)
  have hcube : 1 ≤ h*n*n := Nat.one_le_of_lt (by dsimp [h];positivity)
  have hu : setupAlphabet n m a c d C ≤ (140*(c+2))*(h*n*n) := by
    unfold setupAlphabet
    apply max_le (by nlinarith only [hcube,Nat.zero_le (c*(h*n*n))])
    apply max_le
    · have hu : 1 ≤ h*n := Nat.one_le_of_lt (by dsimp [h];positivity)
      have hv := Nat.mul_le_mul_right n hu
      nlinarith only [Nat.mul_le_mul_right n hr,hv,Nat.zero_le (c*(h*n*n))]
    · have ha : h*n ≤ h*n*n := by simpa using Nat.mul_le_mul_left (h*n) (by omega : 1≤n)
      nlinarith only [hprime,hmax, Nat.mul_le_mul_left (136*(c+2)) ha, hcube, Nat.zero_le (c*h*n*n)]
  have hcoef : 140*(c+2) ≤ 2^(100*(c+2)) := by
    have he (j : Nat) : 140*(j+2) ≤ 2^(100*(j+2)) := by
      induction j with
      | zero => decide
      | succ j ih =>
        rw [show 100*(j+1+2)=100*(j+2)+100 by omega,pow_add]
        have twice : 2 ≤ 2^100 := by decide
        exact (show 140*(j+1+2) ≤ (140*(j+2))*2 by omega).trans (Nat.mul_le_mul ih twice)
    exact he c
  have hn' : n ≤ 2^ell n := Nat.le_of_lt Nat.lt_log2_self
  have hh' : h*n*n ≤ 2^((a+2)*ell n) := by
    dsimp [h]
    rw [Nat.mul_comm (a+2), pow_mul, pow_succ,pow_succ]
    gcongr
  have hraw := hu.trans (Nat.mul_le_mul hcoef hh')
  rw [← pow_add] at hraw
  have he := width_of_le hraw
  have hel : 1 ≤ ell n := Nat.le_add_left 1 _
  nlinarith only [he,hel,Nat.mul_le_mul_left (100*(c+2)) hel]

end RestorableShortestPaths.Schedule.Wire


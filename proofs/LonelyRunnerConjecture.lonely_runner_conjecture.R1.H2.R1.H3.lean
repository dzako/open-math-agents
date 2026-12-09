import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1
import Mathlib

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3:
-- hypothesis H3 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1
-- Credit: @Pampasgras

/-!
# Eight lonely runners on the bounded sieved regime (`k = 7`)

The eight-runner case of the Lonely Runner Conjecture is a theorem of Rosenfeld
(arXiv:2509.14111, 2025). This file proves the bounded, sieved regime of the reduction by the
prime sieve of that paper, with the level structure of Trakulthongchai (arXiv:2511.22427), checked
by the kernel (`decide +kernel`).

Outline. If no time is lonely, every prime `p` of a list of 27 primes (31 to 163 except 41) divides
some speed: otherwise scaling by a unit mod `8p` and folding signs gives lifts `y` of residues in
`[1, p/2]`, one of them `1`, with at least two odd lifts and a lift divisible by 8 (from the sieve
conditions of the reduction), and `Sieve p` gives a lonely time `s / (8p)`. With the divisors
8, 3, 5 and 7, the product of the speeds is at least `840` times the product of the 27 primes, which
contradicts AM-GM and `sum w ≤ 28^6`.

`Sieve p` is proved by a search over the residue tuples (`root`):

* Level `p`. A time is a bit; `R p a` holds the times `s ∈ ((p-1)/8, p/2]` with `s a mod p` in
  `[p/8, 7p/8]`. The search keeps the set `U` of times that are good for the residues chosen so far,
  takes the lowest time left (a gcd with a power of two) and branches on the residues that are bad at
  that time (`node`); a residue tried earlier is put in a set `F` and never used again below, so each
  tuple is visited once. With two residues left, one big-number test settles all pairs at once
  (`node4`, `fast_sound`): the blocks `U ∧ R x ∧ R y` are laid side by side and a single addition
  detects a zero block.
* Lifts. A tuple with no good time at level `p` goes to `liftCheck`: for the parities, then the
  classes mod 4, then mod 8 of the lifts, a time `(L α + p β) / (L p)` with `L = 2, 4, 8` is found
  for all 128 patterns at once, again in blocks (`V`, `andV`, `NZ`). The rows are taken in the log
  domain of a generator `g`, so a row is a shift of a base row; soundness does not need `g` to be a
  primitive root.

This step is stated word for word as step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H2;
the same proof is filed there. It proves the step directly, in one file, next to the reduction of
this step into per-prime sieve leaves.

The search is split into pieces (`root p g lo n`) to bound the memory of each kernel check. The
pieces are stated as `def`s of type `PLift _`, not as theorems: theorems are elaborated on parallel
threads, and the memory of the checks would add up.
-/

namespace LR8

/- ## Kernel helpers -/

/-- The bits `s < n` with `f s`. -/
def bitsR (f : Nat → Bool) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (bif f k then Nat.pow 2 k else 0)) n

/-- The values `f i`, `i < n`, side by side in slots of `W` bits. -/
def slotsR (W : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun k ih => Nat.add ih (Nat.mul (f k) (Nat.pow 2 (Nat.mul W k)))) n

/-- The values of a list side by side in slots of `S` bits. -/
def slotsL (S : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun v _ ih => Nat.add v (Nat.mul (Nat.pow 2 S) ih)) l

/-- `n` slots of `W` bits, each holding `1`. -/
def rep (W n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul W n)) 1) (Nat.sub (Nat.pow 2 W) 1)

/-- `f` holds on the value `2^i` of every set bit `i` of `Z` (lowest first). -/
def allLow (BIG : Nat) (f : Nat → Bool) (fuel Z : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun Z => Nat.beq Z 0)
    (fun _ ih Z => bif Nat.beq Z 0 then true else
      Nat.rec (motive := fun _ => Bool) false
        (fun m _ => bif f (Nat.succ m) then ih (Nat.xor Z (Nat.succ m)) else false) (Nat.gcd Z BIG))
    fuel Z

/-- `k` from `v = (2^W)^k`. -/
def idx (W v : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.mod v (Nat.mul (Nat.sub (Nat.pow 2 W) 1) (Nat.sub (Nat.pow 2 W) 1))) 1)
    (Nat.sub (Nat.pow 2 W) 1)

/-- Residues `y0 + i`, `i < n`, with bit `W i` of `C` set (as literals `Nat.succ m`). -/
def scan (W n y0 C : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat) (fun _ _ => [])
    (fun _ ih y C =>
      Nat.rec (motive := fun _ => List Nat) (ih 1 (Nat.shiftRight C W))
        (fun m _ => bif Nat.beq (Nat.mod C 2) 1 then
            Nat.succ m :: ih (Nat.succ (Nat.succ m)) (Nat.shiftRight C W)
          else ih (Nat.succ (Nat.succ m)) (Nat.shiftRight C W)) y)
    n y0 C

/-- Run `sub x F` on the entries `x` of `l` outside `F`, adding each of them to `F` afterwards. -/
def iter (sub : Nat → Nat → Bool) (l : List Nat) (F : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ ih F => bif Nat.beq (Nat.land F (Nat.pow 2 x)) 0 then
        (bif sub x F then ih (Nat.lor F (Nat.pow 2 x)) else false)
      else ih F) l F

/- ## Level `p`: rows and tables -/

/-- `s * a mod p` lies in `[p/8, 7p/8]`. -/
def good (p a s : Nat) : Bool :=
  Nat.ble p (Nat.mul 8 (Nat.mod (Nat.mul s a) p)) &&
    Nat.ble (Nat.mul 8 (Nat.mod (Nat.mul s a) p)) (Nat.mul 7 p)

def hh (p : Nat) : Nat := Nat.div p 2
def mm (p : Nat) : Nat := Nat.div (Nat.sub p 1) 8
def dd (p : Nat) : Nat := Nat.sub (hh p) (mm p)
def ww (p : Nat) : Nat := Nat.add (dd p) 1
def BIG (p : Nat) : Nat := Nat.pow 2 (dd p)

/-- Bit `r` is set iff the time `r + (p - 1) / 8 + 1` is good for the residue `a`. -/
def R (p a : Nat) : Nat :=
  Nat.shiftRight (bitsR (good p a) (Nat.add (hh p) 1)) (Nat.add (mm p) 1)

def RALL (p : Nat) : Nat := slotsR (ww p) (fun i => R p (Nat.succ i)) (hh p)
def REPH (p : Nat) : Nat := rep (ww p) (hh p)
def ONESH (p : Nat) : Nat := Nat.mul (REPH p) (Nat.sub (Nat.pow 2 (dd p)) 1)
def GUARDH (p : Nat) : Nat := Nat.mul (REPH p) (Nat.pow 2 (dd p))

/-- The residues in `[1, p/2]` that are bad at the time with bit value `v`. -/
def cl (p v : Nat) : List Nat :=
  scan (ww p) (hh p) 1 (Nat.xor (REPH p) (Nat.land (Nat.div (RALL p) v) (REPH p)))

def rowvec (p x : Nat) : Nat := Nat.land (Nat.mul (R p x) (REPH p)) (RALL p)
def PT (p v : Nat) : Nat := slotsL (Nat.mul (ww p) (hh p)) ((cl p v).map (rowvec p))
def REPv (p v : Nat) : Nat := rep (ww p) (Nat.mul (cl p v).length (hh p))
def ONESv (p v : Nat) : Nat := Nat.mul (REPv p v) (Nat.sub (Nat.pow 2 (dd p)) 1)
def GUARDv (p v : Nat) : Nat := Nat.mul (REPv p v) (Nat.pow 2 (dd p))

/- ## Lifts: levels `2p`, `4p`, `8p` (rows in the log domain of the generator `g`) -/

/-- The position `m / p + o / L` is at distance at least `1/8` from `0`. -/
def okb (p L o m : Nat) : Bool :=
  Nat.ble (Nat.mul L p) (Nat.mul 8 (Nat.mod (Nat.add (Nat.mul L m) (Nat.mul p o)) (Nat.mul L p))) &&
    Nat.ble (Nat.mul 8 (Nat.mod (Nat.add (Nat.mul L m) (Nat.mul p o)) (Nat.mul L p)))
      (Nat.mul 7 (Nat.mul L p))

def BASE (p g L o : Nat) : Nat :=
  bitsR (fun k => okb p L o (Nat.mod (Nat.pow g k) p)) (Nat.mul 2 (Nat.sub p 1))

def DL (p g : Nat) : Nat :=
  slotsR 0 (fun j => Nat.mul j (Nat.pow 2 (Nat.mul 8 (Nat.mod (Nat.pow g j) p)))) (Nat.sub p 1)

def dl (p g t : Nat) : Nat := Nat.mod (Nat.shiftRight (DL p g) (Nat.mul 8 t)) 256

/-- Bit `i < p - 1` set: the time `g^i % p` is good for the residue `t` with offset `o / L`. -/
def rowl (p g L o t : Nat) : Nat :=
  bif Nat.beq (Nat.mod (Nat.pow g (dl p g t)) p) t then
    Nat.mod (Nat.shiftRight (BASE p g L o) (dl p g t)) (Nat.pow 2 (Nat.sub p 1))
  else 0

def REPl (p : Nat) : Nat := rep p 128
def ONESl (p : Nat) : Nat := Nat.mul (REPl p) (Nat.sub (Nat.pow 2 (Nat.sub p 1)) 1)
def GUARDl (p : Nat) : Nat := Nat.mul (REPl p) (Nat.pow 2 (Nat.sub p 1))

/-- The blocks `q < 128` with bit `i` of `q` equal to `b`, filled with `c`. -/
def SEL (p c b i : Nat) : Nat :=
  slotsR p (fun q => bif Nat.beq (Nat.mod (Nat.shiftRight q i) 2) b then c else 0) 128

/-- Block `q`: the row of `t` with offset `o0` (bit `i` of `q` clear) or `o1` (bit set). -/
def V (p g L o0 o1 t i : Nat) : Nat :=
  Nat.lor
    (Nat.land (Nat.mul (rowl p g L o0 t) (REPl p)) (SEL p (Nat.sub (Nat.pow 2 (Nat.sub p 1)) 1) 0 i))
    (Nat.land (Nat.mul (rowl p g L o1 t) (REPl p)) (SEL p (Nat.sub (Nat.pow 2 (Nat.sub p 1)) 1) 1 i))

/-- AND of the `V`s of the residues `ts` with known classes `ds` mod `L / 2`, positions from `i`. -/
def andV (p g L β : Nat) (ts ds : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => List Nat → Nat → Nat) (fun _ _ => ONESl p)
    (fun t _ ih ds i => List.rec (motive := fun _ => Nat) (ONESl p)
      (fun d ds' _ => Nat.land
        (V p g L (Nat.mod (Nat.mul β d) L) (Nat.mod (Nat.mul β (Nat.add d (Nat.div L 2))) L) t i)
        (ih ds' (Nat.succ i))) ds) ts ds i

/-- Guard bit of block `q` set iff block `q` of `X` is not zero. -/
def NZ (p X : Nat) : Nat := Nat.land (Nat.add X (ONESl p)) (GUARDl p)

def bit (q i : Nat) : Nat := Nat.mod (Nat.shiftRight q i) 2

/-- Parity patterns (bit `i` = parity of entry `i`) with one to five even entries. -/
def VALID2 (p : Nat) : Nat :=
  slotsR p (fun q => bif (Nat.ble 2 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bit q 0)
      (bit q 1)) (bit q 2)) (bit q 3)) (bit q 4)) (bit q 5)) (bit q 6)) &&
    Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bit q 0)
      (bit q 1)) (bit q 2)) (bit q 3)) (bit q 4)) (bit q 5)) (bit q 6)) 6)
    then Nat.pow 2 (Nat.sub p 1) else 0) 128

def vzs (p z i acc : Nat) : Nat :=
  bif Nat.beq (bit z i) 1 then Nat.land acc (SEL p (Nat.pow 2 (Nat.sub p 1)) 1 i) else acc

/-- Guard bits of the blocks `q` with bit `i` clear for some `i < 7` with bit `i` of `z` set. -/
def VZ (p z : Nat) : Nat :=
  Nat.xor (GUARDl p)
    (vzs p z 6 (vzs p z 5 (vzs p z 4 (vzs p z 3 (vzs p z 2 (vzs p z 1 (vzs p z 0 (GUARDl p))))))))

def dg (q b i : Nat) (acc : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) (0 :: acc) (fun m _ => Nat.succ m :: acc)
    (Nat.add (bit q i) (Nat.mul 2 (bit b i)))

/-- The digits `bit q i + 2 * bit b i`, `i < 7`, as literals. -/
def digs (q b : Nat) : List Nat :=
  dg q b 0 (dg q b 1 (dg q b 2 (dg q b 3 (dg q b 4 (dg q b 5 (dg q b 6 []))))))

def lift8 (p g : Nat) (ts : List Nat) (q b : Nat) : Bool :=
  Nat.beq (Nat.land (VZ p (Nat.sub 127 (Nat.lor q b)))
    (Nat.lor (NZ p (andV p g 8 1 ts (digs q b) 0)) (NZ p (andV p g 8 3 ts (digs q b) 0))))
    (VZ p (Nat.sub 127 (Nat.lor q b)))

def lift4 (p g : Nat) (ts : List Nat) (q : Nat) : Bool :=
  allLow (Nat.pow 2 (Nat.mul p 128))
    (fun vz => Nat.rec (motive := fun _ => Bool) (lift8 p g ts q 0)
      (fun m _ => lift8 p g ts q (Nat.succ m)) (idx p (Nat.div vz (Nat.pow 2 (Nat.sub p 1))))) 129
    (Nat.xor (VZ p (Nat.sub 127 q))
      (Nat.land (VZ p (Nat.sub 127 q)) (NZ p (andV p g 4 1 ts (digs q 0) 0))))

def liftCheck (p g : Nat) (ts : List Nat) : Bool :=
  allLow (Nat.pow 2 (Nat.mul p 128))
    (fun vz => Nat.rec (motive := fun _ => Bool) (lift4 p g ts 0)
      (fun m _ => lift4 p g ts (Nat.succ m)) (idx p (Nat.div vz (Nat.pow 2 (Nat.sub p 1))))) 129
    (Nat.xor (VALID2 p) (Nat.land (VALID2 p) (NZ p (andV p g 2 1 ts [0, 0, 0, 0, 0, 0, 0] 0))))

/- ## The search -/

/-- Row `x` of the pair test: every `y` outside `F` whose block is zero passes the lift check. -/
def rowchk (p g : Nat) (ch : List Nat) (U x F : Nat) : Bool :=
  bif Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul (Nat.land U (R p x)) (REPH p)) (RALL p)) (ONESH p))
      (GUARDH p)) (GUARDH p) then true
  else allLow (Nat.pow 2 (Nat.mul (ww p) (hh p)))
    (fun vz => Nat.rec (motive := fun _ => Bool) false
      (fun m _ => bif Nat.beq (Nat.land F (Nat.pow 2 (Nat.succ m))) 0 then
          liftCheck p g (Nat.succ m :: x :: ch) else true)
      (Nat.succ (idx (ww p) (Nat.div vz (Nat.pow 2 (dd p))))))
    (Nat.succ (hh p))
    (Nat.xor (Nat.land (Nat.add (Nat.land (Nat.mul (Nat.land U (R p x)) (REPH p)) (RALL p)) (ONESH p))
      (GUARDH p)) (GUARDH p))

/-- Two residues left: the pair test, then row by row if it finds a zero block. -/
def node4 (p g : Nat) (ch : List Nat) (U F : Nat) : Bool :=
  bif Nat.beq U 0 then false else
  Nat.rec (motive := fun _ => Bool) false
    (fun m _ =>
      bif Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p (Nat.succ m))) (PT p (Nat.succ m)))
        (ONESv p (Nat.succ m))) (GUARDv p (Nat.succ m))) (GUARDv p (Nat.succ m)) then true
      else iter (rowchk p g ch U) (cl p (Nat.succ m)) F)
    (Nat.gcd U (BIG p))

/-- Branch on the residues that are bad at the lowest time left in `U`. -/
def node (p : Nat) (sub : List Nat → Nat → Nat → Bool) (ch : List Nat) (U F : Nat) : Bool :=
  bif Nat.beq U 0 then false else
  Nat.rec (motive := fun _ => Bool) false
    (fun m _ => iter (fun x F => sub (x :: ch) (Nat.land U (R p x)) F) (cl p (Nat.succ m)) F)
    (Nat.gcd U (BIG p))

def node1 (p g : Nat) : List Nat → Nat → Nat → Bool := node p (node p (node p (node4 p g)))

def rootLoop (p g lo n cnt x F : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ ih x' F => Nat.rec (motive := fun _ => Bool) false
      (fun m _ =>
        bif Nat.beq (Nat.mod (R p (Nat.succ m)) 2) 1 then ih (Nat.succ (Nat.succ m)) F
        else bif Nat.ble lo (Nat.succ m) && Nat.blt (Nat.succ m) (Nat.add lo n) then
          (bif node1 p g [Nat.succ m, 1] (Nat.land (R p 1) (R p (Nat.succ m))) F then
            ih (Nat.succ (Nat.succ m)) (Nat.lor F (Nat.pow 2 (Nat.succ m))) else false)
        else ih (Nat.succ (Nat.succ m)) (Nat.lor F (Nat.pow 2 (Nat.succ m)))) x')
    cnt x F

/-- The tuples whose smallest residue that is bad at the first time lies in `[lo, lo + n)`. -/
def root (p g lo n : Nat) : Bool :=
  Nat.beq (Nat.mod (R p 1) 2) 1 && rootLoop p g lo n (hh p) 1 0

/- ## Bit lemmas -/

theorem bitsR_succ (f : ℕ → Bool) (n : ℕ) :
    bitsR f (n + 1) = bitsR f n + (bif f n then 2 ^ n else 0) := rfl

theorem bitsR_lt (f : ℕ → Bool) (n : ℕ) : bitsR f n < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [bitsR_succ, pow_succ]
    cases f n
    · simp only [cond_false]; omega
    · simp only [cond_true]; omega

theorem testBit_bitsR (f : ℕ → Bool) (n s : ℕ) :
    (bitsR f n).testBit s = (decide (s < n) && f s) := by
  induction n with
  | zero =>
    have : bitsR f 0 = 0 := rfl
    simp [this]
  | succ n ih =>
    have hlt := bitsR_lt f n
    have e : bitsR f (n + 1) = 2 ^ n * (bif f n then 1 else 0) + bitsR f n := by
      rw [bitsR_succ]; cases f n <;> simp [Nat.add_comm]
    rw [e, Nat.testBit_two_pow_mul_add _ hlt, ih]
    by_cases h : s < n
    · simp [h, Nat.lt_succ_of_lt h]
    · rcases Nat.eq_or_lt_of_le (not_lt.mp h) with h1 | h1
      · subst h1; cases f n <;> simp
      · have h3 : ¬ s < n + 1 := by omega
        have h4 : (bif f n then 1 else 0 : ℕ).testBit (s - n) = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 ^ 1 ≤ 2 ^ (s - n) := Nat.pow_le_pow_right (by norm_num) (by omega)
          cases f n <;> simp <;> omega
        simp [h, h3, h4]

theorem slotsR_succ (W : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    slotsR W f (n + 1) = slotsR W f n + f n * 2 ^ (W * n) := rfl

theorem slotsR_lt {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) :
    slotsR W f n < 2 ^ (W * n) := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f n + 1 ≤ 2 ^ W := hf n (by omega)
    have h3 : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [slotsR_succ, h3]
    calc slotsR W f n + f n * 2 ^ (W * n) < 2 ^ (W * n) + f n * 2 ^ (W * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (W * n) := by ring
      _ ≤ 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_right _ h2

theorem testBit_slotsR {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) (i r : ℕ)
    (hi : i < n) (hr : r < W) : (slotsR W f n).testBit (W * i + r) = (f i).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := slotsR_lt (fun a (ha : a < n) => hf a (by omega))
    rw [slotsR_succ, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_or_ge i n with h | h
    · have h4 : W * (i + 1) ≤ W * n := Nat.mul_le_mul_left W h
      have : W * i + r < W * n := by rw [Nat.mul_add, Nat.mul_one] at h4; omega
      rw [if_pos this, ih (fun a ha => hf a (by omega)) h]
    · have hn : i = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem testBit_slotsR_ge {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) (j : ℕ)
    (hj : W * n ≤ j) : (slotsR W f n).testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (slotsR_lt hf) (Nat.pow_le_pow_right (by norm_num) hj))

theorem slotsR_const_mul (W c n : ℕ) :
    slotsR W (fun _ => c) n = c * slotsR W (fun _ => 1) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slotsR_succ, slotsR_succ, ih]; ring

theorem slotsR_add (W : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    slotsR W f n + slotsR W g n = slotsR W (fun a => f a + g a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slotsR_succ, slotsR_succ, slotsR_succ, ← ih]; ring

theorem rep_eq (W n : ℕ) (hW : 0 < W) : rep W n = slotsR W (fun _ => 1) n := by
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have key : slotsR W (fun _ => 1) n * (2 ^ W - 1) = 2 ^ (W * n) - 1 := by
    induction n with
    | zero =>
      show 0 * (2 ^ W - 1) = 2 ^ (W * 0) - 1
      simp
    | succ n ih =>
      have h1 : 1 ≤ 2 ^ (W * n) := Nat.one_le_two_pow
      have h3 : 2 ^ (W * (n + 1)) = 2 ^ (W * n) * 2 ^ W := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have h4 : 2 ^ (W * n) * (2 ^ W - 1) = 2 ^ (W * n) * 2 ^ W - 2 ^ (W * n) := by
        rw [Nat.mul_sub, Nat.mul_one]
      have h5 : 2 ^ (W * n) ≤ 2 ^ (W * n) * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
      rw [slotsR_succ, Nat.add_mul, ih, Nat.one_mul, h4, h3]
      omega
  show (2 ^ (W * n) - 1) / (2 ^ W - 1) = _
  rw [← key]
  exact Nat.mul_div_cancel _ (by omega)

theorem mul_rep (W n c : ℕ) (hW : 0 < W) : c * rep W n = slotsR W (fun _ => c) n := by
  rw [rep_eq W n hW, slotsR_const_mul W c n]

theorem testBit_mul_rep {W n c : ℕ} (hW : 0 < W) (hc : c < 2 ^ W) (i r : ℕ) (hi : i < n)
    (hr : r < W) : (c * rep W n).testBit (W * i + r) = c.testBit r := by
  rw [mul_rep _ _ _ hW]
  exact testBit_slotsR (fun _ _ => hc) i r hi hr

theorem mul_rep_lt {W n c : ℕ} (hW : 0 < W) (hc : c < 2 ^ W) : c * rep W n < 2 ^ (W * n) := by
  rw [mul_rep _ _ _ hW]
  exact slotsR_lt (fun _ _ => hc)

theorem block_decomp (W n X : ℕ) (hW : 0 < W) (hX : X < 2 ^ (W * n)) :
    X = slotsR W (fun b => (X >>> (W * b)) % 2 ^ W) n := by
  have hf : ∀ i < n, (fun b => (X >>> (W * b)) % 2 ^ W) i < 2 ^ W :=
    fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos W)
  apply Nat.eq_of_testBit_eq
  intro j
  rcases Nat.lt_or_ge j (W * n) with h | h
  · have hb : j / W < n := (Nat.div_lt_iff_lt_mul hW).mpr (by rwa [Nat.mul_comm] at h)
    have h1 := testBit_slotsR hf (j / W) (j % W) hb (Nat.mod_lt _ hW)
    rw [Nat.div_add_mod] at h1
    rw [h1, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.div_add_mod]
    simp [Nat.mod_lt _ hW]
  · rw [testBit_slotsR_ge hf j h]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) h))

/-- Zero detection: if adding `2^D - 1` to every block sets the guard bit of block `b`, that block
is not zero. -/
theorem nz_block {D n X : ℕ} (hX : X < 2 ^ ((D + 1) * n))
    (hg : ∀ b < n, X.testBit ((D + 1) * b + D) = false) {b : ℕ} (hb : b < n)
    (h : (X + rep (D + 1) n * (2 ^ D - 1)).testBit ((D + 1) * b + D) = true) :
    ∃ r < D, X.testBit ((D + 1) * b + r) = true := by
  have hW : 0 < D + 1 := Nat.succ_pos D
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun b => (X >>> ((D + 1) * b)) % 2 ^ (D + 1) := ⟨_, rfl⟩
  have hfb : ∀ a r, r < D + 1 → (f a).testBit r = X.testBit ((D + 1) * a + r) := by
    intro a r hr
    rw [hf]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hr, decide_true, Bool.true_and]
  have hflt : ∀ a < n, f a < 2 ^ D := by
    intro a ha
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with h1 | h1
    · rw [← h1, hfb a D (by omega)]; exact hg a ha
    · apply Nat.testBit_lt_two_pow
      have h2 : f a < 2 ^ (D + 1) := by rw [hf]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h1)
  have hXeq : X = slotsR (D + 1) f n := by rw [hf]; exact block_decomp _ _ _ hW hX
  have hpos : 0 < 2 ^ D := Nat.two_pow_pos D
  have hsum : X + rep (D + 1) n * (2 ^ D - 1) = slotsR (D + 1) (fun a => f a + (2 ^ D - 1)) n := by
    rw [Nat.mul_comm, mul_rep _ _ _ hW, ← slotsR_add, ← hXeq]
  have hbd : ∀ a < n, (fun a => f a + (2 ^ D - 1)) a < 2 ^ (D + 1) := by
    intro a ha
    have := hflt a ha
    rw [pow_succ]
    show f a + (2 ^ D - 1) < 2 ^ D * 2
    omega
  rw [hsum, testBit_slotsR hbd b D hb (by omega)] at h
  have hne : f b ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_add, Nat.testBit_lt_two_pow (by omega : 2 ^ D - 1 < 2 ^ D)] at h
    cases h
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero hne
  have hrD : r < D := by
    by_contra hc
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hflt b hb)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))
    rw [this] at hr
    cases hr
  exact ⟨r, hrD, by rw [← hfb b r (by omega)]; exact hr⟩

theorem testBit_guard {D n b : ℕ} (hb : b < n) :
    (rep (D + 1) n * 2 ^ D).testBit ((D + 1) * b + D) = true := by
  rw [Nat.mul_comm, testBit_mul_rep (Nat.succ_pos D) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    b D hb (by omega), Nat.testBit_two_pow_self]

/-- The lowest set bit, by a gcd with a power of two. -/
theorem lowbit {Z N : ℕ} (hZ : Z ≠ 0) (hlt : Z < 2 ^ N) :
    ∃ r < N, Nat.gcd Z (2 ^ N) = 2 ^ r ∧ Z.testBit r = true := by
  obtain ⟨r, hr, hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right Z (2 ^ N))
  have hdz : 2 ^ r ∣ Z := hg ▸ Nat.gcd_dvd_left Z (2 ^ N)
  have hrN : r < N := by
    rcases Nat.lt_or_ge r N with h | h
    · exact h
    · have : r = N := le_antisymm hr h
      subst this
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hZ) hdz) (not_le.mpr hlt)
  refine ⟨r, hrN, hg, ?_⟩
  obtain ⟨q, hq⟩ := hdz
  have hq2 : q % 2 = 1 := by
    by_contra hc
    have hq0 : q % 2 = 0 := by omega
    obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero hq0
    have h1 : 2 ^ (r + 1) ∣ Z := ⟨q', by rw [hq, hq', pow_succ]; ring⟩
    have h2 : 2 ^ (r + 1) ∣ 2 ^ N := Nat.pow_dvd_pow 2 (by omega)
    have h3 : 2 ^ (r + 1) ∣ 2 ^ r := hg ▸ Nat.dvd_gcd h1 h2
    have h4 := Nat.le_of_dvd (Nat.two_pow_pos r) h3
    rw [pow_succ] at h4
    have : 0 < 2 ^ r := Nat.two_pow_pos r
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
  simp [hq2]

theorem allLow_zero (BIG : ℕ) (f : ℕ → Bool) (Z : ℕ) : allLow BIG f 0 Z = Nat.beq Z 0 := rfl

theorem allLow_succ (BIG : ℕ) (f : ℕ → Bool) (fuel Z : ℕ) :
    allLow BIG f (fuel + 1) Z = (bif Nat.beq Z 0 then true else
      Nat.rec (motive := fun _ => Bool) false
        (fun m _ => bif f (Nat.succ m) then allLow BIG f fuel (Nat.xor Z (Nat.succ m)) else false)
        (Nat.gcd Z BIG)) := rfl

theorem beq_zero_false {Z : ℕ} (hZ : Z ≠ 0) : Nat.beq Z 0 = false := by
  cases h : Nat.beq Z 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h) hZ

theorem allLow_spec {N : ℕ} {f : ℕ → Bool} : ∀ (fuel Z : ℕ), allLow (2 ^ N) f fuel Z = true →
    Z < 2 ^ N → ∀ i, Z.testBit i = true → f (2 ^ i) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro Z h _ i hi
    rw [allLow_zero] at h
    have : Z = 0 := Nat.eq_of_beq_eq_true h
    subst this
    simp at hi
  | succ fuel ih =>
    intro Z h hlt i hi
    rw [allLow_succ] at h
    have hZ : Z ≠ 0 := by
      rintro rfl
      simp at hi
    rw [beq_zero_false hZ, cond_false] at h
    obtain ⟨r, hrN, hg, hbit⟩ := lowbit hZ hlt
    rw [hg] at h
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ r = m + 1 := ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩
    rw [hm] at h
    change (bif f (m + 1) then allLow (2 ^ N) f fuel (Nat.xor Z (m + 1)) else false) = true at h
    rw [← hm] at h
    cases hf : f (2 ^ r) with
    | false => rw [hf] at h; cases h
    | true =>
      rw [hf, cond_true] at h
      by_cases hir : i = r
      · subst hir; exact hf
      · apply ih _ h (Nat.xor_lt_two_pow hlt (Nat.pow_lt_pow_right (by norm_num) hrN)) i
        show (Z ^^^ 2 ^ r).testBit i = true
        rw [Nat.testBit_xor, hi, Nat.testBit_two_pow]
        simp [Ne.symm hir]

/-- The exponent of a power of `2^W`, by a reduction modulo `(2^W - 1)^2`. -/
theorem idx_pow (W k : ℕ) (hW : 2 ≤ W) (hk : k + 1 < 2 ^ W) : idx W ((2 ^ W) ^ k) = k := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ W = c + 1 := ⟨2 ^ W - 1, by have := Nat.two_pow_pos W; omega⟩
  have key : ∀ k, ∃ q, (c + 1) ^ k = q * (c * c) + (1 + k * c) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨q * (c + 1) + k, by rw [pow_succ, hq]; ring⟩
  obtain ⟨q, hq⟩ := key k
  have hkc : k < c := by omega
  have hc2 : 2 ≤ c := by
    have : 2 ^ 2 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    omega
  have hlt : 1 + k * c < c * c := by
    have h1 : (k + 1) * c ≤ c * c := Nat.mul_le_mul_right c hkc
    have h2 : (k + 1) * c = k * c + c := by ring
    omega
  have hcpos : 0 < c := by omega
  show ((2 ^ W) ^ k % ((2 ^ W - 1) * (2 ^ W - 1)) - 1) / (2 ^ W - 1) = k
  rw [hc, Nat.add_sub_cancel, hq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hcpos]

theorem scan_succ (W n m C : ℕ) :
    scan W (n + 1) (m + 1) C = (bif Nat.beq (C % 2) 1 then
      (m + 1) :: scan W n (m + 2) (C >>> W) else scan W n (m + 2) (C >>> W)) := rfl

theorem mem_scan (W : ℕ) : ∀ n y C, 1 ≤ y → ∀ i < n, C.testBit (W * i) = true →
    y + i ∈ scan W n y C := by
  intro n
  induction n with
  | zero => intro y C _ i hi; omega
  | succ n ih =>
    intro y C hy i hi hbit
    obtain ⟨m, rfl⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
    rw [scan_succ]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have h1 : C % 2 = 1 := by
        rw [Nat.mul_zero, Nat.testBit_zero] at hbit
        simpa using hbit
      have h2 : Nat.beq (C % 2) 1 = true := by rw [h1]; rfl
      rw [h2]
      simp
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h2 : (C >>> W).testBit (W * i') = true := by
        rw [Nat.testBit_shiftRight, ← hbit]
        congr 1
        ring
      have h3 := ih (m + 2) (C >>> W) (by omega) i' (by omega) h2
      have e : m + 1 + (i' + 1) = m + 2 + i' := by omega
      rw [e]
      cases Nat.beq (C % 2) 1
      · exact h3
      · exact List.mem_cons_of_mem _ h3

theorem slotsL_cons (S v : ℕ) (vs : List ℕ) : slotsL S (v :: vs) = v + 2 ^ S * slotsL S vs := rfl

theorem slotsL_lt (S : ℕ) : ∀ l : List ℕ, (∀ v ∈ l, v < 2 ^ S) → slotsL S l < 2 ^ (S * l.length) := by
  intro l
  induction l with
  | nil => intro _; exact Nat.one_pos
  | cons v vs ih =>
    intro h
    have h1 := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have h2 : v < 2 ^ S := h v (List.mem_cons_self ..)
    have h3 : 2 ^ (S * (vs.length + 1)) = 2 ^ S * 2 ^ (S * vs.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [slotsL_cons, List.length_cons, h3]
    calc v + 2 ^ S * slotsL S vs < 2 ^ S + 2 ^ S * slotsL S vs := Nat.add_lt_add_right h2 _
      _ = 2 ^ S * (slotsL S vs + 1) := by ring
      _ ≤ 2 ^ S * 2 ^ (S * vs.length) := Nat.mul_le_mul_left _ h1

theorem testBit_slotsL (S : ℕ) : ∀ (l : List ℕ), (∀ v ∈ l, v < 2 ^ S) → ∀ j r, j < l.length →
    r < S → (slotsL S l).testBit (S * j + r) = (l.getD j 0).testBit r := by
  intro l
  induction l with
  | nil => intro _ j r hj; simp at hj
  | cons v vs ih =>
    intro h j r hj hr
    have h2 : v < 2 ^ S := h v (List.mem_cons_self ..)
    rw [slotsL_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ h2]
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      rw [Nat.mul_zero, Nat.zero_add, if_pos hr]
      rfl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have e : S * (j' + 1) + r - S = S * j' + r := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hge : ¬ S * (j' + 1) + r < S := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [if_neg hge, e, ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) j' r
        (by simpa using hj) hr]
      rfl

theorem and_pow_eq_zero_iff (F x : ℕ) : F &&& 2 ^ x = 0 ↔ F.testBit x = false := by
  constructor
  · intro h
    have := congrArg (fun z => z.testBit x) h
    simpa using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : x = j
    · subst hj; simp [h]
    · simp [hj]

theorem iter_cons (sub : ℕ → ℕ → Bool) (x : ℕ) (xs : List ℕ) (F : ℕ) :
    iter sub (x :: xs) F = (bif Nat.beq (Nat.land F (Nat.pow 2 x)) 0 then
      (bif sub x F then iter sub xs (Nat.lor F (Nat.pow 2 x)) else false) else iter sub xs F) := rfl

/-- `iter` reaches the first entry of `l` with the property `P`, with a set `F'` that still avoids
`P`. -/
theorem iter_sound {sub : ℕ → ℕ → Bool} {P : ℕ → Prop} : ∀ (l : List ℕ) (F : ℕ),
    iter sub l F = true → (∃ x ∈ l, P x) → (∀ x, P x → F.testBit x = false) →
    ∃ x F', P x ∧ sub x F' = true ∧ ∀ z, P z → F'.testBit z = false := by
  intro l
  induction l with
  | nil =>
    intro F _ hex
    obtain ⟨x, hx, _⟩ := hex
    simp at hx
  | cons x xs ih =>
    intro F h hex hF
    rw [iter_cons] at h
    by_cases hx : F.testBit x = true
    · have hb : Nat.beq (Nat.land F (Nat.pow 2 x)) 0 = false := by
        apply beq_zero_false
        intro h0
        have := (and_pow_eq_zero_iff F x).1 h0
        rw [this] at hx
        cases hx
      rw [hb, cond_false] at h
      have hnP : ¬ P x := fun hp => by rw [hF x hp] at hx; cases hx
      obtain ⟨z, hz, hPz⟩ := hex
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact absurd hPz hnP
      · exact ih F h ⟨z, hz', hPz⟩ hF
    · have hx' : F.testBit x = false := by simpa using hx
      have hb : Nat.beq (Nat.land F (Nat.pow 2 x)) 0 = true := by
        have h0 : F &&& 2 ^ x = 0 := (and_pow_eq_zero_iff F x).2 hx'
        show Nat.beq (F &&& 2 ^ x) 0 = true
        rw [h0]
        rfl
      rw [hb, cond_true] at h
      cases hs : sub x F with
      | false => rw [hs] at h; cases h
      | true =>
        rw [hs, cond_true] at h
        by_cases hP : P x
        · exact ⟨x, F, hP, hs, hF⟩
        · obtain ⟨z, hz, hPz⟩ := hex
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact absurd hPz hP
          · refine ih _ h ⟨z, hz', hPz⟩ (fun w hw => ?_)
            show (F ||| 2 ^ x).testBit w = false
            rw [Nat.testBit_or, hF w hw, Nat.testBit_two_pow]
            have : x ≠ w := fun e => hP (e ▸ hw)
            simp [this]

/- ## Soundness of the search -/

/-- The runner with speed `y` is lonely at the time `s / (8p)`. -/
def In (p s y : ℕ) : Prop := p ≤ s * y % (8 * p) ∧ s * y % (8 * p) ≤ 7 * p

/-- Two odd lifts and a lift divisible by 8. -/
def Cond (ys : List ℕ) : Prop := 2 ≤ (ys.map (· % 2)).sum ∧ ∃ y ∈ ys, y % 8 = 0

def Goal (p : ℕ) (ys : List ℕ) : Prop := Cond ys → ∃ s, ∀ y ∈ ys, In p s y

theorem Goal_perm {p : ℕ} {l l' : List ℕ} (h : l.Perm l') (hg : Goal p l) : Goal p l' := by
  intro hc
  have hc' : Cond l := by
    refine ⟨?_, ?_⟩
    · rw [(h.map (· % 2)).sum_eq]; exact hc.1
    · obtain ⟨y, hy, h8⟩ := hc.2; exact ⟨y, h.mem_iff.mpr hy, h8⟩
  obtain ⟨s, hs⟩ := hg hc'
  exact ⟨s, fun y hy => hs y (h.mem_iff.mpr hy)⟩

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 8 * (s * a % p) ∧ 8 * (s * a % p) ≤ 7 * p := by
  show (Nat.ble p (8 * (s * a % p)) && Nat.ble (8 * (s * a % p)) (7 * p)) = true ↔ _
  simp [Nat.ble_eq]

theorem good_In {p a s y : ℕ} (h : good p a s = true) (hy : y % p = a) : In p (8 * s) y := by
  obtain ⟨h1, h2⟩ := good_iff.mp h
  have e1 : 8 * s * y % (8 * p) = 8 * (s * y % p) := by rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have e2 : s * y % p = s * a % p := by rw [← hy, Nat.mul_mod_mod]
  unfold In
  rw [e1, e2]
  exact ⟨h1, h2⟩

theorem dd_def (p : ℕ) : dd p = p / 2 - (p - 1) / 8 := rfl

theorem R_def (p a : ℕ) : R p a = bitsR (good p a) (p / 2 + 1) >>> ((p - 1) / 8 + 1) := rfl

theorem testBit_R (p a r : ℕ) : (R p a).testBit r =
    (decide ((p - 1) / 8 + 1 + r < p / 2 + 1) && good p a ((p - 1) / 8 + 1 + r)) := by
  rw [R_def, Nat.testBit_shiftRight, testBit_bitsR]

theorem R_lt (p a : ℕ) : R p a < 2 ^ dd p := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_R]
  have : ¬ ((p - 1) / 8 + 1 + i < p / 2 + 1) := by rw [dd_def] at hi; omega
  simp [this]

theorem R_lt' (p a : ℕ) : R p a < 2 ^ (dd p + 1) :=
  lt_trans (R_lt p a) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

theorem good_of_R {p a r : ℕ} (h : (R p a).testBit r = true) :
    good p a ((p - 1) / 8 + 1 + r) = true := by
  rw [testBit_R, Bool.and_eq_true] at h
  exact h.2

theorem RALL_def (p : ℕ) : RALL p = slotsR (dd p + 1) (fun i => R p (i + 1)) (p / 2) := rfl

theorem testBit_RALL (p i r : ℕ) (hi : i < p / 2) (hr : r < dd p + 1) :
    (RALL p).testBit ((dd p + 1) * i + r) = (R p (i + 1)).testBit r := by
  rw [RALL_def]
  exact testBit_slotsR (fun a _ => R_lt' p (a + 1)) i r hi hr

theorem RALL_lt (p : ℕ) : RALL p < 2 ^ ((dd p + 1) * (p / 2)) := by
  rw [RALL_def]
  exact slotsR_lt (fun a _ => R_lt' p (a + 1))

theorem REPH_def (p : ℕ) : REPH p = rep (dd p + 1) (p / 2) := rfl

theorem cl_def (p v : ℕ) :
    cl p v = scan (dd p + 1) (p / 2) 1 (REPH p ^^^ ((RALL p / v) &&& REPH p)) := rfl

theorem mem_cl {p r x : ℕ} (hr : r < dd p) (hx1 : 1 ≤ x) (hxh : x ≤ p / 2)
    (hbad : (R p x).testBit r = false) : x ∈ cl p (2 ^ r) := by
  rw [cl_def]
  have hrep : (REPH p).testBit ((dd p + 1) * (x - 1)) = true := by
    have h1 := testBit_mul_rep (W := dd p + 1) (n := p / 2) (c := 1) (Nat.succ_pos _)
      (Nat.one_lt_two_pow (by omega)) (x - 1) 0 (by omega) (Nat.succ_pos _)
    rw [Nat.one_mul] at h1
    rw [REPH_def]
    exact h1
  have hrall : (RALL p / 2 ^ r).testBit ((dd p + 1) * (x - 1)) = false := by
    rw [Nat.testBit_div_two_pow, testBit_RALL p (x - 1) r (by omega) (by omega),
      show x - 1 + 1 = x by omega]
    exact hbad
  have h := mem_scan (dd p + 1) (p / 2) 1 (REPH p ^^^ ((RALL p / 2 ^ r) &&& REPH p)) le_rfl (x - 1)
    (by omega) (by rw [Nat.testBit_xor, Nat.testBit_and, hrep, hrall]; rfl)
  rwa [show 1 + (x - 1) = x by omega] at h

/-- A set guard bit after the addition gives a common bit of `U` and of block `b` of `P`. -/
theorem block_nz {D n U P : ℕ} (hU : U < 2 ^ D) {b : ℕ} (hb : b < n)
    (h : (((U * rep (D + 1) n) &&& P) + rep (D + 1) n * (2 ^ D - 1)).testBit ((D + 1) * b + D) = true) :
    ∃ r < D, U.testBit r = true ∧ P.testBit ((D + 1) * b + r) = true := by
  have hU' : U < 2 ^ (D + 1) :=
    lt_trans hU (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  have hX : (U * rep (D + 1) n) &&& P < 2 ^ ((D + 1) * n) :=
    lt_of_le_of_lt Nat.and_le_left (mul_rep_lt (Nat.succ_pos D) hU')
  have hg : ∀ b' < n, ((U * rep (D + 1) n) &&& P).testBit ((D + 1) * b' + D) = false := by
    intro b' hb'
    rw [Nat.testBit_and, testBit_mul_rep (Nat.succ_pos D) hU' b' D hb' (Nat.lt_succ_self D),
      Nat.testBit_lt_two_pow hU]
    rfl
  obtain ⟨r, hr, hbit⟩ := nz_block hX hg hb h
  rw [Nat.testBit_and, testBit_mul_rep (Nat.succ_pos D) hU' b r hb (by omega),
    Bool.and_eq_true] at hbit
  exact ⟨r, hr, hbit.1, hbit.2⟩

theorem PT_def (p v : ℕ) :
    PT p v = slotsL ((dd p + 1) * (p / 2)) ((cl p v).map (rowvec p)) := rfl
theorem rowvec_def (p x : ℕ) : rowvec p x = (R p x * REPH p) &&& RALL p := rfl
theorem REPv_def (p v : ℕ) : REPv p v = rep (dd p + 1) ((cl p v).length * (p / 2)) := rfl
theorem ONESv_def (p v : ℕ) : ONESv p v = REPv p v * (2 ^ dd p - 1) := rfl
theorem GUARDv_def (p v : ℕ) : GUARDv p v = REPv p v * 2 ^ dd p := rfl
theorem ONESH_def (p : ℕ) : ONESH p = REPH p * (2 ^ dd p - 1) := rfl
theorem GUARDH_def (p : ℕ) : GUARDH p = REPH p * 2 ^ dd p := rfl

theorem testBit_rowvec (p x i r : ℕ) (hi : i < p / 2) (hr : r < dd p + 1) :
    (rowvec p x).testBit ((dd p + 1) * i + r) = ((R p x).testBit r && (R p (i + 1)).testBit r) := by
  rw [rowvec_def, Nat.testBit_and, REPH_def,
    testBit_mul_rep (Nat.succ_pos _) (R_lt' p x) i r hi hr, testBit_RALL p i r hi hr]

theorem rowvec_lt (p x : ℕ) : rowvec p x < 2 ^ ((dd p + 1) * (p / 2)) :=
  lt_of_le_of_lt Nat.and_le_right (RALL_lt p)

/-- The pair test: if no block is zero, every pair `(x, i + 1)` with `x` in the list shares a time
with `U`. -/
theorem fast_sound {p v U : ℕ} (hU : U < 2 ^ dd p)
    (h : Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p v)) (PT p v)) (ONESv p v))
      (GUARDv p v)) (GUARDv p v) = true) :
    ∀ x ∈ cl p v, ∀ i < p / 2, ∃ r < dd p, U.testBit r = true ∧ (R p x).testBit r = true ∧
      (R p (i + 1)).testBit r = true := by
  intro x hx i hi
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
  have heq : (((U * REPv p v) &&& PT p v) + ONESv p v) &&& GUARDv p v = GUARDv p v :=
    Nat.eq_of_beq_eq_true h
  have hb : j * (p / 2) + i < (cl p v).length * (p / 2) := by
    have h1 : (j + 1) * (p / 2) ≤ (cl p v).length * (p / 2) := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hbit := congrArg (fun z => z.testBit ((dd p + 1) * (j * (p / 2) + i) + dd p)) heq
  simp only [Nat.testBit_and] at hbit
  have hG : (GUARDv p v).testBit ((dd p + 1) * (j * (p / 2) + i) + dd p) = true := by
    rw [GUARDv_def, REPv_def]
    exact testBit_guard hb
  rw [hG, Bool.and_true, ONESv_def, REPv_def] at hbit
  obtain ⟨r, hr, hUr, hPr⟩ := block_nz hU hb hbit
  refine ⟨r, hr, hUr, ?_⟩
  have e : (dd p + 1) * (j * (p / 2) + i) + r =
      (dd p + 1) * (p / 2) * j + ((dd p + 1) * i + r) := by ring
  have hlt : (dd p + 1) * i + r < (dd p + 1) * (p / 2) := by
    have h1 : (dd p + 1) * (i + 1) ≤ (dd p + 1) * (p / 2) := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  have hjm : j < ((cl p v).map (rowvec p)).length := by simpa using hj
  rw [e, PT_def, testBit_slotsL _ _ (by
      intro w hw
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
      exact rowvec_lt p z) j _ hjm hlt,
    List.getD_eq_getElem _ _ hjm, List.getElem_map, hjx, testBit_rowvec p x i r hi (by omega),
    Bool.and_eq_true] at hPr
  exact hPr

theorem rowchk_def (p g : ℕ) (ch : List ℕ) (U x F : ℕ) : rowchk p g ch U x F =
    (bif Nat.beq (((((U &&& R p x) * REPH p) &&& RALL p) + ONESH p) &&& GUARDH p) (GUARDH p) then true
     else allLow (2 ^ ((dd p + 1) * (p / 2)))
       (fun vz => Nat.rec (motive := fun _ => Bool) false
          (fun m _ => bif Nat.beq (Nat.land F (Nat.pow 2 (Nat.succ m))) 0 then
            liftCheck p g (Nat.succ m :: x :: ch) else true)
          (Nat.succ (idx (dd p + 1) (vz / 2 ^ dd p))))
       (p / 2 + 1)
       ((((((U &&& R p x) * REPH p) &&& RALL p) + ONESH p) &&& GUARDH p) ^^^ GUARDH p)) := rfl

theorem pow_bound (p i : ℕ) (hi : i < p / 2) : i + 1 < 2 ^ (dd p + 1) := by
  have h1 : dd p < 2 ^ dd p := Nat.lt_two_pow_self
  have h2 : 2 ^ (dd p + 1) = 2 * 2 ^ dd p := by rw [pow_succ]; ring
  rw [dd_def] at h1 h2 ⊢
  omega

/-- A row of the pair test: every `i + 1` shares a time with `x` and `U`, or lies in `F`, or passes the
lift check together with `x` and the chosen residues. -/
theorem rowchk_sound {p g : ℕ} {ch : List ℕ} {U x F : ℕ} (hp : 8 ≤ p) (hU : U < 2 ^ dd p)
    (h : rowchk p g ch U x F = true) :
    ∀ i < p / 2, (∃ r < dd p, U.testBit r = true ∧ (R p x).testBit r = true ∧
      (R p (i + 1)).testBit r = true) ∨ F.testBit (i + 1) = true ∨
      liftCheck p g ((i + 1) :: x :: ch) = true := by
  intro i hi
  rw [rowchk_def] at h
  have hU' : U &&& R p x < 2 ^ dd p := lt_of_le_of_lt Nat.and_le_left hU
  obtain ⟨X, hXdef⟩ : ∃ X, X = (((U &&& R p x) * REPH p) &&& RALL p) + ONESH p := ⟨_, rfl⟩
  rw [← hXdef] at h
  by_cases hbit : X.testBit ((dd p + 1) * i + dd p) = true
  · left
    rw [hXdef, ONESH_def, REPH_def] at hbit
    obtain ⟨r, hr, hUr, hPr⟩ := block_nz hU' hi hbit
    rw [testBit_RALL p i r hi (by omega)] at hPr
    rw [Nat.testBit_and, Bool.and_eq_true] at hUr
    exact ⟨r, hr, hUr.1, hUr.2, hPr⟩
  · right
    have hbit' : X.testBit ((dd p + 1) * i + dd p) = false := by simpa using hbit
    have hG : (GUARDH p).testBit ((dd p + 1) * i + dd p) = true := by
      rw [GUARDH_def, REPH_def]
      exact testBit_guard hi
    have hne : Nat.beq (X &&& GUARDH p) (GUARDH p) = false := by
      cases hc : Nat.beq (X &&& GUARDH p) (GUARDH p) with
      | false => rfl
      | true =>
        have h1 := congrArg (fun z => z.testBit ((dd p + 1) * i + dd p)) (Nat.eq_of_beq_eq_true hc)
        simp only [Nat.testBit_and, hbit', hG] at h1
        cases h1
    rw [hne, cond_false] at h
    have hGlt : GUARDH p < 2 ^ ((dd p + 1) * (p / 2)) := by
      rw [GUARDH_def, REPH_def, Nat.mul_comm]
      exact mul_rep_lt (Nat.succ_pos _) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
    have hZlt : (X &&& GUARDH p) ^^^ GUARDH p < 2 ^ ((dd p + 1) * (p / 2)) :=
      Nat.xor_lt_two_pow (lt_of_le_of_lt Nat.and_le_right hGlt) hGlt
    have hZbit : ((X &&& GUARDH p) ^^^ GUARDH p).testBit ((dd p + 1) * i + dd p) = true := by
      rw [Nat.testBit_xor, Nat.testBit_and, hbit', hG]
      rfl
    have hf := allLow_spec _ _ h hZlt _ hZbit
    have e1 : 2 ^ ((dd p + 1) * i + dd p) / 2 ^ dd p = (2 ^ (dd p + 1)) ^ i := by
      rw [Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.pow_mul]
    have hW2 : 2 ≤ dd p + 1 := by rw [dd_def]; omega
    simp only [e1, idx_pow _ _ hW2 (pow_bound p i hi)] at hf
    change (bif Nat.beq (Nat.land F (Nat.pow 2 (i + 1))) 0 then
      liftCheck p g ((i + 1) :: x :: ch) else true) = true at hf
    by_cases hF : F.testBit (i + 1) = true
    · left; exact hF
    · right
      have h0 : F &&& 2 ^ (i + 1) = 0 := (and_pow_eq_zero_iff F (i + 1)).2 (by simpa using hF)
      have hb : Nat.beq (Nat.land F (Nat.pow 2 (i + 1))) 0 = true := by
        show Nat.beq (F &&& 2 ^ (i + 1)) 0 = true
        rw [h0]
        rfl
      rw [hb, cond_true] at hf
      exact hf

/-- The lift check is sound for the generator `g`. -/
def LiftOK (p g : ℕ) : Prop :=
  ∀ ts : List ℕ, liftCheck p g ts = true → ∀ ys : List ℕ, ys.map (· % p) = ts → ys.length = 7 →
    Goal p ys

/-- `sub` settles every tuple made of the chosen lifts `yc` and `k` more lifts outside `F`. -/
def Sound (p k : ℕ) (sub : List ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ (ch : List ℕ) (U F : ℕ), sub ch U F = true → ∀ yc yr : List ℕ, yc.map (· % p) = ch →
    yr.length = k → yc.length + k = 7 →
    (∀ y ∈ yr, 1 ≤ y % p ∧ y % p ≤ p / 2 ∧ F.testBit (y % p) = false) → U < 2 ^ dd p →
    (∀ r, U.testBit r = true → ∀ y ∈ yc, good p (y % p) ((p - 1) / 8 + 1 + r) = true) →
    Goal p (yc ++ yr)

theorem witness {p r : ℕ} {l : List ℕ}
    (h : ∀ y ∈ l, good p (y % p) ((p - 1) / 8 + 1 + r) = true) : Goal p l :=
  fun _ => ⟨8 * ((p - 1) / 8 + 1 + r), fun y hy => good_In (h y hy) rfl⟩

theorem lowbit_rec {D U : ℕ} {F : ℕ → Bool} (hU : U < 2 ^ D)
    (h : (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => F (Nat.succ m)) (Nat.gcd U (2 ^ D))) = true) :
    ∃ r < D, U.testBit r = true ∧ F (2 ^ r) = true := by
  have hU0 : U ≠ 0 := by
    rintro rfl
    cases h
  rw [beq_zero_false hU0, cond_false] at h
  obtain ⟨r, hr, hg, hbit⟩ := lowbit hU0 hU
  rw [hg] at h
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ r = m + 1 := ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩
  rw [hm] at h
  exact ⟨r, hr, hbit, by rw [hm]; exact h⟩

theorem node4_def (p g : ℕ) (ch : List ℕ) (U F : ℕ) : node4 p g ch U F =
    (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => (fun v => bif Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p v)) (PT p v))
          (ONESv p v)) (GUARDv p v)) (GUARDv p v) then true
        else iter (rowchk p g ch U) (cl p v) F) (Nat.succ m)) (Nat.gcd U (2 ^ dd p))) := rfl

theorem node4_sound {p g : ℕ} (hp : 8 ≤ p) (hL : LiftOK p g) : Sound p 2 (node4 p g) := by
  intro ch U F h yc yr hch hlen htot hyr hU hgood
  rw [node4_def] at h
  obtain ⟨r, hr, hUr, h⟩ := lowbit_rec (F := fun v => bif Nat.beq (Nat.land (Nat.add (Nat.land
    (Nat.mul U (REPv p v)) (PT p v)) (ONESv p v)) (GUARDv p v)) (GUARDv p v) then true
    else iter (rowchk p g ch U) (cl p v) F) hU h
  obtain ⟨y1, y2, rfl⟩ := List.length_eq_two.mp hlen
  have hy1 := hyr y1 (by simp)
  have hy2 := hyr y2 (by simp)
  -- a time that is good for the chosen lifts and for both remaining ones
  have fin : ∀ ya yb r', U.testBit r' = true → (R p (ya % p)).testBit r' = true →
      (R p (yb % p)).testBit r' = true → Goal p (yc ++ [ya, yb]) := by
    intro ya yb r' h0 h1 h2
    apply witness (r := r')
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hgood r' h0 y hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact good_of_R h1
      · exact good_of_R h2
  -- a row of the pair test, for the lift `yx` of the row and the other lift `yo`
  have row : ∀ yx yo F', 1 ≤ yo % p → yo % p ≤ p / 2 → rowchk p g ch U (yx % p) F' = true →
      F'.testBit (yo % p) = false → Goal p (yc ++ [yx, yo]) := by
    intro yx yo F' ho1 ho2 hrow hFo
    have e : yo % p - 1 + 1 = yo % p := by omega
    rcases rowchk_sound hp hU hrow (yo % p - 1) (by omega) with ⟨r', _, h0, h1, h2⟩ | hF | hlift
    · rw [e] at h2
      exact fin yx yo r' h0 h1 h2
    · rw [e, hFo] at hF
      cases hF
    · rw [e] at hlift
      have hG := hL _ hlift (yo :: yx :: yc) (by simp [hch]) (by simp; omega)
      exact Goal_perm ((List.Perm.swap yx yo yc).trans
        (List.perm_append_comm (l₁ := [yx, yo]) (l₂ := yc))) hG
  -- the case of a lift `ya` that is bad at the time `r`
  have key : ∀ ya yb, 1 ≤ ya % p → ya % p ≤ p / 2 → 1 ≤ yb % p → yb % p ≤ p / 2 →
      F.testBit (ya % p) = false → F.testBit (yb % p) = false →
      (R p (ya % p)).testBit r = false → Goal p (yc ++ [ya, yb]) := by
    intro ya yb ha1 ha2 hb1 hb2 hFa hFb hbad
    have hmem : ya % p ∈ cl p (2 ^ r) := mem_cl hr ha1 ha2 hbad
    cases hfast : Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p (2 ^ r))) (PT p (2 ^ r)))
        (ONESv p (2 ^ r))) (GUARDv p (2 ^ r))) (GUARDv p (2 ^ r)) with
    | true =>
      obtain ⟨r', _, h0, h1, h2⟩ := fast_sound hU hfast (ya % p) hmem (yb % p - 1) (by omega)
      rw [show yb % p - 1 + 1 = yb % p by omega] at h2
      exact fin ya yb r' h0 h1 h2
    | false =>
      simp only [hfast, cond_false] at h
      obtain ⟨x, F', hP, hrow, hF'⟩ := iter_sound (P := fun x => x = ya % p ∨ x = yb % p) _ F h
        ⟨ya % p, hmem, Or.inl rfl⟩ (fun x hx => by rcases hx with rfl | rfl <;> assumption)
      rcases hP with rfl | rfl
      · exact row ya yb F' hb1 hb2 hrow (hF' _ (Or.inr rfl))
      · refine Goal_perm ?_ (row yb ya F' ha1 ha2 hrow (hF' _ (Or.inl rfl)))
        exact (List.Perm.swap ya yb []).append_left yc
  by_cases hb1 : (R p (y1 % p)).testBit r = true
  · by_cases hb2 : (R p (y2 % p)).testBit r = true
    · exact fin y1 y2 r hUr hb1 hb2
    · refine Goal_perm ?_ (key y2 y1 hy2.1 hy2.2.1 hy1.1 hy1.2.1 hy2.2.2 hy1.2.2 (by simpa using hb2))
      exact (List.Perm.swap y1 y2 []).append_left yc
  · exact key y1 y2 hy1.1 hy1.2.1 hy2.1 hy2.2.1 hy1.2.2 hy2.2.2 (by simpa using hb1)

theorem node_def (p : ℕ) (sub : List ℕ → ℕ → ℕ → Bool) (ch : List ℕ) (U F : ℕ) :
    node p sub ch U F = (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => (fun v => iter (fun x F => sub (x :: ch) (Nat.land U (R p x)) F) (cl p v) F)
        (Nat.succ m)) (Nat.gcd U (2 ^ dd p))) := rfl

theorem node_sound {p k : ℕ} {sub : List ℕ → ℕ → ℕ → Bool} (hs : Sound p k sub) :
    Sound p (k + 1) (node p sub) := by
  intro ch U F h yc yr hch hlen htot hyr hU hgood
  rw [node_def] at h
  obtain ⟨r, hr, hUr, h⟩ := lowbit_rec
    (F := fun v => iter (fun x F => sub (x :: ch) (Nat.land U (R p x)) F) (cl p v) F) hU h
  by_cases hall : ∀ y ∈ yr, (R p (y % p)).testBit r = true
  · apply witness (r := r)
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hgood r hUr y hy
    · exact good_of_R (hall y hy)
  · obtain ⟨yb, hall⟩ := not_forall.mp hall
    obtain ⟨hyb, hbad⟩ := Classical.not_imp.mp hall
    have hbad' : (R p (yb % p)).testBit r = false := by simpa using hbad
    obtain ⟨x, F', ⟨y, hy, hyx⟩, hsub, hF'⟩ := iter_sound (P := fun x => ∃ y ∈ yr, y % p = x) _ F h
      ⟨yb % p, mem_cl hr (hyr yb hyb).1 (hyr yb hyb).2.1 hbad', yb, hyb, rfl⟩
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := hx; exact (hyr y hy).2.2)
    subst hyx
    have hG := hs (y % p :: ch) (U &&& R p (y % p)) F' hsub (y :: yc) (yr.erase y)
      (by simp [hch]) (by rw [List.length_erase_of_mem hy, hlen]; rfl)
      (by simp only [List.length_cons]; omega)
      (fun y' hy' => ⟨(hyr y' (List.mem_of_mem_erase hy')).1, (hyr y' (List.mem_of_mem_erase hy')).2.1,
        hF' _ ⟨y', List.mem_of_mem_erase hy', rfl⟩⟩)
      (lt_of_le_of_lt Nat.and_le_left hU)
      (fun r' hr' y' hy' => by
        rw [Nat.testBit_and, Bool.and_eq_true] at hr'
        rcases List.mem_cons.mp hy' with rfl | hy'
        · exact good_of_R hr'.2
        · exact hgood r' hr'.1 y' hy')
    exact Goal_perm ((List.perm_middle (a := y) (l₁ := yc) (l₂ := yr.erase y)).symm.trans
      ((List.perm_cons_erase hy).symm.append_left yc)) hG

theorem rootLoop_succ (p g lo n c m F : ℕ) : rootLoop p g lo n (c + 1) (m + 1) F =
    (bif Nat.beq (R p (m + 1) % 2) 1 then rootLoop p g lo n c (m + 2) F
     else bif Nat.ble lo (m + 1) && Nat.blt (m + 1) (lo + n) then
       (bif node1 p g [m + 1, 1] (R p 1 &&& R p (m + 1)) F then
         rootLoop p g lo n c (m + 2) (F ||| 2 ^ (m + 1)) else false)
     else rootLoop p g lo n c (m + 2) (F ||| 2 ^ (m + 1))) := rfl

theorem mod_two_of_testBit_zero {x : ℕ} (b : Bool) (h : x.testBit 0 = b) :
    Nat.beq (x % 2) 1 = b := by
  rw [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h0
  · have hb : b = false := by rw [← h, h0]; rfl
    rw [h0, hb]; rfl
  · have hb : b = true := by rw [← h, h0]; rfl
    rw [h0, hb]; rfl

theorem rootLoop_sound {p g lo n : ℕ} (hS : Sound p 5 (node1 p g)) (y0 : ℕ) (ys : List ℕ)
    (hy0 : y0 % p = 1) (hlen : ys.length = 6) (hys : ∀ y ∈ ys, 1 ≤ y % p ∧ y % p ≤ p / 2)
    (hR1 : (R p 1).testBit 0 = true)
    (hrange : ∀ y ∈ ys, (R p (y % p)).testBit 0 = false →
      (∀ y' ∈ ys, (R p (y' % p)).testBit 0 = false → y % p ≤ y' % p) →
      lo ≤ y % p ∧ y % p < lo + n) :
    ∀ c x F, rootLoop p g lo n c x F = true → 1 ≤ x → x + c = p / 2 + 1 →
      (∀ y ∈ ys, F.testBit (y % p) = false) →
      (∀ y ∈ ys, (R p (y % p)).testBit 0 = false → x ≤ y % p) → Goal p (y0 :: ys) := by
  intro c
  induction c with
  | zero =>
    intro x F _ hx hxc _ hmin
    apply witness (r := 0)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [hy0]; exact good_of_R hR1
    · apply good_of_R
      by_contra hb
      have h1 := hmin y hy (by simpa using hb)
      have h2 := (hys y hy).2
      omega
  | succ c ih =>
    intro x F h hx hxc hF hmin
    obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
    rw [rootLoop_succ] at h
    by_cases hodd : (R p (m + 1)).testBit 0 = true
    · rw [mod_two_of_testBit_zero true hodd, cond_true] at h
      exact ih (m + 2) F h (by omega) (by omega) hF (fun y hy hbad => by
        have h1 := hmin y hy hbad
        rcases Nat.eq_or_lt_of_le h1 with h2 | h2
        · rw [← h2, hodd] at hbad; cases hbad
        · omega)
    · have hev : (R p (m + 1)).testBit 0 = false := by simpa using hodd
      rw [mod_two_of_testBit_zero false hev, cond_false] at h
      by_cases hex : ∃ y ∈ ys, y % p = m + 1
      · obtain ⟨y, hy, hyx⟩ := hex
        have hbady : (R p (y % p)).testBit 0 = false := by rw [hyx]; exact hev
        have hr := hrange y hy hbady (fun y' hy' hb' => by rw [hyx]; exact hmin y' hy' hb')
        rw [hyx] at hr
        have hb2 : (Nat.ble lo (m + 1) && Nat.blt (m + 1) (lo + n)) = true := by
          rw [Bool.and_eq_true]
          exact ⟨Nat.ble_eq.mpr hr.1, Nat.ble_eq.mpr hr.2⟩
        rw [hb2, cond_true] at h
        cases hnode : node1 p g [m + 1, 1] (R p 1 &&& R p (m + 1)) F with
        | false => rw [hnode] at h; cases h
        | true =>
          have hG := hS [m + 1, 1] (R p 1 &&& R p (m + 1)) F hnode [y, y0] (ys.erase y)
            (by simp [hyx, hy0]) (by rw [List.length_erase_of_mem hy, hlen]) rfl
            (fun y' hy' => ⟨(hys y' (List.mem_of_mem_erase hy')).1,
              (hys y' (List.mem_of_mem_erase hy')).2, hF y' (List.mem_of_mem_erase hy')⟩)
            (lt_of_le_of_lt Nat.and_le_left (R_lt p 1))
            (fun r hr y' hy' => by
              rw [Nat.testBit_and, Bool.and_eq_true] at hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
              rcases hy' with rfl | rfl
              · rw [hyx]; exact good_of_R hr.2
              · rw [hy0]; exact good_of_R hr.1)
          exact Goal_perm ((List.Perm.swap y0 y (ys.erase y)).trans
            ((List.perm_cons_erase hy).symm.cons y0)) hG
      · have hex : ∀ y ∈ ys, y % p ≠ m + 1 := fun y hy e => hex ⟨y, hy, e⟩
        have hrest : rootLoop p g lo n c (m + 2) (F ||| 2 ^ (m + 1)) = true := by
          cases hb2 : (Nat.ble lo (m + 1) && Nat.blt (m + 1) (lo + n)) with
          | false => rw [hb2, cond_false] at h; exact h
          | true =>
            rw [hb2, cond_true] at h
            cases hnode : node1 p g [m + 1, 1] (R p 1 &&& R p (m + 1)) F with
            | false => rw [hnode] at h; cases h
            | true => rw [hnode, cond_true] at h; exact h
        exact ih (m + 2) _ hrest (by omega) (by omega)
          (fun y hy => by
            rw [Nat.testBit_or, hF y hy, Nat.testBit_two_pow]
            have : m + 1 ≠ y % p := fun e => hex y hy e.symm
            simp [this])
          (fun y hy hbad => by
            have h1 := hmin y hy hbad
            have h2 := hex y hy
            omega)

theorem root_def (p g lo n : ℕ) :
    root p g lo n = (Nat.beq (R p 1 % 2) 1 && rootLoop p g lo n (p / 2) 1 0) := rfl

/-- The sieve for the prime `p`: lifts of seven residues in `[1, p/2]`, one of them `1`. -/
def Sieve (p : ℕ) : Prop :=
  ∀ (y0 : ℕ) (ys : List ℕ), y0 % p = 1 → ys.length = 6 →
    (∀ y ∈ ys, 1 ≤ y % p ∧ y % p ≤ p / 2) → Goal p (y0 :: ys)

theorem sieve_of_cover {p g : ℕ} (hp : 8 ≤ p) (hL : LiftOK p g)
    (hc : ∀ x, 1 ≤ x → x ≤ p / 2 → ∃ lo n, lo ≤ x ∧ x < lo + n ∧ root p g lo n = true) :
    Sieve p := by
  intro y0 ys hy0 hlen hys
  have hS : Sound p 5 (node1 p g) := node_sound (node_sound (node_sound (node4_sound hp hL)))
  have fin : ∀ lo n, root p g lo n = true →
      (∀ y ∈ ys, (R p (y % p)).testBit 0 = false →
        (∀ y' ∈ ys, (R p (y' % p)).testBit 0 = false → y % p ≤ y' % p) →
        lo ≤ y % p ∧ y % p < lo + n) → Goal p (y0 :: ys) := by
    intro lo n hroot hrange
    rw [root_def, Bool.and_eq_true] at hroot
    have hR1 : (R p 1).testBit 0 = true := by
      rw [Nat.testBit_zero, Nat.eq_of_beq_eq_true hroot.1]
      rfl
    exact rootLoop_sound hS y0 ys hy0 hlen hys hR1 hrange (p / 2) 1 0 hroot.2 le_rfl (by omega)
      (fun _ _ => Nat.zero_testBit _) (fun y' hy' _ => (hys y' hy').1)
  by_cases hex : ∃ x, ∃ y ∈ ys, (R p (y % p)).testBit 0 = false ∧ y % p = x
  · classical
    obtain ⟨y, hy, hbad, hyx⟩ := Nat.find_spec hex
    have hmin : ∀ y' ∈ ys, (R p (y' % p)).testBit 0 = false → Nat.find hex ≤ y' % p :=
      fun y' hy' hb' => Nat.find_min' hex ⟨y', hy', hb', rfl⟩
    obtain ⟨lo, n, hlo, hhi, hroot⟩ := hc (Nat.find hex) (by rw [← hyx]; exact (hys y hy).1)
      (by rw [← hyx]; exact (hys y hy).2)
    refine fin lo n hroot (fun y' hy' hb' hmin' => ?_)
    have h1 := hmin y' hy' hb'
    have h2 := hmin' y hy hbad
    rw [hyx] at h2
    have h3 : y' % p = Nat.find hex := le_antisymm h2 h1
    rw [h3]
    exact ⟨hlo, hhi⟩
  · obtain ⟨lo, n, _, _, hroot⟩ := hc 1 le_rfl (by omega)
    refine fin lo n hroot (fun y' hy' hb' _ => ?_)
    exact absurd ⟨y' % p, y', hy', hb', rfl⟩ hex

/- ## Soundness of the lift check -/

theorem okb_iff {p L o m : ℕ} : okb p L o m = true ↔
    L * p ≤ 8 * ((L * m + p * o) % (L * p)) ∧ 8 * ((L * m + p * o) % (L * p)) ≤ 7 * (L * p) := by
  show (Nat.ble (L * p) (8 * ((L * m + p * o) % (L * p))) &&
    Nat.ble (8 * ((L * m + p * o) % (L * p))) (7 * (L * p))) = true ↔ _
  simp [Nat.ble_eq]

/-- A good residue at level `L` (with `L K = 8`) gives the lonely time `K (L α + p β) / (8p)`. -/
theorem okb_In {p L K α β y : ℕ} (hL : 0 < L) (hLK : L * K = 8)
    (h : okb p L (β * (y % L) % L) (α * (y % p) % p) = true) :
    In p (K * (L * α + p * β)) y := by
  obtain ⟨h1, h2⟩ := okb_iff.mp h
  obtain ⟨v, hv⟩ : ∃ v, v = (L * (α * (y % p) % p) + p * (β * (y % L) % L)) % (L * p) := ⟨_, rfl⟩
  rw [← hv] at h1 h2
  have e1 : L * α * y % (L * p) = L * (α * (y % p) % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mod]
  have e2 : p * β * y % (L * p) = p * (β * (y % L) % L) := by
    rw [Nat.mul_comm L p, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mod]
  have hres : (L * α + p * β) * y % (L * p) = v := by
    rw [hv, Nat.add_mul, Nat.add_mod (L * α * y), e1, e2]
  have hK8 : 8 * p = K * (L * p) := by rw [← Nat.mul_assoc, Nat.mul_comm K L, hLK]
  have hfin : K * (L * α + p * β) * y % (8 * p) = K * v := by
    rw [hK8, Nat.mul_assoc, Nat.mul_mod_mul_left, hres]
  unfold In
  rw [hfin]
  constructor
  · have h3 : L * p ≤ L * (K * v) := by rw [← Nat.mul_assoc, hLK]; exact h1
    exact Nat.le_of_mul_le_mul_left h3 hL
  · have h3 : L * (K * v) ≤ L * (7 * p) := by
      rw [← Nat.mul_assoc, hLK, show L * (7 * p) = 7 * (L * p) by ring]
      exact h2
    exact Nat.le_of_mul_le_mul_left h3 hL

theorem rowl_def (p g L o t : ℕ) : rowl p g L o t =
    (bif Nat.beq (g ^ dl p g t % p) t then (BASE p g L o >>> dl p g t) % 2 ^ (p - 1) else 0) := rfl

theorem BASE_def (p g L o : ℕ) :
    BASE p g L o = bitsR (fun k => okb p L o (g ^ k % p)) (2 * (p - 1)) := rfl

theorem rowl_lt (p g L o t : ℕ) : rowl p g L o t < 2 ^ (p - 1) := by
  rw [rowl_def]
  cases Nat.beq (g ^ dl p g t % p) t
  · exact Nat.two_pow_pos _
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rowl_spec {p g L o t i : ℕ} (h : (rowl p g L o t).testBit i = true) :
    okb p L o ((g ^ i % p) * t % p) = true := by
  rw [rowl_def] at h
  cases hb : Nat.beq (g ^ dl p g t % p) t with
  | false => rw [hb] at h; simp at h
  | true =>
    rw [hb, cond_true, Nat.testBit_mod_two_pow, Bool.and_eq_true, Nat.testBit_shiftRight, BASE_def,
      testBit_bitsR, Bool.and_eq_true] at h
    have ht : g ^ dl p g t % p = t := Nat.eq_of_beq_eq_true hb
    have e : g ^ (dl p g t + i) % p = (g ^ i % p) * t % p := by
      rw [Nat.pow_add, Nat.mul_comm, Nat.mul_mod, ht]
    rw [← e]
    exact h.2.2

theorem SEL_def (p c b i : ℕ) :
    SEL p c b i = slotsR p (fun q => bif Nat.beq ((q >>> i) % 2) b then c else 0) 128 := rfl

theorem testBit_SEL {p c b i q a : ℕ} (hc : c < 2 ^ p) (hq : q < 128) (ha : a < p) :
    (SEL p c b i).testBit (p * q + a) = (Nat.beq ((q >>> i) % 2) b && c.testBit a) := by
  have hbd : ∀ q' < 128, (fun q => bif Nat.beq ((q >>> i) % 2) b then c else 0) q' < 2 ^ p := by
    intro q' _
    show (bif Nat.beq ((q' >>> i) % 2) b then c else 0) < 2 ^ p
    cases Nat.beq ((q' >>> i) % 2) b
    · exact Nat.two_pow_pos p
    · exact hc
  rw [SEL_def, testBit_slotsR hbd q a hq ha]
  cases Nat.beq ((q >>> i) % 2) b <;> simp

theorem V_def (p g L o0 o1 t i : ℕ) : V p g L o0 o1 t i =
    ((rowl p g L o0 t * REPl p) &&& SEL p (2 ^ (p - 1) - 1) 0 i) |||
      ((rowl p g L o1 t * REPl p) &&& SEL p (2 ^ (p - 1) - 1) 1 i) := rfl

theorem REPl_def (p : ℕ) : REPl p = rep p 128 := rfl
theorem ONESl_def (p : ℕ) : ONESl p = REPl p * (2 ^ (p - 1) - 1) := rfl
theorem GUARDl_def (p : ℕ) : GUARDl p = REPl p * 2 ^ (p - 1) := rfl

theorem data_lt (p : ℕ) : 2 ^ (p - 1) - 1 < 2 ^ p :=
  lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

theorem V_spec {p g L o0 o1 t i q a : ℕ} (hp : 1 ≤ p) (hq : q < 128) (ha : a < p)
    (h : (V p g L o0 o1 t i).testBit (p * q + a) = true) :
    okb p L (if (q >>> i) % 2 = 1 then o1 else o0) ((g ^ a % p) * t % p) = true := by
  have hrl : ∀ o, rowl p g L o t < 2 ^ p := fun o =>
    lt_of_lt_of_le (rowl_lt p g L o t) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  rw [V_def, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.testBit_and, Bool.and_eq_true, REPl_def, testBit_mul_rep (by omega) (hrl o0) q a hq ha,
      testBit_SEL (data_lt p) hq ha, Bool.and_eq_true] at h
    have h0 : (q >>> i) % 2 = 0 := Nat.eq_of_beq_eq_true h.2.1
    rw [if_neg (by omega)]
    exact rowl_spec h.1
  · rw [Nat.testBit_and, Bool.and_eq_true, REPl_def, testBit_mul_rep (by omega) (hrl o1) q a hq ha,
      testBit_SEL (data_lt p) hq ha, Bool.and_eq_true] at h
    have h1 : (q >>> i) % 2 = 1 := Nat.eq_of_beq_eq_true h.2.1
    rw [if_pos h1]
    exact rowl_spec h.1

theorem andV_cons (p g L β t : ℕ) (ts : List ℕ) (d : ℕ) (ds : List ℕ) (i : ℕ) :
    andV p g L β (t :: ts) (d :: ds) i =
      V p g L (β * d % L) (β * (d + L / 2) % L) t i &&& andV p g L β ts ds (i + 1) := rfl

theorem ONESl_lt {p : ℕ} (hp : 1 ≤ p) : ONESl p < 2 ^ (p * 128) := by
  rw [ONESl_def, REPl_def, Nat.mul_comm]
  exact mul_rep_lt (by omega) (data_lt p)

theorem ONESl_guard {p q : ℕ} (hp : 1 ≤ p) (hq : q < 128) :
    (ONESl p).testBit (p * q + (p - 1)) = false := by
  rw [ONESl_def, REPl_def, Nat.mul_comm, testBit_mul_rep (by omega) (data_lt p) q (p - 1) hq (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)

theorem andV_lt {p g L β : ℕ} (hp : 1 ≤ p) : ∀ (ts ds : List ℕ) (i : ℕ),
    andV p g L β ts ds i < 2 ^ (p * 128) := by
  intro ts
  induction ts with
  | nil => intro ds i; exact ONESl_lt hp
  | cons t ts ih =>
    intro ds i
    cases ds with
    | nil => exact ONESl_lt hp
    | cons d ds => rw [andV_cons]; exact lt_of_le_of_lt Nat.and_le_right (ih ds (i + 1))

theorem andV_guard {p g L β q : ℕ} (hp : 1 ≤ p) (hq : q < 128) : ∀ (ts ds : List ℕ) (i : ℕ),
    (andV p g L β ts ds i).testBit (p * q + (p - 1)) = false := by
  intro ts
  induction ts with
  | nil => intro ds i; exact ONESl_guard hp hq
  | cons t ts ih =>
    intro ds i
    cases ds with
    | nil => exact ONESl_guard hp hq
    | cons d ds => rw [andV_cons, Nat.testBit_and, ih ds (i + 1), Bool.and_false]

theorem andV_spec {p g L β q a : ℕ} (hp : 1 ≤ p) (hq : q < 128) (ha : a < p) :
    ∀ (ts ds : List ℕ) (i : ℕ), (andV p g L β ts ds i).testBit (p * q + a) = true →
      ts.length ≤ ds.length → ∀ j < ts.length,
      okb p L (β * (ds.getD j 0 + L / 2 * ((q >>> (i + j)) % 2)) % L)
        ((g ^ a % p) * ts.getD j 0 % p) = true := by
  intro ts
  induction ts with
  | nil => intro ds i _ _ j hj; simp at hj
  | cons t ts ih =>
    intro ds i h hlen j hj
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      rw [andV_cons, Nat.testBit_and, Bool.and_eq_true] at h
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        have hv := V_spec hp hq ha h.1
        simp only [List.getD_cons_zero, Nat.add_zero]
        rcases Nat.mod_two_eq_zero_or_one (q >>> i) with hb | hb
        · rw [hb] at hv ⊢
          simpa using hv
        · rw [hb] at hv ⊢
          simpa using hv
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have h1 := ih ds (i + 1) h.2 (by simpa using hlen) j' (by simpa using hj)
        simp only [List.getD_cons_succ]
        rw [show i + (j' + 1) = i + 1 + j' by omega]
        exact h1

theorem NZ_def (p X : ℕ) : NZ p X = (X + ONESl p) &&& GUARDl p := rfl

theorem GUARDl_bit {p q : ℕ} (hp : 1 ≤ p) (hq : q < 128) :
    (GUARDl p).testBit (p * q + (p - 1)) = true := by
  have h1 := testBit_guard (D := p - 1) (n := 128) hq
  rw [show p - 1 + 1 = p by omega] at h1
  rw [GUARDl_def, REPl_def]
  exact h1

theorem GUARDl_lt {p : ℕ} (hp : 1 ≤ p) : GUARDl p < 2 ^ (p * 128) := by
  rw [GUARDl_def, REPl_def, Nat.mul_comm]
  exact mul_rep_lt (by omega) (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem NZ_spec {p X q : ℕ} (hp : 1 ≤ p) (hq : q < 128) (hX : X < 2 ^ (p * 128))
    (hg : ∀ q' < 128, X.testBit (p * q' + (p - 1)) = false)
    (h : (NZ p X).testBit (p * q + (p - 1)) = true) : ∃ a < p - 1, X.testBit (p * q + a) = true := by
  rw [NZ_def, Nat.testBit_and, Bool.and_eq_true] at h
  have h1 := h.1
  rw [ONESl_def, REPl_def] at h1
  have e : p - 1 + 1 = p := by omega
  have h2 := nz_block (D := p - 1) (n := 128) (X := X) (by rw [e]; exact hX)
    (by intro b hb; rw [e]; exact hg b hb) hq (by rw [e]; exact h1)
  rw [e] at h2
  exact h2

theorem bit_def (q i : ℕ) : bit q i = (q >>> i) % 2 := rfl

/-- The number with the binary digits `f 0, …, f 6`. -/
def pat (f : ℕ → ℕ) : ℕ := f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6

theorem pat_lt {f : ℕ → ℕ} (hf : ∀ j < 7, f j < 2) : pat f < 128 := by
  have h0 := hf 0 (by norm_num); have h1 := hf 1 (by norm_num); have h2 := hf 2 (by norm_num)
  have h3 := hf 3 (by norm_num); have h4 := hf 4 (by norm_num); have h5 := hf 5 (by norm_num)
  have h6 := hf 6 (by norm_num)
  unfold pat
  omega

theorem bit_pat {f : ℕ → ℕ} (hf : ∀ j < 7, f j < 2) (j : ℕ) (hj : j < 7) : bit (pat f) j = f j := by
  have h0 := hf 0 (by norm_num); have h1 := hf 1 (by norm_num); have h2 := hf 2 (by norm_num)
  have h3 := hf 3 (by norm_num); have h4 := hf 4 (by norm_num); have h5 := hf 5 (by norm_num)
  have h6 := hf 6 (by norm_num)
  rw [bit_def, Nat.shiftRight_eq_div_pow]
  unfold pat
  interval_cases j <;> norm_num <;> omega

theorem bit_lt (q i : ℕ) : bit q i < 2 := Nat.mod_lt _ (by norm_num)

theorem bit_compl {q i : ℕ} (hq : q < 128) (hi : i < 7) : bit (127 - q) i = 1 - bit q i := by
  rw [bit_def, bit_def, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  interval_cases i <;> norm_num <;> omega

theorem bit_eq_zero_iff (x i : ℕ) : bit x i = 0 ↔ x.testBit i = false := by
  rw [bit_def, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (x / 2 ^ i)
  constructor
  · intro h; simp [h]
  · intro h
    have h1 : ¬ (x / 2 ^ i % 2 = 1) := by simpa using h
    omega

theorem bit_or_zero {q b i : ℕ} (h1 : bit q i = 0) (h2 : bit b i = 0) : bit (q ||| b) i = 0 := by
  rw [bit_eq_zero_iff] at h1 h2 ⊢
  rw [Nat.testBit_or, h1, h2]
  rfl

theorem VALID2_def (p : ℕ) : VALID2 p = slotsR p (fun q =>
    bif (Nat.ble 2 (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) &&
      Nat.ble (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) 6)
    then 2 ^ (p - 1) else 0) 128 := rfl

theorem VALID2_bd (p : ℕ) (hp : 1 ≤ p) : ∀ q' < 128, (fun q =>
    bif (Nat.ble 2 (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) &&
      Nat.ble (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) 6)
    then 2 ^ (p - 1) else 0) q' < 2 ^ p := by
  intro q' _
  show (bif (Nat.ble 2 (bit q' 0 + bit q' 1 + bit q' 2 + bit q' 3 + bit q' 4 + bit q' 5 + bit q' 6) &&
      Nat.ble (bit q' 0 + bit q' 1 + bit q' 2 + bit q' 3 + bit q' 4 + bit q' 5 + bit q' 6) 6)
    then 2 ^ (p - 1) else 0) < 2 ^ p
  cases (Nat.ble 2 (bit q' 0 + bit q' 1 + bit q' 2 + bit q' 3 + bit q' 4 + bit q' 5 + bit q' 6) &&
      Nat.ble (bit q' 0 + bit q' 1 + bit q' 2 + bit q' 3 + bit q' 4 + bit q' 5 + bit q' 6) 6)
  · exact Nat.two_pow_pos p
  · exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem VALID2_lt {p : ℕ} (hp : 1 ≤ p) : VALID2 p < 2 ^ (p * 128) := by
  rw [VALID2_def]
  exact slotsR_lt (VALID2_bd p hp)

theorem VALID2_spec {p q : ℕ} (hp : 1 ≤ p) (hq : q < 128)
    (h2 : 2 ≤ bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6)
    (h6 : bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6 ≤ 6) :
    (VALID2 p).testBit (p * q + (p - 1)) = true := by
  rw [VALID2_def, testBit_slotsR (VALID2_bd p hp) q (p - 1) hq (by omega)]
  have h : (Nat.ble 2 (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) &&
      Nat.ble (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) 6) = true := by
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h2, Nat.ble_eq.mpr h6⟩
  rw [h, cond_true, Nat.testBit_two_pow_self]

theorem vzs_def (p z i acc : ℕ) : vzs p z i acc =
    (bif Nat.beq (bit z i) 1 then acc &&& SEL p (2 ^ (p - 1)) 1 i else acc) := rfl

theorem vzs_le (p z i acc : ℕ) : vzs p z i acc ≤ acc := by
  rw [vzs_def]
  cases Nat.beq (bit z i) 1
  · exact le_rfl
  · exact Nat.and_le_left

theorem vzs_bit {p z i acc q : ℕ} (hp : 1 ≤ p) (hq : q < 128) :
    (vzs p z i acc).testBit (p * q + (p - 1)) =
      (acc.testBit (p * q + (p - 1)) && (!(Nat.beq (bit z i) 1) || Nat.beq (bit q i) 1)) := by
  rw [vzs_def]
  cases hz : Nat.beq (bit z i) 1
  · simp
  · rw [cond_true, Nat.testBit_and, testBit_SEL (Nat.pow_lt_pow_right (by norm_num) (by omega)) hq
      (by omega), Nat.testBit_two_pow_self, ← bit_def]
    simp

theorem VZ_def (p z : ℕ) : VZ p z = GUARDl p ^^^ vzs p z 6 (vzs p z 5 (vzs p z 4 (vzs p z 3
    (vzs p z 2 (vzs p z 1 (vzs p z 0 (GUARDl p))))))) := rfl

theorem VZ_lt {p : ℕ} (hp : 1 ≤ p) (z : ℕ) : VZ p z < 2 ^ (p * 128) := by
  rw [VZ_def]
  refine Nat.xor_lt_two_pow (GUARDl_lt hp) (lt_of_le_of_lt ?_ (GUARDl_lt hp))
  exact (vzs_le _ _ _ _).trans ((vzs_le _ _ _ _).trans ((vzs_le _ _ _ _).trans ((vzs_le _ _ _ _).trans
    ((vzs_le _ _ _ _).trans ((vzs_le _ _ _ _).trans (vzs_le _ _ _ _))))))

theorem VZ_spec {p z q : ℕ} (hp : 1 ≤ p) (hq : q < 128) (h : ∃ i < 7, bit z i = 1 ∧ bit q i = 0) :
    (VZ p z).testBit (p * q + (p - 1)) = true := by
  obtain ⟨i, hi, hz, hqi⟩ := h
  have hz' : Nat.beq (bit z i) 1 = true := by rw [hz]; rfl
  have hq' : Nat.beq (bit q i) 1 = false := by rw [hqi]; rfl
  rw [VZ_def, Nat.testBit_xor, GUARDl_bit hp hq]
  simp only [vzs_bit hp hq, GUARDl_bit hp hq]
  interval_cases i <;> simp [hz', hq']

theorem dg_eq (q b i : ℕ) (acc : List ℕ) : dg q b i acc = (bit q i + 2 * bit b i) :: acc := by
  show Nat.rec (motive := fun _ => List ℕ) (0 :: acc) (fun m _ => Nat.succ m :: acc)
    (bit q i + 2 * bit b i) = _
  cases (bit q i + 2 * bit b i) <;> rfl

theorem digs_eq (q b : ℕ) : digs q b = [bit q 0 + 2 * bit b 0, bit q 1 + 2 * bit b 1,
    bit q 2 + 2 * bit b 2, bit q 3 + 2 * bit b 3, bit q 4 + 2 * bit b 4, bit q 5 + 2 * bit b 5,
    bit q 6 + 2 * bit b 6] := by
  show dg q b 0 (dg q b 1 (dg q b 2 (dg q b 3 (dg q b 4 (dg q b 5 (dg q b 6 [])))))) = _
  simp only [dg_eq]

theorem digs_getD (q b j : ℕ) (hj : j < 7) : (digs q b).getD j 0 = bit q j + 2 * bit b j := by
  rw [digs_eq]
  interval_cases j <;> rfl

theorem digs_length (q b : ℕ) : (digs q b).length = 7 := by rw [digs_eq]; rfl

theorem lift8_def (p g : ℕ) (ts : List ℕ) (q b : ℕ) : lift8 p g ts q b =
    Nat.beq (VZ p (127 - (q ||| b)) &&& (NZ p (andV p g 8 1 ts (digs q b) 0) |||
      NZ p (andV p g 8 3 ts (digs q b) 0))) (VZ p (127 - (q ||| b))) := rfl

theorem lift4_def (p g : ℕ) (ts : List ℕ) (q : ℕ) : lift4 p g ts q =
    allLow (2 ^ (p * 128)) (fun vz => Nat.rec (motive := fun _ => Bool) (lift8 p g ts q 0)
      (fun m _ => lift8 p g ts q (Nat.succ m)) (idx p (vz / 2 ^ (p - 1)))) 129
      (VZ p (127 - q) ^^^ (VZ p (127 - q) &&& NZ p (andV p g 4 1 ts (digs q 0) 0))) := rfl

theorem liftCheck_def (p g : ℕ) (ts : List ℕ) : liftCheck p g ts =
    allLow (2 ^ (p * 128)) (fun vz => Nat.rec (motive := fun _ => Bool) (lift4 p g ts 0)
      (fun m _ => lift4 p g ts (Nat.succ m)) (idx p (vz / 2 ^ (p - 1)))) 129
      (VALID2 p ^^^ (VALID2 p &&& NZ p (andV p g 2 1 ts [0, 0, 0, 0, 0, 0, 0] 0))) := rfl

theorem force_eq (f : ℕ → Bool) (x : ℕ) :
    Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) x = f x := by
  cases x <;> rfl

/-- A valid pattern that the level does not settle is passed on to the next level. -/
theorem resid {p : ℕ} (hp : 8 ≤ p) {VAL N : ℕ} {f : ℕ → Bool} {q : ℕ} (hq : q < 128)
    (hVlt : VAL < 2 ^ (p * 128)) (hV : VAL.testBit (p * q + (p - 1)) = true)
    (hN : N.testBit (p * q + (p - 1)) = false)
    (h : allLow (2 ^ (p * 128)) (fun vz => Nat.rec (motive := fun _ => Bool) (f 0)
      (fun m _ => f (Nat.succ m)) (idx p (vz / 2 ^ (p - 1)))) 129 (VAL ^^^ (VAL &&& N)) = true) :
    f q = true := by
  have hlt : VAL ^^^ (VAL &&& N) < 2 ^ (p * 128) :=
    Nat.xor_lt_two_pow hVlt (lt_of_le_of_lt Nat.and_le_left hVlt)
  have hbit : (VAL ^^^ (VAL &&& N)).testBit (p * q + (p - 1)) = true := by
    rw [Nat.testBit_xor, Nat.testBit_and, hV, hN]
    rfl
  have h1 := allLow_spec _ _ h hlt _ hbit
  have e1 : 2 ^ (p * q + (p - 1)) / 2 ^ (p - 1) = (2 ^ p) ^ q := by
    rw [Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.pow_mul]
  have hq2 : q + 1 < 2 ^ p := by
    have : 2 ^ 8 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  simp only [e1, idx_pow p q (by omega) hq2, force_eq] at h1
  exact h1

theorem list7 {l : List ℕ} (h : l.length = 7) : ∃ a b c d e f g, l = [a, b, c, d, e, f, g] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨x, l⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact ⟨_, _, _, _, _, _, _, rfl⟩
    | (simp at h)

theorem liftCheck_sound {p g : ℕ} (hp : 8 ≤ p) : LiftOK p g := by
  intro ts hl ys hmap hlen hcond
  have hp1 : 1 ≤ p := by omega
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, rfl⟩ := list7 hlen
  subst hmap
  obtain ⟨c2, hc2d⟩ : ∃ c2 : ℕ → ℕ, c2 = fun j => [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 2 := ⟨_, rfl⟩
  obtain ⟨c4, hc4d⟩ : ∃ c4 : ℕ → ℕ, c4 = fun j => [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 4 / 2 :=
    ⟨_, rfl⟩
  obtain ⟨c8, hc8d⟩ : ∃ c8 : ℕ → ℕ, c8 = fun j => [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 8 / 4 :=
    ⟨_, rfl⟩
  have hc2 : ∀ j < 7, c2 j < 2 := fun j _ => by rw [hc2d]; exact Nat.mod_lt _ (by norm_num)
  have hc4 : ∀ j < 7, c4 j < 2 := fun j _ => by rw [hc4d]; show _ % 4 / 2 < 2; omega
  have hc8 : ∀ j < 7, c8 j < 2 := fun j _ => by rw [hc8d]; show _ % 8 / 4 < 2; omega
  have hq := pat_lt hc2
  have hb := pat_lt hc4
  have hd := pat_lt hc8
  have hbq := bit_pat hc2
  have hbb := bit_pat hc4
  have hbd := bit_pat hc8
  have hts : ∀ j < 7, (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6]).getD j 0 =
      [y0, y1, y2, y3, y4, y5, y6].getD j 0 % p := by
    intro j hj
    interval_cases j <;> rfl
  -- a set bit of the AND at some level gives a lonely time
  have fin : ∀ (L K β a : ℕ) (ds : List ℕ) (pt : ℕ), 0 < L → L * K = 8 → pt < 128 → a < p →
      ds.length = 7 →
      (∀ j < 7, β * (ds.getD j 0 + L / 2 * bit pt j) % L =
        β * ([y0, y1, y2, y3, y4, y5, y6].getD j 0 % L) % L) →
      (andV p g L β (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6]) ds 0).testBit
        (p * pt + a) = true → ∃ s, ∀ y ∈ [y0, y1, y2, y3, y4, y5, y6], In p s y := by
    intro L K β a ds pt hL hLK hpt ha hdl hcls hbit
    refine ⟨K * (L * (g ^ a % p) + p * β), fun y hy => ?_⟩
    obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
    have hj7 : j < 7 := by simpa using hj
    have h1 := andV_spec hp1 hpt ha _ ds 0 hbit (by simp [hdl]) j (by simpa using hj7)
    rw [Nat.zero_add, ← bit_def, hcls j hj7, hts j hj7, List.getD_eq_getElem _ _ hj, hjy] at h1
    exact okb_In hL hLK h1
  obtain ⟨hsum, y8, hy8, h8⟩ := hcond
  obtain ⟨i8, hi8, hi8y⟩ := List.getElem_of_mem hy8
  have hi7 : i8 < 7 := by simpa using hi8
  have hy8' : [y0, y1, y2, y3, y4, y5, y6].getD i8 0 % 8 = 0 := by
    rw [List.getD_eq_getElem _ _ hi8, hi8y]; exact h8
  have hz2 : c2 i8 = 0 := by rw [hc2d]; show _ % 2 = 0; omega
  have hz4 : c4 i8 = 0 := by rw [hc4d]; show _ % 4 / 2 = 0; omega
  have hz8 : c8 i8 = 0 := by rw [hc8d]; show _ % 8 / 4 = 0; omega
  have hsum2 : 2 ≤ bit (pat c2) 0 + bit (pat c2) 1 + bit (pat c2) 2 + bit (pat c2) 3 +
      bit (pat c2) 4 + bit (pat c2) 5 + bit (pat c2) 6 := by
    rw [hbq 0 (by norm_num), hbq 1 (by norm_num), hbq 2 (by norm_num), hbq 3 (by norm_num),
      hbq 4 (by norm_num), hbq 5 (by norm_num), hbq 6 (by norm_num), hc2d]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum
    show 2 ≤ y0 % 2 + y1 % 2 + y2 % 2 + y3 % 2 + y4 % 2 + y5 % 2 + y6 % 2
    omega
  have hsum6 : bit (pat c2) 0 + bit (pat c2) 1 + bit (pat c2) 2 + bit (pat c2) 3 +
      bit (pat c2) 4 + bit (pat c2) 5 + bit (pat c2) 6 ≤ 6 := by
    rw [hbq 0 (by norm_num), hbq 1 (by norm_num), hbq 2 (by norm_num), hbq 3 (by norm_num),
      hbq 4 (by norm_num), hbq 5 (by norm_num), hbq 6 (by norm_num)]
    have e0 := hc2 0 (by norm_num); have e1 := hc2 1 (by norm_num); have e2 := hc2 2 (by norm_num)
    have e3 := hc2 3 (by norm_num); have e4 := hc2 4 (by norm_num); have e5 := hc2 5 (by norm_num)
    have e6 := hc2 6 (by norm_num)
    interval_cases i8 <;> omega
  -- the residue classes mod 2, 4, 8 from the patterns
  have hcl2 : ∀ j < 7, c2 j = [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 2 := fun j _ => by rw [hc2d]
  have hcl4 : ∀ j < 7, c2 j + 2 * c4 j = [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 4 := fun j _ => by
    rw [hc2d, hc4d]; show _ % 2 + 2 * (_ % 4 / 2) = _ % 4; omega
  have hcl8 : ∀ j < 7, c2 j + 2 * c4 j + 4 * c8 j = [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 8 :=
    fun j _ => by
      rw [hc2d, hc4d, hc8d]; show _ % 2 + 2 * (_ % 4 / 2) + 4 * (_ % 8 / 4) = _ % 8; omega
  have hbit0 : ∀ j, bit 0 j = 0 := fun j => by rw [bit_def]; simp
  rw [liftCheck_def] at hl
  by_cases hN2 : (NZ p (andV p g 2 1 (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6])
      [0, 0, 0, 0, 0, 0, 0] 0)).testBit (p * pat c2 + (p - 1)) = true
  · obtain ⟨a, ha, hbit⟩ := NZ_spec hp1 hq (andV_lt hp1 _ _ _) (fun q' hq' => andV_guard hp1 hq' _ _ _) hN2
    refine fin 2 4 1 a _ (pat c2) (by norm_num) (by norm_num) hq (by omega) rfl (fun j hj => ?_) hbit
    have e : [0, 0, 0, 0, 0, 0, 0].getD j 0 = 0 := by interval_cases j <;> rfl
    rw [e, hbq j hj, hcl2 j hj]
    norm_num
  have h4 := resid hp hq (VALID2_lt hp1) (VALID2_spec hp1 hq hsum2 hsum6) (by simpa using hN2) hl
  rw [lift4_def] at h4
  have hzq : bit (pat c2) i8 = 0 := by rw [hbq i8 hi7]; exact hz2
  have hzb : bit (pat c4) i8 = 0 := by rw [hbb i8 hi7]; exact hz4
  have hzd : bit (pat c8) i8 = 0 := by rw [hbd i8 hi7]; exact hz8
  by_cases hN4 : (NZ p (andV p g 4 1 (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6])
      (digs (pat c2) 0) 0)).testBit (p * pat c4 + (p - 1)) = true
  · obtain ⟨a, ha, hbit⟩ := NZ_spec hp1 hb (andV_lt hp1 _ _ _) (fun q' hq' => andV_guard hp1 hq' _ _ _) hN4
    refine fin 4 2 1 a _ (pat c4) (by norm_num) (by norm_num) hb (by omega) (digs_length _ _)
      (fun j hj => ?_) hbit
    rw [digs_getD _ _ j hj, hbit0, hbq j hj, hbb j hj, ← hcl4 j hj]
    norm_num
  have h8 := resid hp hb (VZ_lt hp1 _)
    (VZ_spec hp1 hb ⟨i8, hi7, by rw [bit_compl hq hi7, hzq], hzb⟩) (by simpa using hN4) h4
  rw [lift8_def] at h8
  have heq := Nat.eq_of_beq_eq_true h8
  have hqb : pat c2 ||| pat c4 < 128 := Nat.or_lt_two_pow (n := 7) hq hb
  have hVd : (VZ p (127 - (pat c2 ||| pat c4))).testBit (p * pat c8 + (p - 1)) = true :=
    VZ_spec hp1 hd ⟨i8, hi7, by rw [bit_compl hqb hi7, bit_or_zero hzq hzb], hzd⟩
  have hor := congrArg (fun z => z.testBit (p * pat c8 + (p - 1))) heq
  simp only [Nat.testBit_and, hVd, Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at hor
  have cls8 : ∀ β j, j < 7 → β * ((digs (pat c2) (pat c4)).getD j 0 + 8 / 2 * bit (pat c8) j) % 8 =
      β * ([y0, y1, y2, y3, y4, y5, y6].getD j 0 % 8) % 8 := by
    intro β j hj
    rw [digs_getD _ _ j hj, hbq j hj, hbb j hj, hbd j hj, ← hcl8 j hj]
  rcases hor with hN | hN
  · obtain ⟨a, ha, hbit⟩ := NZ_spec hp1 hd (andV_lt hp1 _ _ _) (fun q' hq' => andV_guard hp1 hq' _ _ _) hN
    exact fin 8 1 1 a _ (pat c8) (by norm_num) (by norm_num) hd (by omega) (digs_length _ _)
      (cls8 1) hbit
  · obtain ⟨a, ha, hbit⟩ := NZ_spec hp1 hd (andV_lt hp1 _ _ _) (fun q' hq' => andV_guard hp1 hq' _ _ _) hN
    exact fin 8 1 3 a _ (pat c8) (by norm_num) (by norm_num) hd (by omega) (digs_length _ _)
      (cls8 3) hbit

/- ## From the sieves to the step -/

theorem dist_ge (x : ℝ) (n : ℤ) (f : ℝ) (hx : x = n + f) (h1 : 1 / 8 ≤ f) (h2 : f ≤ 7 / 8) :
    (1 : ℝ) / 8 ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, hx]
  generalize round ((n : ℝ) + f) = m
  rcases le_or_gt (m - n) 0 with h | h
  · have h' : ((m : ℝ) - n) ≤ 0 := by exact_mod_cast h
    rw [le_abs]
    left
    linarith
  · have h0 : (1 : ℤ) ≤ m - n := h
    have h' : (1 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast h0
    rw [le_abs]
    right
    linarith

/-- A residue `s x mod 8p` in `[p, 7p]` makes `s / (8p)` a lonely time for the speed `x`. -/
theorem lonely {p s x : ℕ} (hp : 0 < p) (h : In p s x) :
    (1 : ℝ) / 8 ≤ dist ((((s : ℝ) / ((8 * p : ℕ) : ℝ)) * (x : ℝ) : ℝ) : UnitAddCircle) 0 := by
  obtain ⟨h1, h2⟩ := h
  have hN : (0 : ℝ) < ((8 * p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 8 * p)
  have hdm : ((s : ℝ) * x) = ((8 * p : ℕ) : ℝ) * ((s * x / (8 * p) : ℕ) : ℝ) +
      ((s * x % (8 * p) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (s * x) (8 * p)).symm
  have h1' : (p : ℝ) ≤ ((s * x % (8 * p) : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : ((s * x % (8 * p) : ℕ) : ℝ) ≤ 7 * (p : ℝ) := by exact_mod_cast h2
  have hN8 : ((8 * p : ℕ) : ℝ) = 8 * (p : ℝ) := by push_cast; ring
  refine dist_ge _ ((s * x / (8 * p) : ℕ) : ℤ)
    (((s * x % (8 * p) : ℕ) : ℝ) / ((8 * p : ℕ) : ℝ)) ?_ ?_ ?_
  · rw [Int.cast_natCast]
    field_simp
    linear_combination hdm
  · rw [le_div_iff₀ hN, hN8]
    linarith
  · rw [div_le_iff₀ hN, hN8]
    linarith

theorem sum_eq_mul {N a b k : ℕ} (hk : a + b = N * k) (ha : 0 < a) (ha' : a < N)
    (hb : b < N) : a + b = N := by
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 1 with h0 | h0
    · have : k = 0 := by omega
      subst this
      omega
    · rcases Nat.lt_or_ge k 2 with h3 | h3
      · omega
      · have : N * 2 ≤ N * k := Nat.mul_le_mul_left _ h3
        omega
  subst hk1
  omega

theorem In_neg {p s m : ℕ} (hp : 0 < p) (h : In p s ((8 * p - 1) * m)) : In p s m := by
  obtain ⟨h1, h2⟩ := h
  have hsum : (s * ((8 * p - 1) * m) + s * m) % (8 * p) = 0 := by
    have h8 : 8 * p - 1 + 1 = 8 * p := by omega
    have e : s * ((8 * p - 1) * m) + s * m = 8 * p * (s * m) := by
      calc s * ((8 * p - 1) * m) + s * m = (8 * p - 1 + 1) * (s * m) := by ring
        _ = 8 * p * (s * m) := by rw [h8]
    rw [e]
    exact Nat.mul_mod_right _ _
  have hb := Nat.mod_lt (s * m) (by omega : 0 < 8 * p)
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have h3 := sum_eq_mul hk (by omega) (by omega) hb
  unfold In
  omega

theorem neg_mod {p m : ℕ} (hp : 0 < p) (hm : m % p ≠ 0) :
    ((8 * p - 1) * m) % p = p - m % p := by
  have hsum : ((8 * p - 1) * m + m) % p = 0 := by
    have h8 : 8 * p - 1 + 1 = 8 * p := by omega
    have e : (8 * p - 1) * m + m = p * (8 * m) := by
      calc (8 * p - 1) * m + m = (8 * p - 1 + 1) * m := by ring
        _ = p * (8 * m) := by rw [h8]; ring
    rw [e]
    exact Nat.mul_mod_right _ _
  have h1 := Nat.mod_lt ((8 * p - 1) * m) hp
  have h2 := Nat.mod_lt m hp
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have h3 := sum_eq_mul (by rw [Nat.add_comm]; exact hk) (by omega) h2 h1
  omega

/-- Scaling by a unit mod `8p` and folding signs reduce speeds not divisible by `p` to the sieve. -/
theorem norm_prime {p : ℕ} (hP : p.Prime) (h7 : 7 < p) (hS : Sieve p) (w : Fin 7 → ℕ)
    (hnd : ∀ i, ¬ p ∣ w i) (h2 : 2 ≤ ∑ i, w i % 2) (h8 : ∃ i, w i % 8 = 0) :
    ∃ s, ∀ i, In p s (w i) := by
  have hp0 : 0 < p := by omega
  have hco : Nat.Coprime p 8 := by
    have h2' : Nat.Coprime p 2 := (Nat.coprime_primes hP Nat.prime_two).mpr (by omega)
    have : Nat.Coprime p (2 ^ 3) := Nat.Coprime.pow_right 3 h2'
    simpa using this
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hP).mpr (hnd 0)).symm hP.one_lt
  obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hco v 1
  have hu1' : u % p = v % p := hu1
  have hu8 : u % 8 = 1 := hu2
  have hb0 : u * w 0 % p = 1 := by
    rw [Nat.mul_mod, hu1', ← Nat.mul_mod, Nat.mul_comm]
    exact hv
  have hpu : ¬ p ∣ u := fun h => by
    have : u * w 0 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
    omega
  have hbne : ∀ i, u * w i % p ≠ 0 := fun i h =>
    (Nat.Prime.not_dvd_mul hP hpu (hnd i)) (Nat.dvd_of_mod_eq_zero h)
  have hu2' : u % 2 = 1 := by omega
  obtain ⟨z, hzdef⟩ : ∃ z : Fin 7 → ℕ, z = fun i =>
      if u * w i % p ≤ p / 2 then u * w i else (8 * p - 1) * (u * w i) := ⟨_, rfl⟩
  have hz : ∀ i, 1 ≤ z i % p ∧ z i % p ≤ p / 2 ∧ z i % 2 = w i % 2 ∧
      (w i % 8 = 0 → z i % 8 = 0) ∧ (∀ s, In p s (z i) → In p (s * u) (w i)) := by
    intro i
    have hlt := Nat.mod_lt (u * w i) hp0
    have hne := hbne i
    have hodd : p % 2 = 1 := by
      rcases hP.eq_two_or_odd with h | h <;> omega
    have e2 : u * w i % 2 = w i % 2 := by
      rw [Nat.mul_mod, hu2', Nat.one_mul, Nat.mod_mod]
    have e8 : w i % 8 = 0 → u * w i % 8 = 0 := by
      intro h
      rw [Nat.mul_mod, h, Nat.mul_zero]
    by_cases hc : u * w i % p ≤ p / 2
    · have hzi : z i = u * w i := by rw [hzdef]; exact if_pos hc
      rw [hzi]
      refine ⟨by omega, hc, e2, e8, ?_⟩
      intro s hs
      unfold In at hs ⊢
      rw [Nat.mul_assoc]
      exact hs
    · have hzi : z i = (8 * p - 1) * (u * w i) := by rw [hzdef]; exact if_neg hc
      rw [hzi]
      have hm := neg_mod hp0 hne
      refine ⟨by rw [hm]; omega, by rw [hm]; omega, ?_, ?_, ?_⟩
      · have h1 : (8 * p - 1) % 2 = 1 := by omega
        rw [Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod]
        exact e2
      · intro h
        rw [Nat.mul_mod, e8 h, Nat.mul_zero]
      · intro s hs
        have h3 := In_neg hp0 hs
        unfold In at h3 ⊢
        rw [Nat.mul_assoc]
        exact h3
  have hz0 : z 0 % p = 1 := by
    have : z 0 = u * w 0 := by rw [hzdef]; exact if_pos (by rw [hb0]; omega)
    rw [this]
    exact hb0
  have hG := hS (z 0) (List.ofFn (fun i : Fin 6 => z i.succ)) hz0 (by simp) (fun y hy => by
    have hy' : ∃ i : Fin 6, z i.succ = y := by
      rw [List.mem_ofFn] at hy
      exact hy
    obtain ⟨i, rfl⟩ := hy'
    exact ⟨(hz _).1, (hz _).2.1⟩)
  have hlist : z 0 :: List.ofFn (fun i : Fin 6 => z i.succ) = List.ofFn z :=
    (List.ofFn_succ (f := z)).symm
  rw [hlist] at hG
  have hmem : ∀ i, z i ∈ List.ofFn z := fun i => by
    rw [List.mem_ofFn]
    exact ⟨i, rfl⟩
  have hcond : Cond (List.ofFn z) := by
    refine ⟨?_, ?_⟩
    · have e : ((List.ofFn z).map (· % 2)).sum = ∑ i, z i % 2 := by
        rw [List.map_ofFn, List.sum_ofFn]
        rfl
      rw [e]
      calc 2 ≤ ∑ i, w i % 2 := h2
        _ = ∑ i, z i % 2 := Finset.sum_congr rfl (fun i _ => ((hz i).2.2.1).symm)
    · obtain ⟨i, hi⟩ := h8
      exact ⟨z i, hmem i, (hz i).2.2.2.1 hi⟩
  obtain ⟨s, hs⟩ := hG hcond
  exact ⟨s * u, fun i => (hz i).2.2.2.2 s (hs (z i) (hmem i))⟩

theorem amgm7 (x : Fin 7 → ℝ) (hx : ∀ i, 0 ≤ x i) : ∏ i, x i ≤ ((∑ i, x i) / 7) ^ 7 := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin 7 => (1 : ℝ) / 7) x
    (fun _ _ => by norm_num) (by simp) (fun i _ => hx i)
  have h2 : ∑ i : Fin 7, (1 : ℝ) / 7 * x i = (∑ i, x i) / 7 := by
    rw [← Finset.mul_sum]
    ring
  rw [h2] at h
  have h3 : (∏ i, x i ^ ((1 : ℝ) / 7)) ^ 7 = ∏ i, x i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i)]
    norm_num
  rw [← h3]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hx i) _)) h 7

/-- The primes of the sieve. -/
def PL : List ℕ := [31, 37, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

theorem PL_prime : ∀ p ∈ PL, p.Prime ∧ 7 < p := by
  intro p hp
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by norm_num⟩

/-- The step, from the sieves of all the primes of the list. -/
theorem main_of_sieves (hS : ∀ p ∈ PL, Sieve p) (w : Fin 7 → ℕ) (hpos : ∀ i, 0 < w i)
    (herase : ∀ i₀ : Fin 7, (Finset.univ.erase i₀).gcd w = 1)
    (hsmall : ∀ j : ℕ, 2 ≤ j → j ≤ 8 → ∃ i : Fin 7, j ∣ w i)
    (hsum : (∑ S ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 8 2) ^ 6) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 7, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((7 + 1 : ℕ) : ℝ) := by
  have hodd : ∃ i j : Fin 7, i ≠ j ∧ ¬ 2 ∣ w i ∧ ¬ 2 ∣ w j := by
    have key : ∀ i₀ : Fin 7, ∃ j, j ≠ i₀ ∧ ¬ 2 ∣ w j := by
      intro i₀
      by_contra hcon
      have hall : ∀ j, j ≠ i₀ → 2 ∣ w j := fun j hj => by
        by_contra hd
        exact hcon ⟨j, hj, hd⟩
      have h1 : 2 ∣ (Finset.univ.erase i₀).gcd w :=
        Finset.dvd_gcd (fun j hj => hall j (Finset.ne_of_mem_erase hj))
      rw [herase i₀] at h1
      have := Nat.le_of_dvd one_pos h1
      omega
    obtain ⟨j, _, hj⟩ := key 0
    obtain ⟨k, hk, hk'⟩ := key j
    exact ⟨j, k, hk.symm, hj, hk'⟩
  have h2 : 2 ≤ ∑ i, w i % 2 := by
    obtain ⟨i, j, hij, hi, hj⟩ := hodd
    have h1 := Finset.add_le_sum (f := fun i => w i % 2) (s := Finset.univ)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) hij
    have h3 : w i % 2 = 1 := by omega
    have h4 : w j % 2 = 1 := by omega
    simp only [h3, h4] at h1
    omega
  obtain ⟨i8, q8⟩ := hsmall 8 (by norm_num) (by norm_num)
  have h8 : ∃ i, w i % 8 = 0 := ⟨i8, Nat.mod_eq_zero_of_dvd q8⟩
  by_contra hcon
  have key : ∀ p ∈ PL, ∃ i, p ∣ w i := by
    intro p hp
    by_contra hnd
    have hnd' : ∀ i, ¬ p ∣ w i := fun i h => hnd ⟨i, h⟩
    obtain ⟨hP, hP7⟩ := PL_prime p hp
    obtain ⟨s, hs⟩ := norm_prime hP hP7 (hS p hp) w hnd' h2 h8
    refine hcon ⟨(s : ℝ) / ((8 * p : ℕ) : ℝ), by positivity, fun i => ?_⟩
    have h1 := lonely (by omega : 0 < p) (hs i)
    have h6 : (1 : ℝ) / ((7 + 1 : ℕ) : ℝ) = 1 / 8 := by norm_num
    rw [ge_iff_le, h6]
    exact h1
  have hd : ∀ i, w i ∣ ∏ i, w i := fun i => Finset.dvd_prod_of_mem w (Finset.mem_univ i)
  have hdp : ∀ p ∈ PL, p ∣ ∏ i, w i := fun p hp => by
    obtain ⟨i, hi⟩ := key p hp
    exact hi.trans (hd i)
  obtain ⟨_, q3⟩ := hsmall 3 (by norm_num) (by norm_num)
  obtain ⟨_, q5⟩ := hsmall 5 (by norm_num) (by norm_num)
  obtain ⟨_, q7⟩ := hsmall 7 (by norm_num) (by norm_num)
  have d0 : 8 * 3 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (q8.trans (hd _)) (q3.trans (hd _))
  have d1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d0 (q5.trans (hd _))
  have d2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d1 (q7.trans (hd _))
  have d3 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 (hdp 31 (by decide))
  have d4 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 (hdp 37 (by decide))
  have d5 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d4 (hdp 43 (by decide))
  have d6 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d5 (hdp 47 (by decide))
  have d7 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d6 (hdp 53 (by decide))
  have d8 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d7 (hdp 59 (by decide))
  have d9 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d8 (hdp 61 (by decide))
  have d10 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d9 (hdp 67 (by decide))
  have d11 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d10 (hdp 71 (by decide))
  have d12 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d11 (hdp 73 (by decide))
  have d13 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d12 (hdp 79 (by decide))
  have d14 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d13 (hdp 83 (by decide))
  have d15 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d14 (hdp 89 (by decide))
  have d16 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d15 (hdp 97 (by decide))
  have d17 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d16 (hdp 101 (by decide))
  have d18 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d17 (hdp 103 (by decide))
  have d19 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d18 (hdp 107 (by decide))
  have d20 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d19 (hdp 109 (by decide))
  have d21 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d20 (hdp 113 (by decide))
  have d22 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d21 (hdp 127 (by decide))
  have d23 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d22 (hdp 131 (by decide))
  have d24 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d23 (hdp 137 (by decide))
  have d25 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d24 (hdp 139 (by decide))
  have d26 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d25 (hdp 149 (by decide))
  have d27 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d26 (hdp 151 (by decide))
  have d28 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d27 (hdp 157 (by decide))
  have d29 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d28 (hdp 163 (by decide))
  have hPpos : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hpos i)
  have hQ : 18259876841176765835693901603001989245843108576228864280 ≤ ∏ i, w i := by
    have h1 := Nat.le_of_dvd hPpos d29
    norm_num at h1
    exact h1
  have hSb : ∑ i, w i ≤ 481890304 := by
    have h1 : ∑ i : Fin 7, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, S.gcd w := by
      calc ∑ i : Fin 7, w i
          = ∑ S ∈ Finset.univ.image (fun i : Fin 7 => ({i} : Finset (Fin 7))), S.gcd w := by
            rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
            exact Finset.sum_congr rfl (fun i _ => by simp)
        _ ≤ _ := Finset.sum_le_sum_of_subset (by
            intro S hS
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hS
            simp)
    have h3 : (Nat.choose 8 2) ^ 6 = 481890304 := by decide
    omega
  have hA := amgm7 (fun i => (w i : ℝ)) (fun i => by positivity)
  have hQ' : (18259876841176765835693901603001989245843108576228864280 : ℝ) ≤ ∏ i, (w i : ℝ) := by exact_mod_cast hQ
  have hS' : ∑ i, (w i : ℝ) ≤ 481890304 := by exact_mod_cast hSb
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg (fun i _ => by positivity)
  have hB : ((∑ i, (w i : ℝ)) / 7) ^ 7 ≤ ((481890304 : ℝ) / 7) ^ 7 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 7
  norm_num at hB
  linarith

/- ## The kernel checks -/

def c31_1 : PLift (root 31 3 1 15 = true) := ⟨by decide +kernel⟩
theorem s31 : Sieve 31 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 15, h1, by omega, c31_1.down⟩)

def c37_1 : PLift (root 37 2 1 18 = true) := ⟨by decide +kernel⟩
theorem s37 : Sieve 37 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 18, h1, by omega, c37_1.down⟩)

def c43_1 : PLift (root 43 3 1 21 = true) := ⟨by decide +kernel⟩
theorem s43 : Sieve 43 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 21, h1, by omega, c43_1.down⟩)

def c47_1 : PLift (root 47 5 1 23 = true) := ⟨by decide +kernel⟩
theorem s47 : Sieve 47 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 23, h1, by omega, c47_1.down⟩)

def c53_1 : PLift (root 53 2 1 26 = true) := ⟨by decide +kernel⟩
theorem s53 : Sieve 53 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 26, h1, by omega, c53_1.down⟩)

def c59_1 : PLift (root 59 2 1 29 = true) := ⟨by decide +kernel⟩
theorem s59 : Sieve 59 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 29, h1, by omega, c59_1.down⟩)

def c61_1 : PLift (root 61 2 1 30 = true) := ⟨by decide +kernel⟩
theorem s61 : Sieve 61 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 30, h1, by omega, c61_1.down⟩)

def c67_1 : PLift (root 67 2 1 33 = true) := ⟨by decide +kernel⟩
theorem s67 : Sieve 67 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 33, h1, by omega, c67_1.down⟩)

def c71_1 : PLift (root 71 7 1 35 = true) := ⟨by decide +kernel⟩
theorem s71 : Sieve 71 := sieve_of_cover (g := 7) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 35, h1, by omega, c71_1.down⟩)

def c73_1 : PLift (root 73 5 1 28 = true) := ⟨by decide +kernel⟩
def c73_29 : PLift (root 73 5 29 8 = true) := ⟨by decide +kernel⟩
theorem s73 : Sieve 73 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 29 with h | h
    · exact ⟨1, 28, by omega, by omega, c73_1.down⟩
    exact ⟨29, 8, by omega, by omega, c73_29.down⟩)

def c79_1 : PLift (root 79 3 1 39 = true) := ⟨by decide +kernel⟩
theorem s79 : Sieve 79 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 39, h1, by omega, c79_1.down⟩)

def c83_1 : PLift (root 83 2 1 36 = true) := ⟨by decide +kernel⟩
def c83_37 : PLift (root 83 2 37 5 = true) := ⟨by decide +kernel⟩
theorem s83 : Sieve 83 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 37 with h | h
    · exact ⟨1, 36, by omega, by omega, c83_1.down⟩
    exact ⟨37, 5, by omega, by omega, c83_37.down⟩)

def c89_1 : PLift (root 89 3 1 22 = true) := ⟨by decide +kernel⟩
def c89_23 : PLift (root 89 3 23 22 = true) := ⟨by decide +kernel⟩
theorem s89 : Sieve 89 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨1, 22, by omega, by omega, c89_1.down⟩
    exact ⟨23, 22, by omega, by omega, c89_23.down⟩)

def c97_1 : PLift (root 97 5 1 28 = true) := ⟨by decide +kernel⟩
def c97_29 : PLift (root 97 5 29 20 = true) := ⟨by decide +kernel⟩
theorem s97 : Sieve 97 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 29 with h | h
    · exact ⟨1, 28, by omega, by omega, c97_1.down⟩
    exact ⟨29, 20, by omega, by omega, c97_29.down⟩)

def c101_1 : PLift (root 101 2 1 50 = true) := ⟨by decide +kernel⟩
theorem s101 : Sieve 101 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 50, h1, by omega, c101_1.down⟩)

def c103_1 : PLift (root 103 5 1 51 = true) := ⟨by decide +kernel⟩
theorem s103 : Sieve 103 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 51, h1, by omega, c103_1.down⟩)

def c107_1 : PLift (root 107 2 1 44 = true) := ⟨by decide +kernel⟩
def c107_45 : PLift (root 107 2 45 9 = true) := ⟨by decide +kernel⟩
theorem s107 : Sieve 107 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 45 with h | h
    · exact ⟨1, 44, by omega, by omega, c107_1.down⟩
    exact ⟨45, 9, by omega, by omega, c107_45.down⟩)

def c109_1 : PLift (root 109 6 1 46 = true) := ⟨by decide +kernel⟩
def c109_47 : PLift (root 109 6 47 8 = true) := ⟨by decide +kernel⟩
theorem s109 : Sieve 109 := sieve_of_cover (g := 6) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 47 with h | h
    · exact ⟨1, 46, by omega, by omega, c109_1.down⟩
    exact ⟨47, 8, by omega, by omega, c109_47.down⟩)

def c113_1 : PLift (root 113 3 1 22 = true) := ⟨by decide +kernel⟩
def c113_23 : PLift (root 113 3 23 30 = true) := ⟨by decide +kernel⟩
def c113_53 : PLift (root 113 3 53 4 = true) := ⟨by decide +kernel⟩
theorem s113 : Sieve 113 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨1, 22, by omega, by omega, c113_1.down⟩
    rcases Nat.lt_or_ge x 53 with h | h
    · exact ⟨23, 30, by omega, by omega, c113_23.down⟩
    exact ⟨53, 4, by omega, by omega, c113_53.down⟩)

def c127_1 : PLift (root 127 3 1 23 = true) := ⟨by decide +kernel⟩
def c127_24 : PLift (root 127 3 24 31 = true) := ⟨by decide +kernel⟩
def c127_55 : PLift (root 127 3 55 9 = true) := ⟨by decide +kernel⟩
theorem s127 : Sieve 127 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 24 with h | h
    · exact ⟨1, 23, by omega, by omega, c127_1.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨24, 31, by omega, by omega, c127_24.down⟩
    exact ⟨55, 9, by omega, by omega, c127_55.down⟩)

def c131_1 : PLift (root 131 2 1 22 = true) := ⟨by decide +kernel⟩
def c131_23 : PLift (root 131 2 23 15 = true) := ⟨by decide +kernel⟩
def c131_38 : PLift (root 131 2 38 16 = true) := ⟨by decide +kernel⟩
def c131_54 : PLift (root 131 2 54 12 = true) := ⟨by decide +kernel⟩
theorem s131 : Sieve 131 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨1, 22, by omega, by omega, c131_1.down⟩
    rcases Nat.lt_or_ge x 38 with h | h
    · exact ⟨23, 15, by omega, by omega, c131_23.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨38, 16, by omega, by omega, c131_38.down⟩
    exact ⟨54, 12, by omega, by omega, c131_54.down⟩)

def c137_1 : PLift (root 137 3 1 15 = true) := ⟨by decide +kernel⟩
def c137_16 : PLift (root 137 3 16 14 = true) := ⟨by decide +kernel⟩
def c137_30 : PLift (root 137 3 30 15 = true) := ⟨by decide +kernel⟩
def c137_45 : PLift (root 137 3 45 16 = true) := ⟨by decide +kernel⟩
def c137_61 : PLift (root 137 3 61 8 = true) := ⟨by decide +kernel⟩
theorem s137 : Sieve 137 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 16 with h | h
    · exact ⟨1, 15, by omega, by omega, c137_1.down⟩
    rcases Nat.lt_or_ge x 30 with h | h
    · exact ⟨16, 14, by omega, by omega, c137_16.down⟩
    rcases Nat.lt_or_ge x 45 with h | h
    · exact ⟨30, 15, by omega, by omega, c137_30.down⟩
    rcases Nat.lt_or_ge x 61 with h | h
    · exact ⟨45, 16, by omega, by omega, c137_45.down⟩
    exact ⟨61, 8, by omega, by omega, c137_61.down⟩)

def c139_1 : PLift (root 139 2 1 15 = true) := ⟨by decide +kernel⟩
def c139_16 : PLift (root 139 2 16 14 = true) := ⟨by decide +kernel⟩
def c139_30 : PLift (root 139 2 30 9 = true) := ⟨by decide +kernel⟩
def c139_39 : PLift (root 139 2 39 16 = true) := ⟨by decide +kernel⟩
def c139_55 : PLift (root 139 2 55 15 = true) := ⟨by decide +kernel⟩
theorem s139 : Sieve 139 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 16 with h | h
    · exact ⟨1, 15, by omega, by omega, c139_1.down⟩
    rcases Nat.lt_or_ge x 30 with h | h
    · exact ⟨16, 14, by omega, by omega, c139_16.down⟩
    rcases Nat.lt_or_ge x 39 with h | h
    · exact ⟨30, 9, by omega, by omega, c139_30.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨39, 16, by omega, by omega, c139_39.down⟩
    exact ⟨55, 15, by omega, by omega, c139_55.down⟩)

def c149_1 : PLift (root 149 2 1 14 = true) := ⟨by decide +kernel⟩
def c149_15 : PLift (root 149 2 15 8 = true) := ⟨by decide +kernel⟩
def c149_23 : PLift (root 149 2 23 8 = true) := ⟨by decide +kernel⟩
def c149_31 : PLift (root 149 2 31 9 = true) := ⟨by decide +kernel⟩
def c149_40 : PLift (root 149 2 40 14 = true) := ⟨by decide +kernel⟩
def c149_54 : PLift (root 149 2 54 16 = true) := ⟨by decide +kernel⟩
def c149_70 : PLift (root 149 2 70 5 = true) := ⟨by decide +kernel⟩
theorem s149 : Sieve 149 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 15 with h | h
    · exact ⟨1, 14, by omega, by omega, c149_1.down⟩
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨15, 8, by omega, by omega, c149_15.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨23, 8, by omega, by omega, c149_23.down⟩
    rcases Nat.lt_or_ge x 40 with h | h
    · exact ⟨31, 9, by omega, by omega, c149_31.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨40, 14, by omega, by omega, c149_40.down⟩
    rcases Nat.lt_or_ge x 70 with h | h
    · exact ⟨54, 16, by omega, by omega, c149_54.down⟩
    exact ⟨70, 5, by omega, by omega, c149_70.down⟩)

def c151_1 : PLift (root 151 6 1 14 = true) := ⟨by decide +kernel⟩
def c151_15 : PLift (root 151 6 15 8 = true) := ⟨by decide +kernel⟩
def c151_23 : PLift (root 151 6 23 8 = true) := ⟨by decide +kernel⟩
def c151_31 : PLift (root 151 6 31 9 = true) := ⟨by decide +kernel⟩
def c151_40 : PLift (root 151 6 40 15 = true) := ⟨by decide +kernel⟩
def c151_55 : PLift (root 151 6 55 16 = true) := ⟨by decide +kernel⟩
def c151_71 : PLift (root 151 6 71 5 = true) := ⟨by decide +kernel⟩
theorem s151 : Sieve 151 := sieve_of_cover (g := 6) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 15 with h | h
    · exact ⟨1, 14, by omega, by omega, c151_1.down⟩
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨15, 8, by omega, by omega, c151_15.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨23, 8, by omega, by omega, c151_23.down⟩
    rcases Nat.lt_or_ge x 40 with h | h
    · exact ⟨31, 9, by omega, by omega, c151_31.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨40, 15, by omega, by omega, c151_40.down⟩
    rcases Nat.lt_or_ge x 71 with h | h
    · exact ⟨55, 16, by omega, by omega, c151_55.down⟩
    exact ⟨71, 5, by omega, by omega, c151_71.down⟩)

def c157_1 : PLift (root 157 5 1 7 = true) := ⟨by decide +kernel⟩
def c157_8 : PLift (root 157 5 8 7 = true) := ⟨by decide +kernel⟩
def c157_15 : PLift (root 157 5 15 8 = true) := ⟨by decide +kernel⟩
def c157_23 : PLift (root 157 5 23 8 = true) := ⟨by decide +kernel⟩
def c157_31 : PLift (root 157 5 31 8 = true) := ⟨by decide +kernel⟩
def c157_39 : PLift (root 157 5 39 8 = true) := ⟨by decide +kernel⟩
def c157_47 : PLift (root 157 5 47 8 = true) := ⟨by decide +kernel⟩
def c157_55 : PLift (root 157 5 55 15 = true) := ⟨by decide +kernel⟩
def c157_70 : PLift (root 157 5 70 9 = true) := ⟨by decide +kernel⟩
theorem s157 : Sieve 157 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 8 with h | h
    · exact ⟨1, 7, by omega, by omega, c157_1.down⟩
    rcases Nat.lt_or_ge x 15 with h | h
    · exact ⟨8, 7, by omega, by omega, c157_8.down⟩
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨15, 8, by omega, by omega, c157_15.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨23, 8, by omega, by omega, c157_23.down⟩
    rcases Nat.lt_or_ge x 39 with h | h
    · exact ⟨31, 8, by omega, by omega, c157_31.down⟩
    rcases Nat.lt_or_ge x 47 with h | h
    · exact ⟨39, 8, by omega, by omega, c157_39.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨47, 8, by omega, by omega, c157_47.down⟩
    rcases Nat.lt_or_ge x 70 with h | h
    · exact ⟨55, 15, by omega, by omega, c157_55.down⟩
    exact ⟨70, 9, by omega, by omega, c157_70.down⟩)

def c163_1 : PLift (root 163 2 1 7 = true) := ⟨by decide +kernel⟩
def c163_8 : PLift (root 163 2 8 7 = true) := ⟨by decide +kernel⟩
def c163_15 : PLift (root 163 2 15 1 = true) := ⟨by decide +kernel⟩
def c163_16 : PLift (root 163 2 16 7 = true) := ⟨by decide +kernel⟩
def c163_23 : PLift (root 163 2 23 1 = true) := ⟨by decide +kernel⟩
def c163_24 : PLift (root 163 2 24 7 = true) := ⟨by decide +kernel⟩
def c163_31 : PLift (root 163 2 31 1 = true) := ⟨by decide +kernel⟩
def c163_32 : PLift (root 163 2 32 6 = true) := ⟨by decide +kernel⟩
def c163_38 : PLift (root 163 2 38 1 = true) := ⟨by decide +kernel⟩
def c163_39 : PLift (root 163 2 39 8 = true) := ⟨by decide +kernel⟩
def c163_47 : PLift (root 163 2 47 8 = true) := ⟨by decide +kernel⟩
def c163_55 : PLift (root 163 2 55 8 = true) := ⟨by decide +kernel⟩
def c163_63 : PLift (root 163 2 63 7 = true) := ⟨by decide +kernel⟩
def c163_70 : PLift (root 163 2 70 8 = true) := ⟨by decide +kernel⟩
def c163_78 : PLift (root 163 2 78 4 = true) := ⟨by decide +kernel⟩
theorem s163 : Sieve 163 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 8 with h | h
    · exact ⟨1, 7, by omega, by omega, c163_1.down⟩
    rcases Nat.lt_or_ge x 15 with h | h
    · exact ⟨8, 7, by omega, by omega, c163_8.down⟩
    rcases Nat.lt_or_ge x 16 with h | h
    · exact ⟨15, 1, by omega, by omega, c163_15.down⟩
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨16, 7, by omega, by omega, c163_16.down⟩
    rcases Nat.lt_or_ge x 24 with h | h
    · exact ⟨23, 1, by omega, by omega, c163_23.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨24, 7, by omega, by omega, c163_24.down⟩
    rcases Nat.lt_or_ge x 32 with h | h
    · exact ⟨31, 1, by omega, by omega, c163_31.down⟩
    rcases Nat.lt_or_ge x 38 with h | h
    · exact ⟨32, 6, by omega, by omega, c163_32.down⟩
    rcases Nat.lt_or_ge x 39 with h | h
    · exact ⟨38, 1, by omega, by omega, c163_38.down⟩
    rcases Nat.lt_or_ge x 47 with h | h
    · exact ⟨39, 8, by omega, by omega, c163_39.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨47, 8, by omega, by omega, c163_47.down⟩
    rcases Nat.lt_or_ge x 63 with h | h
    · exact ⟨55, 8, by omega, by omega, c163_55.down⟩
    rcases Nat.lt_or_ge x 70 with h | h
    · exact ⟨63, 7, by omega, by omega, c163_63.down⟩
    rcases Nat.lt_or_ge x 78 with h | h
    · exact ⟨70, 8, by omega, by omega, c163_70.down⟩
    exact ⟨78, 4, by omega, by omega, c163_78.down⟩)

theorem allSieves : ∀ p ∈ PL, Sieve p := by
  intro p hp
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [s31, s37, s43, s47, s53, s59, s61, s67, s71, s73, s79, s83, s89, s97, s101, s103, s107, s109, s113, s127, s131, s137, s139, s149, s151, s157, s163]

end LR8

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1.H3 := by
  intro w hpos _ _ herase hsmall _ _ _ hsum
  exact LR8.main_of_sieves LR8.allSieves w hpos herase hsmall hsum

import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1
import Mathlib.Data.List.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.Ring.Nat

namespace OddWeirdPrimeWheel13

private def wheel : ℕ := 96192759682482119853328425949563698712343813919172976158104477319333745612481875498805879175589072651261284189679678167647067832320000000000000000000000

private theorem factorial_eq_wheel : Nat.factorial 97 = wheel := by decide +kernel

private def eligible (p : ℕ) : Bool :=
  if p ≤ 97 then p.minFac == p else p.gcd wheel == 1

def primes : List ℕ := (List.range' 11 9177).filter eligible

theorem sorted : primes.Pairwise (· < ·) :=
  (List.pairwise_lt_range' 1).sublist List.filter_sublist

theorem safe : ∀ p ∈ primes, 2 ≤ p := by
  intro p hp
  rw [primes, List.mem_filter, List.mem_range'] at hp
  obtain ⟨⟨j, hj, hj'⟩, _⟩ := hp
  simp at hj'
  omega

theorem complete (p : ℕ) (hlo : 11 ≤ p) (hhi : p ≤ 9187) (hp : p.Prime) : p ∈ primes := by
  rw [primes, List.mem_filter, List.mem_range']
  refine ⟨⟨p - 11, by omega, by omega⟩, ?_⟩
  unfold eligible
  split
  · simp [hp.minFac_eq]
  · have h := hp.coprime_factorial_of_lt (by omega : 97 < p)
    exact beq_iff_eq.mpr (by rw [← factorial_eq_wheel]; exact h)
private def literalBlock : ℕ → List ℕ
  | 0 => [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]
  | 1 => [173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331]
  | 2 => [337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491]
  | 3 => [499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653]
  | 4 => [659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811]
  | 5 => [821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971]
  | 6 => [977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129]
  | 7 => [1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297]
  | 8 => [1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459]
  | 9 => [1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619]
  | 10 => [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777]
  | 11 => [1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933]
  | 12 => [1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099]
  | 13 => [2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251]
  | 14 => [2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423]
  | 15 => [2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579]
  | 16 => [2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]
  | 17 => [2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903]
  | 18 => [2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067]
  | 19 => [3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229]
  | 20 => [3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391]
  | 21 => [3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547]
  | 22 => [3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709]
  | 23 => [3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863]
  | 24 => [3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027]
  | 25 => [4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177]
  | 26 => [4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357]
  | 27 => [4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517]
  | 28 => [4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679]
  | 29 => [4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831]
  | 30 => [4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999]
  | 31 => [5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153]
  | 32 => [5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323]
  | 33 => [5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483]
  | 34 => [5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641]
  | 35 => [5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801]
  | 36 => [5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953]
  | 37 => [5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121]
  | 38 => [6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287]
  | 39 => [6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449]
  | 40 => [6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607]
  | 41 => [6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763]
  | 42 => [6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917]
  | 43 => [6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079]
  | 44 => [7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253]
  | 45 => [7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411]
  | 46 => [7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577]
  | 47 => [7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727]
  | 48 => [7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883]
  | 49 => [7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059]
  | 50 => [8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221]
  | 51 => [8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377]
  | 52 => [8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543]
  | 53 => [8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699]
  | 54 => [8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863]
  | 55 => [8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013]
  | 56 => [9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187]
  | _ => []

private def computedBlock (j : ℕ) : List ℕ :=
  (List.range' (11 + 161 * j) 161).filter eligible

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock0 : literalBlock 0 = computedBlock 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock1 : literalBlock 1 = computedBlock 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock2 : literalBlock 2 = computedBlock 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock3 : literalBlock 3 = computedBlock 3 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock4 : literalBlock 4 = computedBlock 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock5 : literalBlock 5 = computedBlock 5 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock6 : literalBlock 6 = computedBlock 6 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock7 : literalBlock 7 = computedBlock 7 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock8 : literalBlock 8 = computedBlock 8 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock9 : literalBlock 9 = computedBlock 9 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock10 : literalBlock 10 = computedBlock 10 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock11 : literalBlock 11 = computedBlock 11 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock12 : literalBlock 12 = computedBlock 12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock13 : literalBlock 13 = computedBlock 13 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock14 : literalBlock 14 = computedBlock 14 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock15 : literalBlock 15 = computedBlock 15 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock16 : literalBlock 16 = computedBlock 16 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock17 : literalBlock 17 = computedBlock 17 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock18 : literalBlock 18 = computedBlock 18 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock19 : literalBlock 19 = computedBlock 19 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock20 : literalBlock 20 = computedBlock 20 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock21 : literalBlock 21 = computedBlock 21 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock22 : literalBlock 22 = computedBlock 22 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock23 : literalBlock 23 = computedBlock 23 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock24 : literalBlock 24 = computedBlock 24 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock25 : literalBlock 25 = computedBlock 25 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock26 : literalBlock 26 = computedBlock 26 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock27 : literalBlock 27 = computedBlock 27 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock28 : literalBlock 28 = computedBlock 28 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock29 : literalBlock 29 = computedBlock 29 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock30 : literalBlock 30 = computedBlock 30 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock31 : literalBlock 31 = computedBlock 31 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock32 : literalBlock 32 = computedBlock 32 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock33 : literalBlock 33 = computedBlock 33 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock34 : literalBlock 34 = computedBlock 34 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock35 : literalBlock 35 = computedBlock 35 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock36 : literalBlock 36 = computedBlock 36 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock37 : literalBlock 37 = computedBlock 37 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock38 : literalBlock 38 = computedBlock 38 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock39 : literalBlock 39 = computedBlock 39 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock40 : literalBlock 40 = computedBlock 40 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock41 : literalBlock 41 = computedBlock 41 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock42 : literalBlock 42 = computedBlock 42 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock43 : literalBlock 43 = computedBlock 43 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock44 : literalBlock 44 = computedBlock 44 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock45 : literalBlock 45 = computedBlock 45 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock46 : literalBlock 46 = computedBlock 46 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock47 : literalBlock 47 = computedBlock 47 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock48 : literalBlock 48 = computedBlock 48 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock49 : literalBlock 49 = computedBlock 49 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock50 : literalBlock 50 = computedBlock 50 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock51 : literalBlock 51 = computedBlock 51 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock52 : literalBlock 52 = computedBlock 52 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock53 : literalBlock 53 = computedBlock 53 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock54 : literalBlock 54 = computedBlock 54 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock55 : literalBlock 55 = computedBlock 55 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedBlock56 : literalBlock 56 = computedBlock 56 := by
  decide +kernel

set_option maxHeartbeats 800000 in
private theorem computed_eq_literal (j : ℕ) (hj : j < 57) : literalBlock j = computedBlock j := by
  interval_cases j
  · exact checkedBlock0
  · exact checkedBlock1
  · exact checkedBlock2
  · exact checkedBlock3
  · exact checkedBlock4
  · exact checkedBlock5
  · exact checkedBlock6
  · exact checkedBlock7
  · exact checkedBlock8
  · exact checkedBlock9
  · exact checkedBlock10
  · exact checkedBlock11
  · exact checkedBlock12
  · exact checkedBlock13
  · exact checkedBlock14
  · exact checkedBlock15
  · exact checkedBlock16
  · exact checkedBlock17
  · exact checkedBlock18
  · exact checkedBlock19
  · exact checkedBlock20
  · exact checkedBlock21
  · exact checkedBlock22
  · exact checkedBlock23
  · exact checkedBlock24
  · exact checkedBlock25
  · exact checkedBlock26
  · exact checkedBlock27
  · exact checkedBlock28
  · exact checkedBlock29
  · exact checkedBlock30
  · exact checkedBlock31
  · exact checkedBlock32
  · exact checkedBlock33
  · exact checkedBlock34
  · exact checkedBlock35
  · exact checkedBlock36
  · exact checkedBlock37
  · exact checkedBlock38
  · exact checkedBlock39
  · exact checkedBlock40
  · exact checkedBlock41
  · exact checkedBlock42
  · exact checkedBlock43
  · exact checkedBlock44
  · exact checkedBlock45
  · exact checkedBlock46
  · exact checkedBlock47
  · exact checkedBlock48
  · exact checkedBlock49
  · exact checkedBlock50
  · exact checkedBlock51
  · exact checkedBlock52
  · exact checkedBlock53
  · exact checkedBlock54
  · exact checkedBlock55
  · exact checkedBlock56

private theorem joinBlocks (n : ℕ) :
    (List.range n).flatMap computedBlock =
      (List.range' 11 (161 * n)).filter eligible := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, computedBlock,
      ← List.filter_append, Nat.mul_succ, ← List.range'_append_1]

def literalPrimes : List ℕ := [
  11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383,
  389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733,
  739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857,
  859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983,
  991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097,
  1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231,
  1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
  1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493,
  1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759,
  1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907,
  1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053,
  2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203,
  2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339,
  2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459,
  2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633,
  2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887,
  2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041,
  3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209,
  3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347,
  3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511,
  3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631,
  3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779,
  3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923,
  3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079,
  4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231,
  4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391,
  4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547,
  4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691,
  4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871,
  4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003,
  5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167,
  5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333,
  5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479,
  5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647,
  5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791,
  5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923,
  5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101,
  6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263,
  6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379,
  6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571,
  6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733,
  6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883,
  6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027,
  7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213,
  7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411,
  7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549,
  7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691,
  7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873,
  7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053,
  8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219,
  8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369,
  8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543,
  8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699,
  8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839,
  8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011,
  9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181,
  9187]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem literalPrimes_chunks : literalPrimes = (List.range 57).flatMap literalBlock := by
  decide +kernel

theorem literalPrimes_eq : literalPrimes = primes := by
  rw [literalPrimes_chunks]
  trans (List.range 57).flatMap computedBlock
  · apply List.flatMap_congr
    intro j hj
    exact computed_eq_literal j (List.mem_range.mp hj)
  · exact joinBlocks 57

end OddWeirdPrimeWheel13

namespace OddWeirdCoverage13

private def denominator (ps : List ℕ) : ℕ :=
  (ps.map (fun p => p - 1)).prod

private theorem denominator_pos {ps : List ℕ} (h : ∀ p ∈ ps, 2 ≤ p) :
    0 < denominator ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (show 0 < p - 1 by omega) (ih fun q hq => h q (by simp [hq]))

private theorem cross_trans {a b c d e f : ℕ} (hd : 0 < d)
    (hab : a * d ≤ c * b) (hbc : c * f ≤ e * d) : a * f ≤ e * b := by
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    (a * f) * d = (a * d) * f := by ring
    _ ≤ (c * b) * f := Nat.mul_le_mul_right _ hab
    _ = (c * f) * b := by ring
    _ ≤ (e * d) * b := Nat.mul_le_mul_right _ hbc
    _ = (e * b) * d := by ring

private theorem ratio_shift {p : ℕ} {ps : List ℕ} {k : ℕ}
    (hk : k ≤ ps.length) (h : ∀ q ∈ ps, p ≤ q) :
    (ps.take k).prod * denominator ((p :: ps).take k) ≤
      ((p :: ps).take k).prod * denominator (ps.take k) := by
  cases k with
  | zero => simp [denominator]
  | succ k =>
    have hkm : k < ps.length := by omega
    let q := ps[k]
    have hq : p ≤ q := h _ (List.getElem_mem hkm)
    have hmono : q * (p - 1) ≤ p * (q - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_one,
        Nat.mul_comm q p]
      omega
    rw [List.take_succ_cons, ← List.take_concat_get hkm, List.concat_eq_append]
    simp only [denominator, List.prod_cons, List.prod_append, List.map_cons, List.map_append,
      List.map_nil, List.prod_nil, Nat.mul_one]
    change ((ps.take k).prod * q) * ((p - 1) * denominator (ps.take k)) ≤
      (p * (ps.take k).prod) * (denominator (ps.take k) * (q - 1))
    calc
      _ = q * (p - 1) * ((ps.take k).prod * denominator (ps.take k)) := by ring
      _ ≤ p * (q - 1) * ((ps.take k).prod * denominator (ps.take k)) :=
        Nat.mul_le_mul_right _ hmono
      _ = _ := by ring

private theorem take_ratio_ge_sublist {ps qs : List ℕ} (h : qs.Sublist ps)
    (hs : ps.Pairwise (· ≤ ·)) (hp : ∀ p ∈ ps, 2 ≤ p) :
    qs.prod * denominator (ps.take qs.length) ≤
      (ps.take qs.length).prod * denominator qs := by
  induction h with
  | slnil => simp [denominator]
  | @cons qs ps p h ih =>
    rw [List.pairwise_cons] at hs
    have hp' : ∀ q ∈ ps, 2 ≤ q := fun q hq => hp q (by simp [hq])
    exact cross_trans (denominator_pos fun q hq => hp' q (List.mem_of_mem_take hq))
      (ih hs.2 hp') (ratio_shift h.length_le hs.1)
  | @cons_cons qs ps p h ih =>
    rw [List.pairwise_cons] at hs
    have hp' : ∀ q ∈ ps, 2 ≤ q := fun q hq => hp q (by simp [hq])
    simp only [List.length_cons, List.take_succ_cons, List.prod_cons, denominator, List.map_cons]
    change (p * qs.prod) * ((p - 1) * denominator (ps.take qs.length)) ≤
      (p * (ps.take qs.length).prod) * ((p - 1) * denominator qs)
    calc
      _ = (qs.prod * denominator (ps.take qs.length)) * (p * (p - 1)) := by ring
      _ ≤ ((ps.take qs.length).prod * denominator qs) * (p * (p - 1)) :=
        Nat.mul_le_mul_right _ (ih hs.2 hp')
      _ = _ := by ring

private theorem take_prod_shift {p : ℕ} {ps : List ℕ} {k : ℕ}
    (hk : k ≤ ps.length) (h : ∀ q ∈ ps, p ≤ q) :
    ((p :: ps).take k).prod ≤ (ps.take k).prod := by
  cases k with
  | zero => simp
  | succ k =>
    have hkm : k < ps.length := by omega
    rw [List.take_succ_cons, ← List.take_concat_get hkm, List.concat_eq_append, List.prod_append]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left ((ps.take k).prod) (h _ (List.getElem_mem hkm))

private theorem take_prod_le_sublist {ps qs : List ℕ} (h : qs.Sublist ps)
    (hs : ps.Pairwise (· ≤ ·)) : (ps.take qs.length).prod ≤ qs.prod := by
  induction h with
  | slnil => simp
  | @cons qs ps p h ih =>
    rw [List.pairwise_cons] at hs
    exact (take_prod_shift h.length_le hs.1).trans (ih hs.2)
  | @cons_cons qs ps p h ih =>
    rw [List.pairwise_cons] at hs
    simpa [List.take_succ_cons] using Nat.mul_le_mul_left p (ih hs.2)

private def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geometric p e + p ^ (e + 1)

private theorem geometric_one (p : ℕ) : geometric p 1 = p + 1 := by
  simp [geometric, Nat.add_comm]

private theorem geometric_eq_sum (p e : ℕ) :
    geometric p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geometric]
  | succ e ih => rw [Finset.sum_range_succ, geometric, ih]

private theorem geometric_upper (p e : ℕ) (hp : 2 ≤ p) :
    geometric p e * (p - 1) ≤ p ^ (e + 1) := by
  have hg : geometric p e * (p - 1) + 1 = p ^ (e + 1) := by
    rw [geometric_eq_sum]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using geom_sum_mul_add (p - 1) (e + 1)
  omega

private def weightedProd (e : ℕ → ℕ) (ps : List ℕ) : ℕ :=
  (ps.map fun p => p ^ e p).prod

private def weightedSigma (e : ℕ → ℕ) (ps : List ℕ) : ℕ :=
  (ps.map fun p => geometric p (e p)).prod

private theorem weighted_ratio (e : ℕ → ℕ) {ps : List ℕ} (h : ∀ p ∈ ps, 2 ≤ p) :
    weightedSigma e ps * denominator ps ≤ weightedProd e ps * ps.prod := by
  induction ps with
  | nil => simp [denominator, weightedSigma, weightedProd]
  | cons p ps ih =>
    have hp := geometric_upper p (e p) (h p (by simp))
    have ht := ih (fun q hq => h q (by simp [hq]))
    change (geometric p (e p) * weightedSigma e ps) * ((p - 1) * denominator ps) ≤
      (p ^ e p * weightedProd e ps) * (p * ps.prod)
    calc
      _ = (geometric p (e p) * (p - 1)) * (weightedSigma e ps * denominator ps) := by ring
      _ ≤ p ^ (e p + 1) * (weightedProd e ps * ps.prod) := Nat.mul_le_mul hp ht
      _ = _ := by rw [pow_succ]; ring

private theorem weighted_ratio_le_available {ps qs : List ℕ} (h : qs.Sublist ps)
    (hs : ps.Pairwise (· ≤ ·)) (hp : ∀ p ∈ ps, 2 ≤ p) (e : ℕ → ℕ) :
    weightedSigma e qs * denominator (ps.take qs.length) ≤
      weightedProd e qs * (ps.take qs.length).prod := by
  rw [Nat.mul_comm (weightedProd e qs)]
  exact cross_trans (denominator_pos fun p hm => hp p (h.subset hm))
    (by simpa only [Nat.mul_comm (weightedProd e qs)] using
      weighted_ratio e (fun p hm => hp p (h.subset hm))) (take_ratio_ge_sublist h hs hp)

private theorem may_abound {ps qs : List ℕ} (h : qs.Sublist ps)
    (hs : ps.Pairwise (· ≤ ·)) (hp : ∀ p ∈ ps, 2 ≤ p) (e : ℕ → ℕ) {b s : ℕ}
    (hab : b * weightedProd e qs < s * weightedSigma e qs) :
    b * denominator (ps.take qs.length) < s * (ps.take qs.length).prod := by
  let d := denominator (ps.take qs.length)
  have hpos : 0 < d := denominator_pos fun p hm => hp p (List.mem_of_mem_take hm)
  have hratio := weighted_ratio_le_available h hs hp e
  change weightedSigma e qs * d ≤ weightedProd e qs * (ps.take qs.length).prod at hratio
  have hmul := Nat.mul_lt_mul_of_pos_right hab hpos
  by_contra! hno
  change s * (ps.take qs.length).prod ≤ b * d at hno
  have hwrong : s * weightedSigma e qs * d ≤ b * weightedProd e qs * d := calc
    _ = s * (weightedSigma e qs * d) := by ring
    _ ≤ s * (weightedProd e qs * (ps.take qs.length).prod) := Nat.mul_le_mul_left _ hratio
    _ = (s * (ps.take qs.length).prod) * weightedProd e qs := by ring
    _ ≤ (b * d) * weightedProd e qs := Nat.mul_le_mul_right _ hno
    _ = _ := by ring
  exact (not_le_of_gt hmul) hwrong

private theorem last_prime_lower {a s p e : ℕ} (ha : s < a) (hp : 2 ≤ p) (he : 0 < e)
    (hdef : s * geometric p e < a * p ^ e) :
    s / (a - s) + 1 ≤ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hp0 : 0 < p := by omega
  have hgeo : p ^ k ≤ geometric p k := by
    cases k with
    | zero => simp [geometric]
    | succ k => simp only [geometric]; omega
  have hpart : (p + 1) * p ^ k ≤ geometric p (k + 1) := by
    rw [Nat.add_mul, Nat.one_mul, ← pow_succ', geometric, Nat.add_comm]
    exact Nat.add_le_add_right hgeo _
  have hlt : (s * (p + 1)) * p ^ k < (a * p) * p ^ k := calc
    _ = s * ((p + 1) * p ^ k) := by ring
    _ ≤ s * geometric p (k + 1) := Nat.mul_le_mul_left _ hpart
    _ < a * p ^ (k + 1) := hdef
    _ = _ := by rw [pow_succ', Nat.mul_assoc]
  have hsmall : s * (p + 1) < a * p := Nat.lt_of_mul_lt_mul_right hlt
  have hlower : s < p * (a - s) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm p a, Nat.mul_comm p s]
    rw [Nat.mul_succ] at hsmall
    omega
  exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).2 hlower)

private theorem product_le_weighted (e : ℕ → ℕ) {ps : List ℕ}
    (h : ∀ p ∈ ps, 2 ≤ p) (he : ∀ p ∈ ps, 0 < e p) :
    ps.prod ≤ weightedProd e ps := by
  induction ps with
  | nil => simp [weightedProd]
  | cons p ps ih =>
    have hp : 0 < p := (by decide : 0 < 2).trans_le (h p (by simp))
    have he' : 1 ≤ e p := he p (by simp)
    have hpow : p ≤ p ^ e p := by simpa using Nat.pow_le_pow_right hp he'
    exact Nat.mul_le_mul hpow (ih (fun q hq => h q (by simp [hq])) fun q hq => he q (by simp [hq]))

private theorem suffix_product_bound {ps qs : List ℕ} {r q w : ℕ}
    (h : (qs ++ [r]).Sublist ps) (hs : ps.Pairwise (· ≤ ·))
    (hp : ∀ p ∈ ps, 2 ≤ p) (hr : r ≤ q) (hw : 0 < w) (e : ℕ → ℕ)
    (he : ∀ p ∈ qs, 0 < e p) :
    (ps.take (qs.length + 1)).prod ≤ weightedProd e qs * q ^ w := by
  have hsub := take_prod_le_sublist h hs
  rw [List.length_append, List.length_singleton, List.prod_append] at hsub
  simp only [List.prod_cons, List.prod_nil, Nat.mul_one] at hsub
  have h2r := hp r (h.subset (by simp))
  have hq : 0 < q := (by decide : 0 < 2).trans_le (h2r.trans hr)
  have hqpow : q ≤ q ^ w := by simpa using Nat.pow_le_pow_right hq hw
  have htail := product_le_weighted e (fun p hm => hp p (h.subset (by simp [hm]))) he
  exact hsub.trans (Nat.mul_le_mul htail (hr.trans hqpow))

private theorem suffix_ratio_bound {ps qs : List ℕ} {r q w : ℕ}
    (h : (qs ++ [r]).Sublist ps) (hs : ps.Pairwise (· ≤ ·))
    (hp : ∀ p ∈ ps, 2 ≤ p) (hr : r ≤ q) (e : ℕ → ℕ) :
    (weightedSigma e qs * geometric q w) * denominator (ps.take (qs.length + 1)) ≤
      (weightedProd e qs * q ^ w) * (ps.take (qs.length + 1)).prod := by
  have h2r := hp r (h.subset (by simp))
  have h2q := h2r.trans hr
  have hmono : q * (r - 1) ≤ r * (q - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_one, Nat.mul_comm q r]
    omega
  have hg : geometric q w * (q - 1) ≤ q * q ^ w := by
    simpa only [pow_succ'] using geometric_upper q w h2q
  have hlast : geometric q w * (r - 1) ≤ q ^ w * r := by
    rw [Nat.mul_comm (q ^ w)]
    exact cross_trans (show 0 < q - 1 by omega) hg hmono
  have hsmall := weighted_ratio e (ps := qs) (fun p hm => hp p (h.subset (by simp [hm])))
  have hcross : (weightedSigma e qs * geometric q w) * denominator (qs ++ [r]) ≤
      (qs ++ [r]).prod * (weightedProd e qs * q ^ w) := by
    rw [denominator, List.map_append, List.prod_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
    change (weightedSigma e qs * geometric q w) * (denominator qs * (r - 1)) ≤
      (qs.prod * r) * (weightedProd e qs * q ^ w)
    calc
      _ = (weightedSigma e qs * denominator qs) * (geometric q w * (r - 1)) := by ring
      _ ≤ (weightedProd e qs * qs.prod) * (q ^ w * r) := Nat.mul_le_mul hsmall hlast
      _ = _ := by ring
  have hlist := take_ratio_ge_sublist h hs hp
  rw [List.length_append, List.length_singleton] at hlist
  rw [Nat.mul_comm (weightedProd e qs * q ^ w)]
  exact cross_trans (denominator_pos fun p hm => hp p (h.subset hm)) hcross hlist

private theorem pow_le_geometric (p e : ℕ) : p ^ e ≤ geometric p e := by
  cases e with
  | zero => simp [geometric]
  | succ e => simp only [geometric]; omega

private theorem last_prime_upper {a s p e : ℕ} (ha : s < a) (hp : 2 ≤ p)
    (hab : a * p ^ e < s * geometric p e) : p ≤ (a - 1) / (a - s) := by
  have hmul := Nat.mul_lt_mul_of_pos_right hab (show 0 < p - 1 by omega)
  have hlt : a * (p - 1) * p ^ e < s * p * p ^ e := calc
    _ = a * p ^ e * (p - 1) := by ring
    _ < s * geometric p e * (p - 1) := hmul
    _ = s * (geometric p e * (p - 1)) := by ring
    _ ≤ s * p ^ (e + 1) := Nat.mul_le_mul_left _ (geometric_upper p e hp)
    _ = _ := by rw [pow_succ', Nat.mul_assoc]
  have hcmp := Nat.lt_of_mul_lt_mul_right hlt
  rw [Nat.mul_sub_left_distrib, Nat.mul_one] at hcmp
  have hbound : (a - s) * p < a := by rw [Nat.sub_mul]; omega
  exact (Nat.le_div_iff_mul_le (by omega)).2
    (show p * (a - s) ≤ a - 1 by rw [Nat.mul_comm]; omega)

private def limit : ℕ := 627225474386306

private def powerCases (p multiplier bound : ℕ) (test : ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, power, geom =>
    if bound < multiplier * power then true
    else test power geom &&
      powerCases p multiplier bound test fuel (power * p) (geom + power * p)

private theorem powerCases_complete {p multiplier bound : ℕ} {test : ℕ → ℕ → Bool}
    {fuel start e : ℕ} (hp : 0 < p) (hstart : start ≤ e) (hfuel : e < start + fuel)
    (hb : multiplier * (p ^ e) ≤ bound)
    (h : powerCases p multiplier bound test fuel (p ^ start) (geometric p start) = true) :
    test (p ^ e) (geometric p e) = true := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    have hlim := (Nat.mul_le_mul_left multiplier (Nat.pow_le_pow_right hp hstart)).trans hb
    rw [powerCases, if_neg (not_lt_of_ge hlim)] at h
    rcases eq_or_lt_of_le hstart with rfl | hlt
    · exact (Bool.and_eq_true _ _).mp h |>.1
    · have htail := (Bool.and_eq_true _ _).mp h |>.2
      rw [← pow_succ] at htail
      exact ih (start := start + 1) (by omega) (by omega) htail

private def finalCheck (accepted : ℕ → Bool) (least b s : ℕ) : Bool :=
  let low := max least (797161 * s / (1062882 * b - 797161 * s) + 1)
  let high := min (limit / b) ((3188646 * b - 1) / (3188646 * b - 2391484 * s))
  (List.range' low (high + 1 - low)).all fun p =>
    powerCases p b limit (fun power geometricSum =>
      let b' := b * power
      let s' := s * geometricSum
      if accepted b' then true
      else if 3188646 * b' < 2391484 * s' ∧ 797161 * s' < 1062882 * b'
      then p.minFac != p else true) 17 p (p + 1)

private theorem final_complete {accepted : ℕ → Bool} {least b s q w : ℕ}
    (hl : least ≤ q) (hp : q.Prime) (hw : 0 < w ∧ w ≤ 17)
    (hb : b * q ^ w ≤ limit) (hproper : 2391484 * s < 3188646 * b)
    (hab : 3188646 * (b * q ^ w) < 2391484 * (s * geometric q w))
    (hdef : 797161 * (s * geometric q w) < 1062882 * (b * q ^ w))
    (hcheck : finalCheck accepted least b s = true) : accepted (b * q ^ w) = true := by
  have hproperPrev : 797161 * s < 1062882 * b := by
    by_contra! h
    have hmul := Nat.mul_le_mul h (pow_le_geometric q w)
    rw [Nat.mul_assoc, Nat.mul_assoc] at hmul
    exact (not_le_of_gt hdef) hmul
  have ha := last_prime_upper hproper hp.two_le (by simpa only [Nat.mul_assoc] using hab)
  have hd := last_prime_lower hproperPrev hp.two_le hw.1 (by simpa only [Nat.mul_assoc] using hdef)
  have hbpos : 0 < b := by omega
  have hqpow : q ≤ q ^ w := by simpa using Nat.pow_le_pow_right hp.pos hw.1
  have hqdiv : q ≤ limit / b := (Nat.le_div_iff_mul_le hbpos).2
    (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b hqpow).trans hb)
  let low := max least (797161 * s / (1062882 * b - 797161 * s) + 1)
  let high := min (limit / b) ((3188646 * b - 1) / (3188646 * b - 2391484 * s))
  have hlo : low ≤ q := max_le hl hd
  have hhi : q ≤ high := le_min hqdiv ha
  have hmem : q ∈ List.range' low (high + 1 - low) := by
    rw [List.mem_range']
    exact ⟨q - low, by omega, by omega⟩
  have hq := List.all_eq_true.mp hcheck q hmem
  have hres := powerCases_complete (fuel := 17) (start := 1) (e := w) hp.pos hw.1 (by omega) hb
    (by simpa only [pow_one, geometric_one] using hq)
  by_contra hno
  rw [if_neg hno, if_pos ⟨hab, hdef⟩] at hres
  simp [hp.minFac_eq] at hres

private def scan (accepted : ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, _, _, _ => true
  | _, 1, least, b, s => finalCheck accepted least b s
  | [], _ + 2, _, _, _ => true
  | p :: ps, k + 2, least, b, s =>
    let tail := ps.take (k + 1)
    let leastProduct := p * tail.prod
    let leastDenominator := (p - 1) * denominator tail
    if 3188646 * b ≤ 2391484 * s ∨ limit < b * leastProduct ∨
        2391484 * s * leastProduct ≤ 3188646 * b * leastDenominator then true
    else if p < 2391484 * s / (3188646 * b - 2391484 * s) + 1 then
      scan accepted ps (k + 2) least b s
    else scan accepted ps (k + 2) least b s &&
      powerCases p (b * tail.prod) limit (fun power geometricSum =>
        scan accepted ps (k + 1) (p + 1) (b * power) (s * geometricSum)) 17 p (p + 1)

private def scanWith
    (accepted : ℕ → Bool) (checked : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, _, _, _ => true
  | ps, 1, least, b, s => checked ps 1 least b s || finalCheck accepted least b s
  | [], _ + 2, _, _, _ => true
  | p :: ps, k + 2, least, b, s =>
    if checked (p :: ps) (k + 2) least b s then true else
    let tail := ps.take (k + 1)
    let leastProduct := p * tail.prod
    let leastDenominator := (p - 1) * denominator tail
    if 3188646 * b ≤ 2391484 * s ∨ limit < b * leastProduct ∨
        2391484 * s * leastProduct ≤ 3188646 * b * leastDenominator then true
    else if p < 2391484 * s / (3188646 * b - 2391484 * s) + 1 then
      scanWith accepted checked ps (k + 2) least b s
    else scanWith accepted checked ps (k + 2) least b s &&
      powerCases p (b * tail.prod) limit (fun power geometricSum =>
        scanWith accepted checked ps (k + 1) (p + 1) (b * power) (s * geometricSum)) 17 p (p + 1)

private theorem powerCases_imp {p multiplier bound : ℕ} {a b : ℕ → ℕ → Bool}
    (himp : ∀ u v, a u v = true → b u v = true) {fuel power geom : ℕ}
    (h : powerCases p multiplier bound a fuel power geom = true) :
    powerCases p multiplier bound b fuel power geom = true := by
  induction fuel generalizing power geom with
  | zero => rfl
  | succ fuel ih =>
    by_cases hlt : bound < multiplier * power
    · simp [powerCases, hlt]
    · rw [powerCases, if_neg hlt, Bool.and_eq_true] at h ⊢
      exact ⟨himp _ _ h.1, ih h.2⟩

private theorem scanWith_sound {accepted : ℕ → Bool}
    {checked : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {basis : List ℕ}
    (hchecked : ∀ ps k least b s, ps.IsSuffix basis →
      checked ps k least b s = true → scan accepted ps k least b s = true)
    {ps : List ℕ} (hsuffix : ps.IsSuffix basis) {k least b s : ℕ}
    (h : scanWith accepted checked ps k least b s = true) :
    scan accepted ps k least b s = true := by
  induction ps generalizing k least b s with
  | nil =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero =>
        rw [scanWith, Bool.or_eq_true] at h
        exact h.elim (hchecked [] 1 least b s hsuffix) id
      | succ k => rfl
  | cons p ps ih =>
    have htail : ps.IsSuffix basis := (List.suffix_cons p ps).trans hsuffix
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero =>
        rw [scanWith, Bool.or_eq_true] at h
        exact h.elim (hchecked (p :: ps) 1 least b s hsuffix) id
      | succ k =>
        by_cases hc : checked (p :: ps) (k + 2) least b s = true
        · exact hchecked _ _ _ _ _ hsuffix hc
        · rw [scanWith, if_neg hc] at h
          rw [scan]
          dsimp only at h
          split at h
          · rename_i hprune
            rw [if_pos hprune]
          · rename_i hprune
            rw [if_neg hprune]
            split at h
            · rename_i hskip
              rw [if_pos hskip]
              exact ih htail h
            · rename_i hskip
              rw [if_neg hskip, Bool.and_eq_true]
              rw [Bool.and_eq_true] at h
              exact ⟨ih htail h.1, powerCases_imp (fun _ _ => ih htail) h.2⟩

private theorem suffix_eq_of_head {basis xs ys : List ℕ}
    (hn : basis.Nodup) (hx : xs.IsSuffix basis) (hy : ys.IsSuffix basis)
    (hh : xs.head? = ys.head?) : xs = ys := by
  cases xs with
  | nil => simpa using hh.symm
  | cons x xs =>
    cases ys with
    | nil => simp at hh
    | cons y ys =>
      have he : x = y := Option.some.inj hh
      subst y
      have aux {a b : List ℕ} (ht : (x :: a).IsSuffix (x :: b)) (hn : (x :: b).Nodup) :
          x :: a = x :: b := by
        rcases List.suffix_cons_iff.mp ht with h | h
        · exact h
        · exact False.elim ((List.nodup_cons.mp hn).1 (h.sublist.subset (by simp)))
      rcases List.suffix_or_suffix_of_suffix hx hy with h | h
      · exact aux h (hn.sublist hy.sublist)
      · exact (aux h (hn.sublist hx.sublist)).symm

private structure CheckedScanBlock (accepted : ℕ → Bool) (basis : List ℕ) where
  suffix : List ℕ
  remaining : ℕ
  least : ℕ
  b : ℕ
  s : ℕ
  isSuffix : suffix.IsSuffix basis
  checked : scan accepted suffix remaining least b s = true

private def blockMatches {accepted : ℕ → Bool} {basis : List ℕ}
    (ps : List ℕ) (k least b s : ℕ) (block : CheckedScanBlock accepted basis) : Bool :=
  k == block.remaining && least == block.least && b == block.b && s == block.s &&
    ps.head? == block.suffix.head?

private theorem checkedBlocks_sound {accepted : ℕ → Bool} {basis : List ℕ}
    (hn : basis.Nodup) (blocks : List (CheckedScanBlock accepted basis))
    (ps : List ℕ) (k least b s : ℕ) (hs : ps.IsSuffix basis)
    (h : blocks.any (blockMatches ps k least b s) = true) :
    scan accepted ps k least b s = true := by
  obtain ⟨block, _, hm⟩ := List.any_eq_true.mp h
  simp only [blockMatches, Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨hk, hl⟩, hb⟩, hsigma⟩, hhead⟩ := hm
  rw [hk, hl, hb, hsigma, suffix_eq_of_head hn hs block.isSuffix hhead]
  exact block.checked


private theorem cross_lt {a s v g product numerator : ℕ} (hv : 0 < v)
    (hab : a * product < s * g) (hr : g * v ≤ product * numerator) :
    a * v < s * numerator := by
  have hmul := Nat.mul_lt_mul_of_pos_right hab hv
  by_contra! hno
  have hwrong : s * g * v ≤ a * product * v := calc
    _ = s * (g * v) := by ring
    _ ≤ s * (product * numerator) := Nat.mul_le_mul_left _ hr
    _ = (s * numerator) * product := by ring
    _ ≤ (a * v) * product := Nat.mul_le_mul_right _ hno
    _ = _ := by ring
  exact (not_le_of_gt hmul) hwrong

private theorem scan_complete {accepted : ℕ → Bool} {ps qs : List ℕ} {r q w least b s : ℕ}
    (hsub : (qs ++ [r]).Sublist ps) (hs : ps.Pairwise (· < ·))
    (hp : ∀ p ∈ ps, 2 ≤ p) (hr : r ≤ q) (hq : q.Prime)
    (hw : 0 < w ∧ w ≤ 17) (e : ℕ → ℕ)
    (he : ∀ p ∈ qs, 0 < e p ∧ e p ≤ 17) (hl : least ≤ q)
    (hb : b * weightedProd e qs * q ^ w ≤ limit)
    (hab : 3188646 * (b * weightedProd e qs * q ^ w) <
      2391484 * (s * weightedSigma e qs * geometric q w))
    (hdef : 797161 * (s * weightedSigma e qs * geometric q w) <
      1062882 * (b * weightedProd e qs * q ^ w))
    (hproper : ∀ j ≤ qs.length, 2391484 * (s * weightedSigma e (qs.take j)) <
      3188646 * (b * weightedProd e (qs.take j)))
    (hcheck : scan accepted ps (qs.length + 1) least b s = true) :
    accepted (b * weightedProd e qs * q ^ w) = true := by
  induction ps generalizing qs least b s with
  | nil =>
    have hlen := hsub.length_le
    simp at hlen
  | cons p ps ih =>
    have hbase : 2391484 * s < 3188646 * b := by
      simpa [weightedProd, weightedSigma] using hproper 0 (Nat.zero_le _)
    cases qs with
    | nil =>
      simp only [weightedProd, weightedSigma, List.map_nil, List.prod_nil, Nat.mul_one] at hb hab hdef ⊢
      exact final_complete hl hq hw hb hbase hab hdef hcheck
    | cons a qs =>
      have hpr := suffix_product_bound hsub (hs.imp Nat.le_of_lt) hp hr hw.1 e
        (fun p hm => (he p hm).1)
      have hbound := (Nat.mul_le_mul_left b hpr).trans (by simpa only [Nat.mul_assoc] using hb)
      have hratio := suffix_ratio_bound (w := w) hsub (hs.imp Nat.le_of_lt) hp hr e
      have hden := denominator_pos (ps := (p :: ps).take ((a :: qs).length + 1))
        (fun p hm => hp p (List.mem_of_mem_take hm))
      have habx : (3188646 * b) * (weightedProd e (a :: qs) * q ^ w) <
          (2391484 * s) * (weightedSigma e (a :: qs) * geometric q w) := by
        simpa only [Nat.mul_assoc] using hab
      have hmay := cross_lt hden habx hratio
      simp only [List.length_cons, List.take_succ_cons, List.prod_cons] at hbound
      simp only [List.length_cons, List.take_succ_cons, List.prod_cons, denominator, List.map_cons]
        at hmay
      have hnot : ¬ (3188646 * b ≤ 2391484 * s ∨
          limit < b * (p * (ps.take (qs.length + 1)).prod) ∨
          2391484 * s * (p * (ps.take (qs.length + 1)).prod) ≤
            3188646 * b * ((p - 1) * denominator (ps.take (qs.length + 1)))) :=
        fun h => h.elim (not_le_of_gt hbase)
          (fun h => h.elim (not_lt_of_ge hbound) (not_le_of_gt hmay))
      change scan accepted (p :: ps) (qs.length + 2) least b s = true at hcheck
      rw [scan, if_neg hnot] at hcheck
      have hp' : ∀ p ∈ ps, 2 ≤ p := fun p hm => hp p (List.mem_cons_of_mem _ hm)
      rcases List.cons_sublist_cons'.mp hsub with hskip | ⟨rfl, htail⟩
      · apply ih hskip hs.tail hp' he hl hb hab hdef hproper
        by_cases hc : p < 2391484 * s / (3188646 * b - 2391484 * s) + 1
        · simpa only [if_pos hc, List.length_cons] using hcheck
        · rw [if_neg hc] at hcheck
          exact ((Bool.and_eq_true _ _).mp hcheck).1
      · have he' : ∀ p ∈ qs, 0 < e p ∧ e p ≤ 17 := fun p hm => he p (List.mem_cons_of_mem _ hm)
        have hindex := he a List.mem_cons_self
        let b' := b * a ^ e a
        let s' := s * geometric a (e a)
        have hb' : b' * weightedProd e qs * q ^ w ≤ limit := by
          simpa only [b', weightedProd, List.map_cons, List.prod_cons, Nat.mul_assoc] using hb
        have hpr := suffix_product_bound htail (hs.tail.imp Nat.le_of_lt) hp' hr hw.1 e
          (fun p hm => (he' p hm).1)
        have hbound := (Nat.mul_le_mul_left b' hpr).trans
          (by simpa only [Nat.mul_assoc] using hb')
        have hl' : a + 1 ≤ q :=
          (Nat.succ_le_of_lt ((List.pairwise_cons.mp hs).1 _ (htail.subset (by simp)))).trans hr
        have hproper' : ∀ j ≤ qs.length, 2391484 * (s' * weightedSigma e (qs.take j)) <
            3188646 * (b' * weightedProd e (qs.take j)) := by
          intro j hj
          have h := hproper (j + 1) (by simpa using Nat.succ_le_succ hj)
          simpa only [b', s', List.take_succ_cons, weightedProd, weightedSigma, List.map_cons,
            List.prod_cons, Nat.mul_assoc] using h
        have hOne : (2391484 * s) * geometric a (e a) < (3188646 * b) * a ^ e a := by
          simpa only [b', s', List.take_zero, weightedProd, weightedSigma, List.map_nil,
            List.prod_nil, Nat.mul_one, Nat.mul_assoc] using hproper' 0 (Nat.zero_le _)
        have hLower := last_prime_lower hbase (hp a (by simp)) hindex.1 hOne
        rw [if_neg (not_lt_of_ge hLower)] at hcheck
        have hab' : 3188646 * (b' * weightedProd e qs * q ^ w) <
            2391484 * (s' * weightedSigma e qs * geometric q w) := by
          simpa only [b', s', weightedProd, weightedSigma, List.map_cons, List.prod_cons,
            Nat.mul_assoc] using hab
        have hdef' : 797161 * (s' * weightedSigma e qs * geometric q w) <
            1062882 * (b' * weightedProd e qs * q ^ w) := by
          simpa only [b', s', weightedProd, weightedSigma, List.map_cons, List.prod_cons,
            Nat.mul_assoc] using hdef
        have hcheck' : scan accepted ps (qs.length + 1) (a + 1) b' s' = true := by
          have hmul : (b * (ps.take (qs.length + 1)).prod) * a ^ e a ≤ limit := by
            rw [Nat.mul_right_comm]
            exact hbound
          have hapos : 0 < a := (by decide : 0 < 2).trans_le (hp a (by simp))
          exact powerCases_complete (fuel := 17) (start := 1) (e := e a) hapos hindex.1 (by omega)
            hmul (by simpa only [pow_one, geometric_one] using
              ((Bool.and_eq_true _ _).mp hcheck).2)
        have hres := ih htail hs.tail hp' he' hl' hb' hab' hdef' hproper' hcheck'
        simpa only [b', weightedProd, List.map_cons, List.prod_cons, Nat.mul_assoc] using hres

private def findRow (key : ℕ → ℕ) (rows : Array ℕ) (target : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi ≤ lo then false else
      let mid := (lo + hi) / 2
      match rows[mid]? with
      | none => false
      | some row =>
        if key row = target then true
        else if key row < target then findRow key rows target fuel (mid + 1) hi
        else findRow key rows target fuel lo mid

private theorem findRow_sound {key : ℕ → ℕ} {rows : Array ℕ} {target fuel lo hi : ℕ}
    (h : findRow key rows target fuel lo hi = true) :
    ∃ row ∈ rows.toList, key row = target := by
  induction fuel generalizing lo hi with
  | zero => simp [findRow] at h
  | succ fuel ih =>
    rw [findRow] at h
    split at h
    · contradiction
    · generalize hmid : (lo + hi) / 2 = mid at h
      dsimp only at h
      split at h
      · contradiction
      · rename_i row hrow
        split at h
        · rename_i hk
          exact ⟨row, Array.mem_def.mp (Array.mem_of_getElem? hrow), hk⟩
        · split at h <;> exact ih h

open ArithmeticFunction
open scoped sigma

private theorem product_append (e : ℕ → ℕ) (ps qs : List ℕ) :
    weightedProd e (ps ++ qs) = weightedProd e ps * weightedProd e qs := by
  simp [weightedProd]

private theorem sigma_append (e : ℕ → ℕ) (ps qs : List ℕ) :
    weightedSigma e (ps ++ qs) = weightedSigma e ps * weightedSigma e qs := by
  simp [weightedSigma]

private theorem product_pos (e : ℕ → ℕ) {ps : List ℕ} (hp : ∀ p ∈ ps, 0 < p) :
    0 < weightedProd e ps := by
  induction ps with
  | nil => simp [weightedProd]
  | cons p ps ih =>
    exact Nat.mul_pos (Nat.pow_pos (hp p (by simp))) (ih fun q hq => hp q (by simp [hq]))

private theorem prime_not_dvd_product (e : ℕ → ℕ) {ps : List ℕ} {p : ℕ} (hp : p.Prime)
    (hpr : ∀ q ∈ ps, q.Prime) (hm : p ∉ ps) :
    ¬ p ∣ weightedProd e ps := by
  induction ps with
  | nil =>
    simp [weightedProd, hp.ne_one]
  | cons q ps ih =>
    intro hd
    change p ∣ q ^ e q * weightedProd e ps at hd
    have hne : p ≠ q := by intro h; exact hm (by simp [h])
    rcases hp.dvd_mul.mp hd with hdq | hdr
    · have hpq := hp.dvd_of_dvd_pow hdq
      exact hne ((Nat.prime_dvd_prime_iff_eq hp (hpr q (by simp))).mp hpq)
    · exact ih (fun q hq => hpr q (by simp [hq])) (fun hp' => hm (by simp [hp'])) hdr

private theorem sigma_weighted (e : ℕ → ℕ) {ps : List ℕ} (hpr : ∀ p ∈ ps, p.Prime)
    (hn : ps.Nodup) : σ 1 (weightedProd e ps) = weightedSigma e ps := by
  induction ps with
  | nil => simp [weightedProd, weightedSigma]
  | cons p ps ih =>
    have hp := hpr p (by simp)
    have htail : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (by simp [hq])
    have hnodvd := prime_not_dvd_product e hp htail (List.nodup_cons.mp hn).1
    have hc : (p ^ e p).Coprime (weightedProd e ps) := (hp.coprime_pow_of_not_dvd hnodvd).symm
    change σ 1 (p ^ e p * weightedProd e ps) = geometric p (e p) * weightedSigma e ps
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply_prime_pow hp,
      geometric_eq_sum, ih htail hn.of_cons]

private theorem sigma_three_part {b t : ℕ} (h3 : ¬ 3 ∣ b) :
    σ 1 (3 ^ t * b) = geometric 3 t * σ 1 b := by
  have hp : Nat.Prime 3 := by decide
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd h3).symm,
    sigma_one_apply_prime_pow hp, geometric_eq_sum]

private theorem deficient_sigma {n : ℕ} (hd : n.Deficient) :
    σ 1 n < 2 * n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hd
  omega

private theorem first_six_lower {p1 p2 p3 p4 p5 p6 p7 : ℕ}
    (hs : ([7, p1, p2, p3, p4, p5, p6, p7] : List ℕ).Pairwise (· < ·))
    (hpr : ∀ p ∈ ([7, p1, p2, p3, p4, p5, p6, p7] : List ℕ), p.Prime) :
    (7436429 * p6 * p7 ≤ ([7, p1, p2, p3, p4, p5, p6, p7] : List ℕ).prod) ∧
      11 ≤ p1 ∧ 13 ≤ p2 ∧ 17 ≤ p3 ∧ 19 ≤ p4 ∧ 23 ≤ p5 ∧ 29 ≤ p6 ∧ 31 ≤ p7 := by
  have h01 : 7 < p1 := (List.pairwise_cons.1 hs).1 _ (by simp)
  have h12 : p1 < p2 := (List.pairwise_cons.1 hs.tail).1 _ (by simp)
  have h23 : p2 < p3 := (List.pairwise_cons.1 hs.tail.tail).1 _ (by simp)
  have h34 : p3 < p4 := (List.pairwise_cons.1 hs.tail.tail.tail).1 _ (by simp)
  have h45 : p4 < p5 := (List.pairwise_cons.1 hs.tail.tail.tail.tail).1 _ (by simp)
  have h11 : 11 ≤ p1 := by
    have hp := hpr p1 (by simp)
    by_contra! h
    interval_cases p1 <;> norm_num at hp
  have h13 : 13 ≤ p2 := by
    have hp := hpr p2 (by simp)
    have hlow : 12 ≤ p2 := by omega
    by_contra! h
    interval_cases p2
    norm_num at hp
  have h17 : 17 ≤ p3 := by
    have hp := hpr p3 (by simp)
    have hlow : 14 ≤ p3 := by omega
    by_contra! h
    interval_cases p3 <;> norm_num at hp
  have h19 : 19 ≤ p4 := by
    have hp := hpr p4 (by simp)
    have hlow : 18 ≤ p4 := by omega
    by_contra! h
    interval_cases p4
    norm_num at hp
  have h23' : 23 ≤ p5 := by
    have hp := hpr p5 (by simp)
    have hlow : 20 ≤ p5 := by omega
    by_contra! h
    interval_cases p5 <;> norm_num at hp
  have h29 : 29 ≤ p6 := by
    have hp := hpr p6 (by simp)
    have hlt : p5 < p6 := (List.pairwise_cons.1 hs.tail.tail.tail.tail.tail).1 _ (by simp)
    have hlow : 24 ≤ p6 := by omega
    by_contra! h
    interval_cases p6 <;> norm_num at hp
  have h31 : 31 ≤ p7 := by
    have hp := hpr p7 (by simp)
    have hlt : p6 < p7 := (List.pairwise_cons.1 hs.tail.tail.tail.tail.tail.tail).1 _ (by simp)
    have hlow : 30 ≤ p7 := by omega
    by_contra! h
    interval_cases p7
    norm_num at hp
  refine ⟨?_, h11, h13, h17, h19, h23', h29, h31⟩
  calc
    _ = 7 * (11 * (13 * (17 * (19 * (23 * (p6 * p7)))))) := by ring
    _ ≤ _ := by simp only [List.prod_cons, List.prod_nil, Nat.mul_one]; gcongr

private theorem nonfinal_bound {p q : ℕ}
    (hpq : p ≤ q) (h : 7436429 * p * q ≤ limit) : p ≤ 9183 := by
  by_contra! hbad
  have hp : 9184 ≤ p := by omega
  have hn : ¬ (7436429 : ℕ) * 9184 * 9184 ≤ limit := by decide +kernel
  exact hn ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (hp.trans hpq)).trans h)

private theorem prefix_proper {n b : ℕ} (hn : n = 3 ^ 13 * b)
    {pref : ℕ} (hdiv : pref ∣ b) (hlt : pref < b) : 3 ^ 13 * pref ∈ n.properDivisors := by
  rw [Nat.mem_properDivisors, hn]
  exact ⟨Nat.mul_dvd_mul_left _ hdiv, Nat.mul_lt_mul_of_pos_left hlt (by decide)⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
private theorem exponent13_covered (accepted : ℕ → Bool) (primes : List ℕ)
    (hsorted : primes.Pairwise (· < ·)) (hsafe : ∀ p ∈ primes, 2 ≤ p)
    (hcomplete : ∀ p : ℕ, 11 ≤ p → p ≤ 9187 → p.Prime → p ∈ primes)
    (hscan : ∀ j : ℕ, j < 17 →
      scan accepted primes 7 11 (7 ^ (j + 1)) (geometric 7 (j + 1)) = true)
    (n : ℕ) (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 9)
    (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n) (hex : n.factorization 3 = 13)
    (hfinish : ∀ (e : ℕ → ℕ) (b sigma p q₁ q₂ q₃ q₄ q₅ q₆ : ℕ),
      n = 3 ^ 13 * b → b ≤ limit → accepted b = true →
      ([7, p, q₁, q₂, q₃, q₄, q₅, q₆] : List ℕ).Pairwise (· < ·) →
      (∀ q ∈ ([7, p, q₁, q₂, q₃, q₄, q₅, q₆] : List ℕ), q.Prime) →
      (∀ q ∈ ([7, p, q₁, q₂, q₃, q₄, q₅, q₆] : List ℕ), 0 < e q) →
      weightedProd e [7, p, q₁, q₂, q₃, q₄, q₅, q₆] = b →
      3188646 * b < 2391484 * sigma →
      797161 * sigma < 1062882 * b →
      (∑ d ∈ n.divisors, d) = 2391484 * sigma → n.Pseudoperfect) :
    n.Pseudoperfect := by
  have hn0 := ha.pos.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  obtain ⟨b, hb_def⟩ := (hp3.pow_dvd_iff_le_factorization hn0).2 (le_of_eq hex.symm)
  have hb : b ≠ 0 := by
    intro hz
    exact hn0 (by simp [hb_def, hz])
  have h3b : ¬ 3 ∣ b := by
    intro hm
    have hmul := Nat.factorization_mul (pow_ne_zero 13 hp3.ne_zero) hb
    have h_at_three := congrArg (fun f : ℕ →₀ ℕ => f 3) hmul
    rw [← hb_def, hex, Finsupp.add_apply, hp3.factorization_pow, Finsupp.single_eq_same] at h_at_three
    have hpos := hp3.factorization_pos_of_dvd hb hm
    omega
  have hn_pf : n.primeFactors = insert 3 b.primeFactors := by
    have hthree : (3 : ℕ).primeFactors = {3} := hp3.primeFactors
    rw [hb_def, Nat.primeFactors_mul (pow_ne_zero _ hp3.ne_zero) hb,
      Nat.primeFactors_pow _ (by decide : 13 ≠ 0), hthree]
    ext p
    simp
  have hb_card : b.primeFactors.card = 8 := by
    have hmem : 3 ∉ b.primeFactors := fun h => h3b (Nat.dvd_of_mem_primeFactors h)
    rw [hn_pf, Finset.card_insert_of_notMem hmem] at hc
    omega
  have hb_limit : b ≤ limit := by
    rw [hb_def] at hn
    by_contra! h
    have hmin : (10 : ℕ) ^ 21 ≤ 3 ^ 13 * (limit + 1) := by decide +kernel
    exact (not_le_of_gt hn) (hmin.trans (Nat.mul_le_mul_left (3 ^ 13) h))
  have hproper : 3 ^ 12 * b ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hb_def]
    constructor
    · refine ⟨3, ?_⟩
      rw [show (3 : ℕ) ^ 13 = 3 ^ 12 * 3 from rfl, Nat.mul_right_comm]
    · exact Nat.mul_lt_mul_of_pos_right (by decide +kernel) (Nat.pos_of_ne_zero hb)
  let e := b.factorization
  let ps := b.primeFactors.sort (· ≤ ·)
  have hp_mem (p : ℕ) (hp : p ∈ ps) : p.Prime ∧ p ∣ b := by
    have hm := Nat.mem_primeFactors.1 ((Finset.mem_sort (· ≤ ·)).1 hp)
    exact ⟨hm.1, hm.2.1⟩
  have hb_dvd : b ∣ n := ⟨3 ^ 13, by rw [hb_def, Nat.mul_comm]⟩
  have hp_small (p : ℕ) (hp : p ∈ ps) : 7 ≤ p ∧ p.Prime := by
    obtain ⟨hp, hpb⟩ := hp_mem p hp
    refine ⟨?_, hp⟩
    by_contra! h
    have hlow := hp.two_le
    interval_cases p
    · exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (hpb.trans hb_dvd))
    · exact h3b hpb
    · norm_num at hp
    · exact h5 (hpb.trans hb_dvd)
    · norm_num at hp
  have h7_mem : 7 ∈ ps := by
    have h7n := Nat.mem_primeFactors.2 ⟨hp7, h7, hn0⟩
    rw [hn_pf, Finset.mem_insert] at h7n
    exact (Finset.mem_sort (· ≤ ·)).2 (h7n.resolve_left (by decide))
  have h_exponents (p : ℕ) (hp : p ∈ ps) : 0 < e p ∧ e p ≤ 17 := by
    obtain ⟨hprime, hdiv⟩ := hp_mem p hp
    refine ⟨hprime.factorization_pos_of_dvd hb hdiv, ?_⟩
    by_contra! hl
    have hdvd := (hprime.pow_dvd_iff_le_factorization hb).2 (show 18 ≤ e p by omega)
    have hlower : (7 : ℕ) ^ 18 ≤ p ^ 18 := Nat.pow_le_pow_left (hp_small p hp).1 18
    have hbound := hlower.trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hdvd).trans hb_limit)
    exact (by decide +kernel : ¬ (7 : ℕ) ^ 18 ≤ limit) hbound
  have hwp : weightedProd e ps = b := by
    change (ps.map (fun p => p ^ e p)).prod = b
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hb).symm
  have hl : ps.length = 8 := (Finset.length_sort (· ≤ ·)).trans hb_card
  have hs : ps.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hshape : ∃ p1 p2 p3 p4 p5 p6 q : ℕ, ps = [7, p1, p2, p3, p4, p5, p6, q] := by
    obtain ⟨p0, ps0, hr0, hl0⟩ := List.length_eq_succ_iff.mp hl
    have h0 : p0 = 7 := by
      have hlow := (hp_small p0 (by simp [← hr0])).1
      rw [← hr0] at h7_mem hs
      rcases List.mem_cons.1 h7_mem with heq | hm
      · exact heq.symm
      · have := (List.pairwise_cons.mp hs).1 _ hm
        omega
    obtain ⟨p1, ps1, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
    obtain ⟨p2, ps2, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
    obtain ⟨p3, ps3, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
    obtain ⟨p4, ps4, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
    obtain ⟨p5, ps5, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
    obtain ⟨p6, ps6, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
    obtain ⟨q, ps7, rfl, hl7⟩ := List.length_eq_succ_iff.mp hl6
    obtain rfl := List.length_eq_zero_iff.mp hl7
    exact ⟨p1, p2, p3, p4, p5, p6, q, by simpa [h0] using hr0.symm⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, q, hshape⟩ := hshape
  rw [hshape] at hs hp_small h_exponents hwp
  let qs := [p1, p2, p3, p4, p5, p6]
  have hsix := (first_six_lower hs (fun p hm => (hp_small p hm).2)).1
  have hprodlow := product_le_weighted e (fun p hm => (by decide : 2 ≤ 7).trans (hp_small p hm).1)
    (fun p hm => (h_exponents p hm).1)
  have hlt : p6 < q := (List.pairwise_cons.1 hs.tail.tail.tail.tail.tail.tail).1 _ (by simp)
  have hp6 := nonfinal_bound hlt.le (hsix.trans (hprodlow.trans (hwp.le.trans hb_limit)))
  have hmin1 : 11 ≤ p1 := by
    have h1 := (hp_small p1 (by simp)).2
    have hlow : 7 < p1 := (List.pairwise_cons.1 hs).1 _ (by simp)
    by_contra! h
    interval_cases p1 <;> norm_num at h1
  have hqmin : 11 ≤ q := hmin1.trans ((List.pairwise_cons.1 hs.tail).1 _ (by simp)).le
  let r := min q 9187
  have hqprime := (hp_small q (by simp)).2
  have hrprime : r.Prime := by
    unfold r
    rcases le_total q 9187 with h | h
    · rw [min_eq_left h]
      exact hqprime
    · rw [min_eq_right h]
      norm_num
  have hqr : ∀ p ∈ qs, p < r := by
    intro p hm
    have hs' : (qs ++ [q]).Pairwise (· < ·) := hs.tail
    have hltq := (List.pairwise_append.mp hs').2.2 p hm q (by simp)
    have hlep6 : p ≤ p6 := by
      rcases (show p = p1 ∨ p = p2 ∨ p = p3 ∨ p = p4 ∨ p = p5 ∨ p = p6 by simpa [qs] using hm) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact ((List.pairwise_cons.1 hs.tail).1 _ (by simp)).le
      · exact ((List.pairwise_cons.1 hs.tail.tail).1 _ (by simp)).le
      · exact ((List.pairwise_cons.1 hs.tail.tail.tail).1 _ (by simp)).le
      · exact ((List.pairwise_cons.1 hs.tail.tail.tail.tail).1 _ (by simp)).le
      · exact ((List.pairwise_cons.1 hs.tail.tail.tail.tail.tail).1 _ (by simp)).le
      · exact le_rfl
    exact lt_min hltq (by omega)
  have hqs : (qs ++ [r]).Pairwise (· < ·) := by
    apply List.pairwise_append.2
    refine ⟨hs.tail.sublist (List.sublist_append_left qs [q]), by simp, ?_⟩
    intro p hp z hz
    obtain rfl := List.mem_singleton.1 hz
    exact hqr p hp
  have hsub : (qs ++ [r]).Sublist primes := by
    apply List.sublist_of_subperm_of_pairwise _ hqs hsorted
    apply hqs.nodup.subperm
    intro p hm
    rcases List.mem_append.1 hm with hm | hm
    · have hpq := hqr p hm
      have hpmin : 11 ≤ p := by
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hmin1
        · exact hmin1.trans ((List.pairwise_cons.1 hs.tail).1 _ (List.mem_append_left _ hm)).le
      exact hcomplete p hpmin (by exact hpq.le.trans (min_le_right _ _))
        (hp_small p (List.mem_cons_of_mem _ (List.mem_append_left [q] hm))).2
    · have hrp : p = r := by simpa using hm
      subst p
      exact hcomplete r (le_min hqmin (by decide)) (min_le_right _ _) hrprime
  let sigma := ArithmeticFunction.sigma 1 b
  have ha' := Nat.abundant_iff_sum_divisors.mp ha
  have hsum : (∑ d ∈ n.divisors, d) = 2391484 * sigma := by
    rw [← sigma_one_apply, hb_def, sigma_three_part h3b]
    rfl
  have hab : 3188646 * b < 2391484 * sigma := by
    rw [hsum, hb_def, ← Nat.mul_assoc] at ha'
    exact ha'
  have hdef : 797161 * sigma < 1062882 * b := by
    have h := deficient_sigma (hd _ hproper)
    rw [sigma_three_part h3b, ← Nat.mul_assoc] at h
    exact h
  apply hfinish e b sigma p1 p2 p3 p4 p5 p6 q hb_def hb_limit ?_ hs
    (fun p hp => (hp_small p hp).2) (fun p hp => (h_exponents p hp).1) hwp hab hdef hsum
  have hproduct : (7 ^ e 7 * weightedProd e qs) * q ^ e q = b := by
    have hh := product_append e (7 :: qs) [q]
    simpa [weightedProd, qs, Nat.mul_assoc] using hwp
  have hcheck7 := h_exponents 7 (by simp)
  have hindex : e 7 - 1 + 1 = e 7 := by omega
  have hsc := hscan (e 7 - 1) (by omega)
  rw [hindex] at hsc
  rw [← hproduct]
  apply scan_complete hsub hsorted hsafe (min_le_left _ _) hqprime
    (h_exponents q (by simp)) e
    (fun p hp => h_exponents p (List.mem_cons_of_mem _ (List.mem_append_left [q] hp)))
    hqmin
  · exact hproduct.le.trans hb_limit
  · have hsigma := sigma_weighted e (fun p hm => (hp_small p hm).2) hs.nodup
    rw [hwp] at hsigma
    have ha' := Nat.abundant_iff_sum_divisors.mp ha
    rw [← sigma_one_apply, hb_def, sigma_three_part h3b, hsigma] at ha'
    have hgeom : geometric 3 13 = 2391484 := by decide +kernel
    have hcoef : 2 * (3 : ℕ) ^ 13 = 3188646 := by decide
    rw [← Nat.mul_assoc, hcoef, hgeom] at ha'
    rw [hproduct]
    simpa [qs, weightedSigma, Nat.mul_assoc] using ha'
  · have hsigma := sigma_weighted e (fun p hm => (hp_small p hm).2) hs.nodup
    rw [hwp] at hsigma
    have hd' := deficient_sigma (hd _ hproper)
    rw [sigma_three_part h3b, hsigma] at hd'
    have hgeom : geometric 3 12 = 797161 := by decide +kernel
    have hcoef : 2 * (3 : ℕ) ^ 12 = 1062882 := by decide
    rw [← Nat.mul_assoc, hcoef, hgeom] at hd'
    rw [hproduct]
    simpa [qs, weightedSigma, Nat.mul_assoc] using hd'
  · intro j hj
    let us := 7 :: qs.take j
    let pref := weightedProd e us
    have heq : weightedProd e (7 :: qs) = pref * weightedProd e (qs.drop j) := by
      rw [← product_append]
      change weightedProd e (7 :: qs) = weightedProd e (7 :: (qs.take j ++ qs.drop j))
      rw [List.take_append_drop]
    have hdiv0 : pref ∣ weightedProd e (7 :: qs) := ⟨_, heq⟩
    have hfull : weightedProd e (7 :: qs) * q ^ e q = b := hproduct
    have hdiv : pref ∣ b := hdiv0.trans ⟨_, hfull.symm⟩
    have hpos : 0 < weightedProd e (7 :: qs) :=
      product_pos e fun p hp => by
        have h := (hp_small p (List.mem_append_left [q] hp)).1
        omega
    have hqpow : 1 < q ^ e q := by
      have hPow : q ≤ q ^ e q := by
        simpa using Nat.pow_le_pow_right hqprime.pos (h_exponents q (by simp)).1
      exact hqprime.one_lt.trans_le hPow
    have hlt : pref < b := (Nat.le_of_dvd hpos hdiv0).trans_lt (by
      rw [← hfull]
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hqpow hpos)
    have hd' := deficient_sigma (hd _ (prefix_proper hb_def hdiv hlt))
    have hsubl : us.Sublist [7, p1, p2, p3, p4, p5, p6, q] :=
      ((List.take_sublist j qs).cons_cons 7).trans (List.sublist_append_left (7 :: qs) [q])
    have hpr : ∀ p ∈ us, p.Prime := fun p hp => (hp_small p (hsubl.subset hp)).2
    have hnon : ¬ 3 ∣ pref := fun hm => h3b (hm.trans hdiv)
    have hgeom : geometric 3 13 = 2391484 := by decide +kernel
    have hcoef : 2 * (3 : ℕ) ^ 13 = 3188646 := by decide
    rw [sigma_three_part hnon, sigma_weighted e hpr (hs.nodup.sublist hsubl),
      ← Nat.mul_assoc, hcoef, hgeom] at hd'
    simpa only [pref, us, weightedProd, weightedSigma, List.map_cons, List.prod_cons] using hd'
  · exact hsc

end OddWeirdCoverage13

private def exceptions13 : List ℕ :=
  [271268975232437, 280462762841317, 327506280740051, 403510697380763]

private def coveredCofactor13 (b : ℕ) : Bool :=
  decide (b % 1195742 < 1195379) || exceptions13.contains b


namespace OddWeirdCoverage13

private abbrev basis13 := OddWeirdPrimeWheel13.literalPrimes

private theorem basis13_nodup : basis13.Nodup := by
  change OddWeirdPrimeWheel13.literalPrimes.Nodup
  rw [OddWeirdPrimeWheel13.literalPrimes_eq]
  exact OddWeirdPrimeWheel13.sorted.nodup

private structure ScanState13 where
  start : ℕ
  remaining : ℕ
  least : ℕ
  cofactor : ℕ
  sigma : ℕ

private def packedBlock13 (row : ℕ) : ScanState13 :=
  ⟨row % 2048, row / 2048 % 8, row / 16384 % 16384,
    row / 268435456 % 2251799813685248, row / 604462909807314587353088⟩

private def checkBlock13 (row : ℕ) : Bool :=
  let c := packedBlock13 row
  scan coveredCofactor13 (basis13.drop c.start) c.remaining c.least c.cofactor c.sigma

private def certifiedBlock13 (row : ℕ) (h : checkBlock13 row = true) :
    CheckedScanBlock coveredCofactor13 basis13 :=
  let c := packedBlock13 row
  ⟨basis13.drop c.start, c.remaining, c.least, c.cofactor, c.sigma, List.drop_suffix c.start _, h⟩

private def certifiedBatch13 (rows : List ℕ) (h : rows.all checkBlock13 = true) :
    List (CheckedScanBlock coveredCofactor13 basis13) :=
  rows.attach.map fun row => certifiedBlock13 row.val (List.all_eq_true.mp h row.val row.property)

private def useBlocks13 (remaining : ℕ) (blocks : List (CheckedScanBlock coveredCofactor13 basis13))
    (ps : List ℕ) (k l b s : ℕ) : Bool :=
  if k == remaining then blocks.any (blockMatches ps k l b s) else false

private theorem useBlocks13_sound {remaining : ℕ} {blocks : List (CheckedScanBlock coveredCofactor13 basis13)}
    {ps : List ℕ} {k l b s : ℕ} (hs : ps.IsSuffix basis13)
    (h : useBlocks13 remaining blocks ps k l b s = true) :
    scan coveredCofactor13 ps k l b s = true := by
  unfold useBlocks13 at h
  split at h
  · exact checkedBlocks_sound basis13_nodup blocks ps k l b s hs h
  · contradiction

private def checkUsing13 (row : ℕ) (blocks : List (CheckedScanBlock coveredCofactor13 basis13)) : Bool :=
  let c := packedBlock13 row
  scanWith coveredCofactor13 (useBlocks13 (c.remaining - 1) blocks)
    (basis13.drop c.start) c.remaining c.least c.cofactor c.sigma

private def certifiedUsing13 (row : ℕ) (blocks : List (CheckedScanBlock coveredCofactor13 basis13))
    (h : checkUsing13 row blocks = true) : CheckedScanBlock coveredCofactor13 basis13 :=
  certifiedBlock13 row (scanWith_sound (fun _ _ _ _ _ => useBlocks13_sound) (List.drop_suffix _ _) h)


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g3 := certifiedBatch13 [
  0xecac000000001658ba5021181c, 0xf76e00000000175ebef022981d, 0xfb040000000017b615d023181e, 0x10cf200000000196ac83025981f,
  0x110880000000019c21f10261820, 0x11b4a000000001ac823b0279821, 0x1260c000000001bce2850291822, 0x12d38000000001c7cd6102a1823,
  0x137fa000000001d82dab02b9824, 0x142bc000000001e88df502d1825, 0x14652000000001ee036302d9826, 0x15840000000002094e890301827,
  0x15bd60000000020ec3f70309828, 0x1630200000000219aed30319829, 0x166980000000021f2441032182a, 0x17c1c0000000023fe4d5035182b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g2 := certifiedUsing13 0x1cb00000000002bab7019a016 (g3) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g5 := certifiedBatch13 [
  0xea00000000001617df3020181b, 0xf1500000000016ca027021181c, 0xfc480000000017d5375022981d, 0xfff000000000182e48f023181e,
  0x112380000000019eba11025981f, 0x115e0000000001a44b2b0261820, 0x120d8000000001b4fe790279821, 0x12bd0000000001c5b1c70291822,
  0x13320000000001d0d3fb02a1823, 0x13e18000000001e1874902b9824, 0x14910000000001f23a9702d1825, 0x14cb8000000001f7cbb102d9826,
  0x15f0000000000213a1330301827, 0x162a800000000219324d0309828, 0x169f80000000022454810319829] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g6 := certifiedBatch13 [
  0x16da000000000229e59b032182a, 0x183900000000024b4c37035182b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g4 := certifiedUsing13 0x1d400000000002c88d01a2017 (g5 ++ g6) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g8 := certifiedBatch13 [
  0xf3000000000016f3847020181b, 0xfa980000000017ac92b021181c, 0x105fc0000000018c2281022981d, 0x109c800000000191eaf3023181e,
  0x11cc4000000001aed52d025981f, 0x12090000000001b49d9f0261820, 0x12bf4000000001c5f6f50279821, 0x13758000000001d7504b0291822,
  0x13ef0000000001e2e12f02a1823, 0x14a54000000001f43a8502b9824, 0x155b80000000020593db02d1825, 0x159840000000020b5c4d02d9826] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g9 := certifiedBatch13 [
  0x16c800000000022846870301827, 0x1704c0000000022e0ef90309828, 0x177e4000000002399fdd0319829, 0x17bb00000000023f684f032182a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g7 := certifiedUsing13 0x1e600000000002e43901b2018 (g8 ++ g9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g11 := certifiedBatch13 [
  0xf780000000001761571020181b, 0xff3c00000000181ddad021181c, 0x10ad6000000001938a07022981d, 0x10eb4000000001996e25023181e,
  0x1220a000000001b6e2bb025981f, 0x125e8000000001bcc6d90261820, 0x13182000000001ce73330279821, 0x13d1c000000001e01f8d0291822,
  0x144d8000000001ebe7c902a1823, 0x15072000000001fd942302b9824, 0x15c0c0000000020f407d02d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g12 := certifiedBatch13 [
  0x15fea00000000215249b02d9826, 0x173400000000023299310301827, 0x1771e000000002387d4f0309828, 0x17eda00000000244458b0319829,
  0x182b80000000024a29a9032182a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g10 := certifiedUsing13 0x1ef00000000002f20f01ba019 (g11 ++ g12) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g14 := certifiedBatch13 [
  0x1008000000000183cfc5020181b, 0x108840000000019006b1021181c, 0x1148a000000001a25913022981d, 0x1188c000000001a87489023181e,
  0x12c96000000001c6fdd7025981f, 0x13098000000001cd194d0261820, 0x13c9e000000001df6baf0279821, 0x148a4000000001f1be110291822,
  0x150a8000000001fdf4fd02a1823, 0x15cae00000000210475f02b9824] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g15 := certifiedBatch13 [
  0x168b40000000022299c102d1825, 0x16cb600000000228b53702d9826, 0x180c0000000002473e850301827, 0x184c20000000024d59fb0309828,
  0x18cc60000000025990e70319829, 0x190c80000000025fac5d032182a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g13 := certifiedUsing13 0x201000000000030dbb01ca01a (g14 ++ g15) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g17 := certifiedBatch13 [
  0x12900000000001c1963f021181c, 0x13680000000001d62dbd022981d, 0x13b00000000001dd0ae7023181e, 0x15180000000001ff5cb9025981f,
  0x156000000000020639e30261820, 0x163800000000021ad1610279821, 0x171000000000022f68df0291822] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g18 := certifiedBatch13 [
  0x17a000000000023d233302a1823, 0x1878000000000251bab102b9824, 0x1950000000000266522f02d1825, 0x199800000000026d2f5902d9826,
  0x1b0000000000028f812b0301827, 0x1b480000000002965e550309828, 0x1bd80000000002a418a90319829] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g16 := certifiedUsing13 0x240000000000036e95020201b (g17 ++ g18) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g20 := certifiedBatch13 [
  0x14034000000001e4fcc9022981d, 0x144d8000000001ec114b023181e, 0x15c0c0000000020f77d5025981f, 0x160b0000000002168c570261820,
  0x16e9c0000000022bc9dd0279821, 0x17c880000000024107630291822, 0x185d00000000024f306702a1823, 0x193bc000000002646ded02b9824] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g21 := certifiedBatch13 [
  0x1a1a800000000279ab7302d1825, 0x1a64c00000000280bff502d9826, 0x1bd80000000002a4267f0301827, 0x1c224000000002ab3b010309828] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g19 := certifiedUsing13 0x252000000000038a41021201c (g20 ++ g21) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g22 := certifiedBatch13 [
  0x10e00000000001982900f200d, 0x11700000000001a5ff00fa00e, 0x13200000000001cf81011200f, 0x14400000000001eb2d0122010,
  0x14d00000000001f903012a011, 0x1680000000000222850142012] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g23 := certifiedBatch13 [
  0x17a000000000023e310152013, 0x1950000000000267b3016a014] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g24 := certifiedBatch13 [
  0x1b9000000000029f0b018a015] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g25 := certifiedBatch13 [
  0x26d00000000003b3c3022a01d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g26 := certifiedBatch13 [
  0x27600000000003c199023201e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g27 := certifiedBatch13 [
  0x2a30000000000406c7025a01f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g28 := certifiedBatch13 [
  0x2ac00000000004149d0262020, 0x2c7000000000043e1f027a021, 0x2e20000000000467a10292022] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g29 := certifiedBatch13 [
  0x2f400000000004834d02a2023, 0x30f00000000004accf02ba024, 0x32a00000000004d65102d2025, 0x33300000000004e42702da026] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1 := certifiedUsing13 0x48000000000006eb0062805 ([g2, g4, g7, g10, g13, g16, g19] ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g32 := certifiedBatch13 [
  0x8743800000000cc0ffd01c981a, 0x97e0000000000e55833020181b, 0x9c9f000000000ec9167021181c, 0xa3bd800000000f76735022981d,
  0xa61d000000000fb03cf023181e, 0xb1fa8000000010d12d1025981f, 0xb45a00000000110af6b0261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g33 := certifiedBatch13 [
  0xbb788000000011b85390279821, 0xc297000000001265b070291822, 0xc7560000000012d943b02a1823, 0xce74800000001386a0902b9824,
  0xd593000000001433fd702d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g34 := certifiedBatch13 [
  0xd7f280000000146dc7102d9826, 0xe3d000000000158eb730301827, 0xe62f8000000015c880d0309828, 0xeaee80000000163c1410319829,
  0xed4e000000001675ddb032182a, 0xfb8b0000000017d0977035182b, 0x109c800000000192b513038182c, 0x10e8700000000199ee47039182d,
  0x110e68000000019d8ae1039982e, 0x115a5800000001a4c41503a982f, 0x11cc4000000001af99e303c1830] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g31 := certifiedUsing13 0x12fc0000000001ce4d00da00c (g32 ++ g33 ++ g34) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g36 := certifiedBatch13 [
  0x8133000000000c2ffc30189815, 0x8679000000000cb0a4f0199816, 0x891c000000000cf0f9501a1817, 0x8e62000000000d71a2101b1818,
  0x9105000000000db1f6701b9819, 0x964b000000000e329f301c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g37 := certifiedBatch13 [
  0xa8c0000000000ff4edd020181b, 0xae06000000001075969021181c, 0xb5ef00000000113693b022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g38 := certifiedBatch13 [
  0xb892000000001176e81023181e, 0xc5c10000000012b88df025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g39 := certifiedBatch13 [
  0xc8640000000012f8e250261820, 0xd04d0000000013b9df70279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g40 := certifiedBatch13 [
  0xd83600000000147adc90291822, 0xdd7c0000000014fb85502a1823, 0xe5650000000015bc82702b9824] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g41 := certifiedBatch13 [
  0xed4e00000000167d7f902d1825, 0xeff10000000016bdd3f02d9826, 0xfd200000000017ff79d0301827, 0xffc300000000183fce30309828,
  0x105090000000018c076f0319829, 0x107ac000000001900cb5032182a, 0x1177e000000001a82c59035182b, 0x12750000000001c04bfd038182c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g35 := certifiedUsing13 0x1518000000000202a300f200d (g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g43 := certifiedBatch13 [
  0x7a9b800000000b8fb4d0169814, 0x8581800000000c99bf50189815, 0x8af4800000000d1ec490199816, 0x8dae000000000d6147301a1817,
  0x9321000000000de64c701b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g44 := certifiedBatch13 [
  0x95da800000000e28cf101b9819, 0x9b4d800000000eadd4501c981a, 0xae6000000000107f66b020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g45 := certifiedBatch13 [
  0xb3d30000000011046bf021181c, 0xbbff8000000011cbf3d022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g46 := certifiedBatch13 [
  0xbeb900000000120e767023181e, 0xcc5880000000135b039025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g47 := certifiedBatch13 [
  0xcf1200000000139d8630261820, 0xd73e8000000014650e10279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g48 := certifiedBatch13 [
  0xdf6b00000000152c95f0291822, 0xe4de0000000015b19b302a1823, 0xed0a80000000167923102b9824] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g49 := certifiedBatch13 [
  0xf537000000001740aaf02d1825, 0xf7f08000000017832d902d9826, 0x105900000000018cfbab0301827, 0x108498000000019123d50309828,
  0x10dbc8000000019974290319829, 0x110760000000019d9c53032182a, 0x120cf000000001b68d4f035182b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g42 := certifiedUsing13 0x15cc0000000002141500fa00e (g43 ++ g44 ++ g45 ++ g46 ++ g47 ++ g48 ++ g49) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g51 := certifiedBatch13 [
  0x7788000000000b459050141812, 0x7d82000000000bd7ab10151813, 0x8679000000000cb2d330169814, 0x926d000000000dd708b0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g52 := certifiedBatch13 [
  0x9867000000000e692370199816, 0x9b64000000000eb230d01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g53 := certifiedBatch13 [
  0xa15e000000000f444b901b1818, 0xa45b000000000f8d58f01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g54 := certifiedBatch13 [
  0xaa5500000000101f73b01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g55 := certifiedBatch13 [
  0xbf4000000000121ed15020181b, 0xc53a0000000012b0ec1021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g56 := certifiedBatch13 [
  0xce3100000000138c143022981d, 0xd12e0000000013d5219023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g57 := certifiedBatch13 [
  0xe01f000000001542647025981f, 0xe31c00000000158b71d0261820, 0xec1300000000166699f0279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g58 := certifiedBatch13 [
  0xf50a000000001741c210291822, 0xfb040000000017d3dcd02a1823, 0x103fb0000000018af04f02b9824, 0x10cf200000000198a2d102d1825,
  0x10fef0000000019d33a702d9826, 0x11ee0000000001b407d50301827, 0x121dd000000001b898ab0309828] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g50 := certifiedUsing13 0x17e80000000002486b011200f (g51 ++ g52 ++ g53 ++ g54 ++ g55 ++ g56 ++ g57 ++ g58) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g60 := certifiedBatch13 [
  0x7512000000000b099870129811, 0x7e90000000000bf1d610141812, 0x84e4000000000c8ca9d0151813, 0x8e62000000000d74e770169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g61 := certifiedBatch13 [
  0x9b0a000000000eaa8ef0189815, 0xa15e000000000f4562b0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g62 := certifiedBatch13 [
  0xa488000000000f92cc901a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g63 := certifiedBatch13 [
  0xaadc00000000102da0501b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g64 := certifiedBatch13 [
  0xae0600000000107b0a301b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g65 := certifiedBatch13 [
  0xb45a000000001115ddf01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g66 := certifiedBatch13 [
  0xca80000000001333c31020181b, 0xd0d40000000013ce96d021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g67 := certifiedBatch13 [
  0xda520000000014b6d47022981d, 0xdd7c0000000015043e5023181e, 0xed4e0000000016874fb025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g68 := certifiedBatch13 [
  0xf0780000000016d4b990261820, 0xf9f60000000017bcf730279821, 0x103740000000018a534d0291822, 0x109c800000000194008902a1823,
  0x11346000000001a2846302b9824, 0x11cc4000000001b1083d02d1825, 0x11fee000000001b5dedb02d9826] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g59 := certifiedUsing13 0x195000000000026b4f0122010 (g60 ++ g61 ++ g62 ++ g63 ++ g64 ++ g65 ++ g66 ++ g67 ++ g68) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g70 := certifiedBatch13 [
  0x8214000000000c47f8f0141812, 0x8895000000000ce72930151813, 0x9256800000000dd5f190169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g71 := certifiedBatch13 [
  0x9f58800000000f145210189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g72 := certifiedBatch13 [
  0xa5d9800000000fb38250199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g73 := certifiedBatch13 [
  0xa91a0000000010031a701a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g74 := certifiedBatch13 [
  0xaf9b0000000010a24ab01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g75 := certifiedBatch13 [
  0xb2db8000000010f1e2d01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g76 := certifiedBatch13 [
  0xb95c80000000119113101c981a, 0xd0200000000013be3bf020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g77 := certifiedBatch13 [
  0xd6a100000000145d6c3021181c, 0xe06280000000154c349022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g78 := certifiedBatch13 [
  0xe3a300000000159bccb023181e, 0xf3e5800000001729c55025981f, 0xf7260000000017795d70261820, 0x100e780000000186825d0279821,
  0x10aa9000000001956ee30291822, 0x1112a0000000019f61e702a1823] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g79 := certifiedBatch13 [
  0x11aeb800000001ae4e6d02b9824, 0x124ad000000001bd3af302d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g69 := certifiedUsing13 0x1a0400000000027cc1012a011 (g70 ++ g71 ++ g72 ++ g73 ++ g74 ++ g75 ++ g76 ++ g77 ++ g78 ++ g79) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g81 := certifiedBatch13 [
  0x93a8000000000df6a750151813, 0x9e34000000000ef90ff0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g82 := certifiedBatch13 [
  0xac440000000010519b70189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g83 := certifiedBatch13 [
  0xb34c0000000010fde130199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g84 := certifiedBatch13 [
  0xb6d000000000115404101a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g85 := certifiedBatch13 [
  0xbdd800000000120049d01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g86 := certifiedBatch13 [
  0xc15c0000000012566cb01b9819, 0xc864000000001302b2701c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g87 := certifiedBatch13 [
  0xe10000000000155da69020181b, 0xe808000000001609ec5021181c, 0xf29400000000170c54f022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g88 := certifiedBatch13 [
  0xf61800000000176277d023181e, 0x107ac000000001911263025981f, 0x10b300000000019674910261820, 0x115bc000000001a69b1b0279821,
  0x12048000000001b6c1a50291822, 0x12750000000001c1860102a1823] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g80 := certifiedUsing13 0x1c200000000002b1170142012 (g81 ++ g82 ++ g83 ++ g84 ++ g85 ++ g86 ++ g87 ++ g88) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g90 := certifiedBatch13 [
  0xa61d000000000fbb2430169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g91 := certifiedBatch13 [
  0xb4e100000000112521b0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g92 := certifiedBatch13 [
  0xbc430000000011da2070199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g93 := certifiedBatch13 [
  0xbff40000000012349fd01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g94 := certifiedBatch13 [
  0xc7560000000012e99e901b1818, 0xcb070000000013441df01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g95 := certifiedBatch13 [
  0xd2690000000013f91cb01c981a, 0xec40000000001672985020181b, 0xf3a2000000001727971021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g96 := certifiedBatch13 [
  0xfeb5000000001837153022981d, 0x10266000000001891949023181e, 0x114db000000001a56117025981f, 0x1188c000000001ab090d0261820,
  0x1239f000000001bc00ef0279821, 0x12eb2000000001ccf8d10291822, 0x13614000000001d848bd02a1823] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g89 := certifiedUsing13 0x1d880000000002d3fb0152013 (g90 ++ g91 ++ g92 ++ g93 ++ g94 ++ g95 ++ g96) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g98 := certifiedBatch13 [
  0xc1cc8000000012626b10189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g99 := certifiedBatch13 [
  0xc9b58000000013247f50199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g100 := certifiedBatch13 [
  0xcdaa00000000138589701a1817, 0xd5930000000014479db01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g101 := certifiedBatch13 [
  0xd9878000000014a8a7d01b9819, 0xe17080000000156abc101c981a, 0xfd2000000000181202f020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g102 := certifiedBatch13 [
  0x105090000000018d4173021181c, 0x110e68000000019f7359022981d, 0x114db000000001a583fb023181e, 0x128a1800000001c3d725025981f,
  0x12c96000000001c9e7c70261820, 0x13873800000001dc19ad0279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g97 := certifiedUsing13 0x1fa400000000030851016a014 (g98 ++ g99 ++ g100 ++ g101 ++ g102) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g104 := certifiedBatch13 [
  0xdba38000000014dcfdd0199816, 0xdff2000000001546c0f01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g105 := certifiedBatch13 [
  0xe88f00000000161a47301b1818, 0xecdd8000000016840a501b9819, 0xf57a80000000175790901c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g106 := certifiedBatch13 [
  0x113a0000000001a3be67020181b, 0x11c3d000000001b0f6cb021181c, 0x12928800000001c4cb61022981d, 0x12d77000000001cb6793023181e,
  0x142ff800000001ec748d025981f, 0x1474e000000001f310bf0261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g103 := certifiedUsing13 0x227400000000034e19018a015 (g104 ++ g105 ++ g106) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g108 := certifiedBatch13 [
  0xe9160000000016275cb01a1817, 0xf20d0000000017039bf01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g109 := certifiedBatch13 [
  0xf688800000001771bb901b9819, 0xff7f80000000184dfad01c981a, 0x11ee0000000001b50d83020181b, 0x127d7000000001c2d177021181c,
  0x13549800000001d77765022981d, 0x139c5000000001de595f023181e, 0x1502e80000000200c341025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g107 := certifiedUsing13 0x23dc000000000370fd019a016 (g108 ++ g109) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g111 := certifiedBatch13 [
  0xf6cc00000000177846501b1818, 0xfb5e0000000017e894301b9819, 0x104820000000018c92ff01c981a, 0x12480000000001bdb511020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g112 := certifiedBatch13 [
  0x12da4000000001cbbecd021181c, 0x13b5a000000001e0cd67022981d, 0x13fec000000001e7d245023181e, 0x156c60000000020aea9b025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g110 := certifiedUsing13 0x24900000000003826f01a2017 (g111 ++ g112) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g113 := certifiedBatch13 [
  0xec4000000000165a100aa009, 0xf780000000001771300b200a, 0x10e0000000000199f700c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g114 := certifiedBatch13 [
  0x25f80000000003a55301b2018] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g115 := certifiedBatch13 [
  0x26ac0000000003b6c501ba019, 0x28140000000003d9a901ca01a, 0x2d00000000000453c7020201b, 0x2e68000000000476ab021201c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g30 := certifiedUsing13 0x5a000000000008b9007a806 ([g31, g35, g42, g50, g59, g69, g80, g89, g97, g103, g107, g110] ++ g113 ++ g114 ++ g115) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g118 := certifiedBatch13 [
  0x9000000000000d96843020181b, 0x9480000000000e04137021181c, 0x9b40000000000ea86a5022981d, 0x9d80000000000edf31f023181e,
  0xa8c0000000000ff1181025981f, 0xab00000000001027dfb0261820, 0xb1c00000000010cc3690279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g119 := certifiedBatch13 [
  0xb8800000000011708d70291822, 0xbd000000000011de1cb02a1823, 0xc3c000000000128273902b9824, 0xca80000000001326ca702d1825,
  0xccc000000000135d92102d9826] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g120 := certifiedBatch13 [
  0xd80000000000146f7830301827, 0xda400000000014a63fd0309828, 0xdec0000000001513cf10319829, 0xe10000000000154a96b032182a,
  0xee80000000001693447035182b, 0xfc000000000017dbf23038182c, 0x10080000000001849817039182d, 0x102c0000000001880491039982e,
  0x107400000000018edd8503a982f, 0x10e000000000019922f303c1830] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g117 := certifiedUsing13 0x12000000000001b63d00c200b (g118 ++ g119 ++ g120) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g122 := certifiedBatch13 [
  0x71e8000000000abce570169814, 0x7c08000000000bb3fcf0189815, 0x8118000000000c2f88b0199816, 0x83a0000000000c6d4e901a1817,
  0x88b0000000000ce8da501b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g123 := certifiedBatch13 [
  0x8b38000000000d26a0301b9819, 0x9048000000000da22bf01c981a, 0xa200000000000f52951020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g124 := certifiedBatch13 [
  0xa710000000000fce20d021181c, 0xaea8000000001087727022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g125 := certifiedBatch13 [
  0xb1300000000010c5385023181e, 0xbdd80000000011fa15b025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g126 := certifiedBatch13 [
  0xc060000000001237db90261820, 0xc7f80000000012f12d30279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g127 := certifiedBatch13 [
  0xcf900000000013aa7ed0291822, 0xd4a00000000014260a902a1823, 0xdc380000000014df5c302b9824] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g128 := certifiedBatch13 [
  0xe3d0000000001598add02d1825, 0xe6580000000015d673b02d9826, 0xf30000000000170b5110301827, 0xf58800000000174916f0309828,
  0xfa980000000017c4a2b0319829, 0xfd20000000001802689032182a, 0x10c500000000019750bd035182b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g121 := certifiedUsing13 0x14400000000001ee2f00da00c (g122 ++ g123 ++ g124 ++ g125 ++ g126 ++ g127 ++ g128) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g130 := certifiedBatch13 [
  0x7080000000000a9c42f0141812, 0x7620000000000b25cb30151813, 0x7e90000000000bf41790169814, 0x89d0000000000d072810189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g131 := certifiedBatch13 [
  0x8f70000000000d90b050199816, 0x9240000000000dd574701a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g132 := certifiedBatch13 [
  0x97e0000000000e5efcb01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g133 := certifiedBatch13 [
  0x9ab0000000000ea3c0d01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g134 := certifiedBatch13 [
  0xa050000000000f2d49101c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g135 := certifiedBatch13 [
  0xb40000000000110ea5f020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g136 := certifiedBatch13 [
  0xb9a00000000011982e3021181c, 0xc2100000000012667a9022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g137 := certifiedBatch13 [
  0xc4e00000000012ab3eb023181e, 0xd2f0000000001403135025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g138 := certifiedBatch13 [
  0xd5c0000000001447d770261820, 0xde3000000000151623d0279821, 0xe6a00000000015e47030291822, 0xec4000000000166df8702a1823,
  0xf4b000000000173c44d02b9824, 0xfd2000000000180a91302d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g139 := certifiedBatch13 [
  0xfff000000000184f55502d9826, 0x10e000000000019a729f0301827] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g129 := certifiedUsing13 0x16800000000002262100f200d (g130 ++ g131 ++ g132 ++ g133 ++ g134 ++ g135 ++ g136 ++ g137 ++ g138 ++ g139) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g141 := certifiedBatch13 [
  0x6b88000000000a230bf0129811, 0x7440000000000af85690141812, 0x7a10000000000b868850151813, 0x82c8000000000c5bd2f0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g142 := certifiedBatch13 [
  0x8e68000000000d783670189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g143 := certifiedBatch13 [
  0x9438000000000e066830199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g144 := certifiedBatch13 [
  0x9720000000000e4d81101a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g145 := certifiedBatch13 [
  0x9cf0000000000edbb2d01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g146 := certifiedBatch13 [
  0x9fd8000000000f22cbb01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g147 := certifiedBatch13 [
  0xa5a8000000000fb0fd701c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g148 := certifiedBatch13 [
  0xba000000000011a2ab9020181b, 0xbfd0000000001230dd5021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g149 := certifiedBatch13 [
  0xc88800000000130627f022981d, 0xcb7000000000134d40d023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g150 := certifiedBatch13 [
  0xd9f80000000014b0bd3025981f, 0xdce00000000014f7d610261820, 0xe5980000000015cd20b0279821, 0xee500000000016a26b50291822,
  0xf4200000000017309d102a1823, 0xfcd8000000001805e7b02b9824] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g151 := certifiedBatch13 [
  0x105900000000018db32502d1825, 0x108780000000019224b302d9826] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g140 := certifiedUsing13 0x1740000000000238c700fa00e (g141 ++ g142 ++ g143 ++ g144 ++ g145 ++ g146 ++ g147 ++ g148 ++ g149 ++ g150 ++ g151) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g153 := certifiedBatch13 [
  0x72c0000000000ad434f0121810, 0x75f0000000000b224c10129811, 0x7f80000000000c0c9170141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g154 := certifiedBatch13 [
  0x85e0000000000ca8bfb0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g155 := certifiedBatch13 [
  0x8f70000000000d930510169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g156 := certifiedBatch13 [
  0x9c30000000000ecb6190189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g157 := certifiedBatch13 [
  0xa290000000000f678fd0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g158 := certifiedBatch13 [
  0xa5c0000000000fb5a6f01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g159 := certifiedBatch13 [
  0xac20000000001051d5301b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g160 := certifiedBatch13 [
  0xaf5000000000109fec501b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g161 := certifiedBatch13 [
  0xb5b000000000113c1a901c981a, 0xcc0000000000135ebc7020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g162 := certifiedBatch13 [
  0xd2600000000013faeab021181c, 0xdbf00000000014e5301022981d, 0xdf20000000001533473023181e, 0xef100000000016b9bad025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g163 := certifiedBatch13 [
  0xf240000000001707d1f0261820, 0xfbd00000000017f21750279821, 0x105600000000018dc5cb0291822, 0x10bc00000000019788af02a1823,
  0x11550000000001a62d0502b9824] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g152 := certifiedUsing13 0x1980000000000270b9011200f (g153 ++ g154 ++ g155 ++ g156 ++ g157 ++ g158 ++ g159 ++ g160 ++ g161 ++ g162 ++ g163) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g165 := certifiedBatch13 [
  0x7ce0000000000bcc76d0129811, 0x8700000000000cc4b8b0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g166 := certifiedBatch13 [
  0x8dc0000000000d6a39f0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g167 := certifiedBatch13 [
  0x97e0000000000e627bd0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g168 := certifiedBatch13 [
  0xa560000000000fad7e50189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g169 := certifiedBatch13 [
  0xac20000000001052ff90199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g170 := certifiedBatch13 [
  0xaf800000000010a5c0301a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g171 := certifiedBatch13 [
  0xb64000000000114b41701b1818, 0xb9a000000000119e02101b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g172 := certifiedBatch13 [
  0xc06000000000124383501c981a, 0xd800000000001486c7b020181b, 0xdec000000000152c48f021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g173 := certifiedBatch13 [
  0xe8e00000000016248ad022981d, 0xec400000000016774b7023181e, 0xfd200000000018150e9025981f, 0x10080000000001867cf30261820,
  0x10aa00000000019601110279821, 0x114c0000000001a5852f0291822] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g164 := certifiedUsing13 0x1b00000000000296050122010 (g165 ++ g166 ++ g167 ++ g168 ++ g169 ++ g170 ++ g171 ++ g172 ++ g173) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g175 := certifiedBatch13 [
  0x8ac0000000000d20cc50141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g176 := certifiedBatch13 [
  0x91b0000000000dcaf710151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g177 := certifiedBatch13 [
  0x9c18000000000eca3730169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g178 := certifiedBatch13 [
  0xa9f800000000101e8cb0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g179 := certifiedBatch13 [
  0xb0e80000000010c8b770199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g180 := certifiedBatch13 [
  0xb46000000000111dccd01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g181 := certifiedBatch13 [
  0xbb500000000011c7f7901b1818, 0xbec800000000121d0cf01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g182 := certifiedBatch13 [
  0xc5b80000000012c737b01c981a, 0xde0000000000151acd5020181b, 0xe4f00000000015c4f81021181c, 0xef580000000016c4383022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g183 := certifiedBatch13 [
  0xf2d00000000017194d9023181e, 0x104280000000018c2b87025981f, 0x107a0000000001917cdd0261820, 0x11208000000001a170df0279821,
  0x11c70000000001b164e10291822] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g174 := certifiedUsing13 0x1bc00000000002a8ab012a011 (g175 ++ g176 ++ g177 ++ g178 ++ g179 ++ g180 ++ g181 ++ g182 ++ g183) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g185 := certifiedBatch13 [
  0x9d80000000000eed2e70151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g186 := certifiedBatch13 [
  0xa8c00000000010016950169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g187 := certifiedBatch13 [
  0xb7c0000000001171b7d0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g188 := certifiedBatch13 [
  0xbf40000000001229df10199816, 0xc300000000001285f2b01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g189 := certifiedBatch13 [
  0xca8000000000133e19f01b1818, 0xce4000000000139a2d901b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g190 := certifiedBatch13 [
  0xd5c000000000145254d01c981a, 0xf0000000000016d6de3020181b, 0xf78000000000178f057021181c, 0x102c00000000018a3405022981d,
  0x106800000000018ff53f023181e, 0x11940000000001acbb61025981f, 0x11d00000000001b27c9b0261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g184 := certifiedUsing13 0x1e000000000002e09d0142012 (g185 ++ g186 ++ g187 ++ g188 ++ g189 ++ g190) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g192 := certifiedBatch13 [
  0xb1300000000010d0e010169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g193 := certifiedBatch13 [
  0xc0f0000000001253d490189815, 0xc8d00000000013154ed0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g194 := certifiedBatch13 [
  0xccc00000000013760bf01a1817, 0xd4a000000000143786301b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g195 := certifiedBatch13 [
  0xd89000000000149843501b9819, 0xe070000000001559bd901c981a, 0xfc000000000017fee97020181b, 0x103e00000000018c063b021181c,
  0x10fb00000000019e29b1022981d, 0x113a0000000001a43583023181e, 0x12750000000001c2709d025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g191 := certifiedUsing13 0x1f80000000000305e90152013 (g192 ++ g193 ++ g194 ++ g195) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g197 := certifiedBatch13 [
  0xceb80000000013a6ffb0189815, 0xd7280000000014767670199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g198 := certifiedBatch13 [
  0xdb600000000014de31d01a1817, 0xe3d00000000015ada8901b1818, 0xe80800000000161563f01b9819, 0xf0780000000016e4dab01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g199 := certifiedBatch13 [
  0x10e000000000019bafa5020181b, 0x11670000000001a8a711021181c, 0x12318000000001bc1a33022981d, 0x12750000000001c295e9023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g196 := certifiedUsing13 0x21c000000000033ddb016a014 (g197 ++ g198 ++ g199) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g201 := certifiedBatch13 [
  0xea4800000000164d55f0199816, 0xeee00000000016be64501a1817, 0xf8100000000017a081101b1818, 0xfca80000000018118f701b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g202 := certifiedBatch13 [
  0x105d80000000018f3ac301c981a, 0x12600000000001c0b10d020181b, 0x12f30000000001ced2d9021181c, 0x13cf8000000001e4058b022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g200 := certifiedUsing13 0x24c000000000038873018a015 (g201 ++ g202) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g203 := certifiedBatch13 [
  0xe40000000000158ff009a008, 0xfc000000000017e4b00aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g204 := certifiedBatch13 [
  0x1080000000000190f100b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g205 := certifiedBatch13 [
  0x26400000000003adbf019a016] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g206 := certifiedBatch13 [
  0x27000000000003c06501a2017, 0x28800000000003e5b101b2018, 0x29400000000003f85701ba019, 0x2ac000000000041da301ca01a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g116 := certifiedUsing13 0x60000000000009530082807 ([g117, g121, g129, g140, g152, g164, g174, g184, g191, g196, g200] ++ g203 ++ g204 ++ g205 ++ g206) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g209 := certifiedBatch13 [
  0x728e800000000ace3a90189815, 0x773b800000000b404cd0199816, 0x7992000000000b7955f01a1817, 0x7e3f000000000beb68301b1818,
  0x8095800000000c2471501b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g210 := certifiedBatch13 [
  0x8542800000000c9683901c981a, 0x95a0000000000e25c37020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g211 := certifiedBatch13 [
  0x9a4d000000000e97d5b021181c, 0xa150800000000f42f11022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g212 := certifiedBatch13 [
  0xa3a7000000000f7bfa3023181e, 0xaf5780000000109927d025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g213 := certifiedBatch13 [
  0xb1ae0000000010d230f0261820, 0xb8b180000000117d4c50279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g214 := certifiedBatch13 [
  0xbfb500000000122867b0291822, 0xc46200000000129a79f02a1823] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g215 := certifiedBatch13 [
  0xcb6580000000134595502b9824, 0xd2690000000013f0b0b02d1825, 0xd4bf800000001429b9d02d9826, 0xe070000000001546e770301827] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g216 := certifiedBatch13 [
  0xe2c680000000157ff090309828, 0xe7738000000015f202d0319829, 0xe9ca00000000162b0bf032182a, 0xf7d100000000178142b035182b,
  0x105d80000000018d7797038182c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g208 := certifiedUsing13 0x12b40000000001c84900aa009 (g209 ++ g210 ++ g211 ++ g212 ++ g213 ++ g214 ++ g215 ++ g216) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g218 := certifiedBatch13 [
  0x66de0000000009b27110151813, 0x6e37000000000a65e530169814, 0x7803000000000b552ab0189815, 0x7ce9000000000bcccd70199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g219 := certifiedBatch13 [
  0x7f5c000000000c089ed01a1817, 0x8442000000000c8041901b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g220 := certifiedBatch13 [
  0x86b5000000000cbc12f01b9819, 0x8b9b000000000d33b5b01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g221 := certifiedBatch13 [
  0x9cc0000000000ed66f5020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g222 := certifiedBatch13 [
  0xa1a6000000000f4e121021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g223 := certifiedBatch13 [
  0xa8ff000000001001863022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g224 := certifiedBatch13 [
  0xab7200000000103d579023181e, 0xb7b10000000011686e7025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g225 := certifiedBatch13 [
  0xba240000000011a43fd0261820, 0xc17d000000001257b3f0279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g226 := certifiedBatch13 [
  0xc8d600000000130b2810291822, 0xcdbc000000001382cad02a1823, 0xd5150000000014363ef02b9824, 0xdc6e0000000014e9b3102d1825,
  0xdee100000000152584702d9826] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g227 := certifiedBatch13 [
  0xeb200000000016509b50301827, 0xed9300000000168c6cb0309828, 0xf2790000000017040f70319829, 0xf4ec00000000173fe0d032182a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g217 := certifiedUsing13 0x13980000000001de8b00b200a (g218 ++ g219 ++ g220 ++ g221 ++ g222 ++ g223 ++ g224 ++ g225 ++ g226 ++ g227) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g229 := certifiedBatch13 [
  0x60300000000009111290121810, 0x62dc0000000009527470129811, 0x6ae0000000000a169a10141812, 0x7038000000000a995dd0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g230 := certifiedBatch13 [
  0x783c000000000b5d8370169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g231 := certifiedBatch13 [
  0x82ec000000000c630af0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g232 := certifiedBatch13 [
  0x8844000000000ce5ceb0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g233 := certifiedBatch13 [
  0x8af0000000000d2730901a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g234 := certifiedBatch13 [
  0x9048000000000da9f4501b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g235 := certifiedBatch13 [
  0x92f4000000000deb56301b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g236 := certifiedBatch13 [
  0x984c000000000e6e19f01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g237 := certifiedBatch13 [
  0xab00000000001037c71020181b, 0xb0580000000010ba8ad021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g238 := certifiedBatch13 [
  0xb85c00000000117eb07022981d, 0xbb080000000011c0125023181e, 0xc864000000001306fbb025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g239 := certifiedBatch13 [
  0xcb100000000013485d90261820, 0xd31400000000140c8330279821, 0xdb180000000014d0a8d0291822, 0xe0700000000015536c902a1823,
  0xe87400000000161792302b9824, 0xf0780000000016dbb7d02d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g228 := certifiedUsing13 0x156000000000020b0f00c200b (g229 ++ g230 ++ g231 ++ g232 ++ g233 ++ g234 ++ g235 ++ g236 ++ g237 ++ g238 ++ g239) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g241 := certifiedBatch13 [
  0x5a2d00000000087f01700f180d, 0x5d2e8000000008c8bc100f980e, 0x66330000000009a5ebf011180f, 0x6c36000000000a396130121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g242 := certifiedBatch13 [
  0x6f37800000000a831bd0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g243 := certifiedBatch13 [
  0x783c000000000b604bb0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g244 := certifiedBatch13 [
  0x7e3f000000000bf3c0f0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g245 := certifiedBatch13 [
  0x8743800000000cd0f0d0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g246 := certifiedBatch13 [
  0x9349800000000df7db50189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g247 := certifiedBatch13 [
  0x994c800000000e8b5090199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g248 := certifiedBatch13 [
  0x9c4e000000000ed50b301a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g249 := certifiedBatch13 [
  0xa251000000000f6880701b1818, 0xa552800000000fb23b101b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g250 := certifiedBatch13 [
  0xab55800000001045b0501c981a, 0xc060000000001249cab020181b, 0xc6630000000012dd3ff021181c, 0xcf678000000013ba6fd022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g251 := certifiedBatch13 [
  0xd2690000000014042a7023181e, 0xe170800000001574cf9025981f, 0xe4720000000015be8a30261820, 0xed7680000000169bba10279821,
  0xf67b000000001778e9f0291822] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g240 := certifiedUsing13 0x180c00000000024dd500da00c (g241 ++ g242 ++ g243 ++ g244 ++ g245 ++ g246 ++ g247 ++ g248 ++ g249 ++ g250 ++ g251) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g253 := certifiedBatch13 [
  0x67890000000009c74ef00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g254 := certifiedBatch13 [
  0x718e000000000abd891011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g255 := certifiedBatch13 [
  0x783c000000000b61afd0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g256 := certifiedBatch13 [
  0x7b93000000000bb3c330129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g257 := certifiedBatch13 [
  0x8598000000000ca9fd50141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g258 := certifiedBatch13 [
  0x8c46000000000d4e2410151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g259 := certifiedBatch13 [
  0x964b000000000e445e30169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g260 := certifiedBatch13 [
  0xa3a7000000000f8cabb0189815, 0xaa55000000001030d270199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g261 := certifiedBatch13 [
  0xadac000000001082e5d01a1817, 0xb45a0000000011270c901b1818, 0xb7b10000000011791ff01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g262 := certifiedBatch13 [
  0xbe5f00000000121d46b01c981a, 0xd5c000000000145bce5020181b, 0xdc6e0000000014fff51021181c, 0xe6730000000015f62f3022981d,
  0xe9ca000000001648429023181e, 0xfa7d0000000017e2a37025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g252 := certifiedUsing13 0x1ab80000000002909b00f200d (g253 ++ g254 ++ g255 ++ g256 ++ g257 ++ g258 ++ g259 ++ g260 ++ g261 ++ g262) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g264 := certifiedBatch13 [
  0x7557000000000b1abd7011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g265 := certifiedBatch13 [
  0x7c3e000000000bc474b0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g266 := certifiedBatch13 [
  0x7fb1800000000c195050129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g267 := certifiedBatch13 [
  0x8a0c000000000d17e330141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g268 := certifiedBatch13 [
  0x90f3000000000dc19a70151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g269 := certifiedBatch13 [
  0x9b4d800000000ec02d50169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g270 := certifiedBatch13 [
  0xa91b8000000010139bd0189815, 0xb0028000000010bd5310199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g271 := certifiedBatch13 [
  0xb3760000000011122eb01a1817, 0xba5d0000000011bbe5f01b1818, 0xbdd0800000001210c1901b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g272 := certifiedBatch13 [
  0xc4b78000000012ba78d01c981a, 0xdce000000000150c7a3020181b, 0xe3c70000000015b6317021181c, 0xee218000000016b4c45022981d,
  0xf1950000000017099ff023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g263 := certifiedUsing13 0x1b9c0000000002a6dd00fa00e (g264 ++ g265 ++ g266 ++ g267 ++ g268 ++ g269 ++ g270 ++ g271 ++ g272) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g274 := certifiedBatch13 [
  0x8844000000000cecc350121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g275 := certifiedBatch13 [
  0x8c0d000000000d49f7b0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g276 := certifiedBatch13 [
  0x9768000000000e6194d0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g277 := certifiedBatch13 [
  0x9efa000000000f1bfd90151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g278 := certifiedBatch13 [
  0xaa550000000010339ab0169814, 0xb9790000000011a86c30189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g279 := certifiedBatch13 [
  0xc10b000000001262d4f0199816, 0xc4d40000000012c009501a1817, 0xcc6600000000137a72101b1818, 0xd02f0000000013d7a6701b9819,
  0xd7c10000000014920f301c981a, 0xf24000000000171e7dd020181b, 0xf9d20000000017d8e69021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g273 := certifiedUsing13 0x1e480000000002e9a3011200f (g274 ++ g275 ++ g276 ++ g277 ++ g278 ++ g279) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g281 := certifiedBatch13 [
  0x944a000000000e1511f0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g282 := certifiedBatch13 [
  0xa050000000000f3d6090141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g283 := certifiedBatch13 [
  0xa854000000001002ea50151813, 0xb45a00000000112b38f0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g284 := certifiedBatch13 [
  0xc4620000000012b64c70189815, 0xcc6600000000137bd630199816, 0xd0680000000013de9b101a1817, 0xd86c0000000014a424d01b1818,
  0xdc6e000000001506e9b01b9819, 0xe4720000000015cc73701c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g285 := certifiedBatch13 [
  0x1008000000000187fd59020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g280 := certifiedUsing13 0x2010000000000316270122010 (g281 ++ g282 ++ g283 ++ g284 ++ g285) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g287 := certifiedBatch13 [
  0xa4c4000000000fab4670141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g288 := certifiedBatch13 [
  0xad0100000000107660b0151813, 0xb95c8000000011a70810169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g289 := certifiedBatch13 [
  0xc9d680000000133d3c90189815, 0xd21380000000140856d0199816, 0xd63200000000146de3f01a1817, 0xde6f000000001538fe301b1818,
  0xe28d80000000159e8b501b9819, 0xeaca800000001669a5901c981a, 0x107a0000000001930817020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g286 := certifiedUsing13 0x20f400000000032c69012a011 (g287 ++ g288 ++ g289) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g291 := certifiedBatch13 [
  0xbb080000000011d0c3d0151813, 0xc86400000000131a7570169814, 0xda340000000014d20cf0189815, 0xe31c0000000015add8b0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g292 := certifiedBatch13 [
  0xe79000000000161bbe901a1817, 0xf0780000000016f78a501b1818, 0xf4ec00000000176570301b9819, 0xfdd40000000018413bf01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g290 := certifiedUsing13 0x23a000000000036f2f0142012 (g291 ++ g292) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g293 := certifiedBatch13 [
  0x256800000000039bb30152013] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g294 := certifiedBatch13 [
  0x28140000000003de79016a014, 0x2ba400000000043781018a015, 0x2d6c00000000046405019a016, 0x2e5000000000047a4701a2017] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g207 := certifiedUsing13 0x7200000000000b21009a808 ([g208, g217, g228, g240, g252, g263, g273, g280, g286, g290] ++ g293 ++ g294) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g297 := certifiedBatch13 [
  0x5c0a0000000008ac895011180f, 0x61740000000009311b10121810, 0x642900000000097363f0129811, 0x6c48000000000a3a3e90141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g298 := certifiedBatch13 [
  0x71b2000000000abed050151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g299 := certifiedBatch13 [
  0x79d1000000000b85aaf0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g300 := certifiedBatch13 [
  0x84a5000000000c8ece70189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g301 := certifiedBatch13 [
  0x8a0f000000000d136030199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g302 := certifiedBatch13 [
  0x8cc4000000000d55a9101a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g303 := certifiedBatch13 [
  0x922e000000000dda3ad01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g304 := certifiedBatch13 [
  0x94e3000000000e1c83b01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g305 := certifiedBatch13 [
  0x9a4d000000000ea115701c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g306 := certifiedBatch13 [
  0xad40000000001071139020181b, 0xb2aa0000000010f5a55021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g307 := certifiedBatch13 [
  0xbac90000000011bc7ff022981d, 0xbd7e0000000011fec8d023181e, 0xcb0700000000134a353025981f, 0xcdbc00000000138c7e10261820,
  0xd5db00000000145358b0279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g308 := certifiedBatch13 [
  0xddfa00000000151a3350291822, 0xe36400000000159ec5102a1823, 0xeb830000000016659fb02b9824] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g296 := certifiedUsing13 0x15a80000000002124700b200a (g297 ++ g298 ++ g299 ++ g300 ++ g301 ++ g302 ++ g303 ++ g304 ++ g305 ++ g306 ++ g307 ++ g308) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g310 := certifiedBatch13 [
  0x58980000000008594b900f180d, 0x5b8c0000000008a1bef00f980e, 0x646800000000097b191011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g311 := certifiedBatch13 [
  0x6a50000000000a0bffd0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g312 := certifiedBatch13 [
  0x6d44000000000a547330129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g313 := certifiedBatch13 [
  0x7620000000000b2dcd50141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g314 := certifiedBatch13 [
  0x7c08000000000bbeb410151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g315 := certifiedBatch13 [
  0x84e4000000000c980e30169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g316 := certifiedBatch13 [
  0x90b4000000000db9dbb0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g317 := certifiedBatch13 [
  0x969c000000000e4ac270199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g318 := certifiedBatch13 [
  0x9990000000000e9335d01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g319 := certifiedBatch13 [
  0x9f78000000000f241c901b1818, 0xa26c000000000f6c8ff01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g320 := certifiedBatch13 [
  0xa854000000000ffd76b01c981a, 0xbd000000000011f89e5020181b, 0xc2e8000000001289851021181c, 0xcbc4000000001362df3022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g321 := certifiedBatch13 [
  0xceb80000000013ab529023181e, 0xdd7c000000001515937025981f, 0xe07000000000155e06d0261820, 0xe94c00000000163760f0279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g309 := certifiedUsing13 0x17a00000000002439b00c200b (g310 ++ g311 ++ g312 ++ g313 ++ g314 ++ g315 ++ g316 ++ g317 ++ g318 ++ g319 ++ g320 ++ g321) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g323 := certifiedBatch13 [
  0x63ab00000000096a24300f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g324 := certifiedBatch13 [
  0x66fd8000000009bbd7500f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g325 := certifiedBatch13 [
  0x70f5000000000ab0f0b011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g326 := certifiedBatch13 [
  0x779a000000000b5456f0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g327 := certifiedBatch13 [
  0x7aec800000000ba60a10129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g328 := certifiedBatch13 [
  0x84e4000000000c9b2370141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g329 := certifiedBatch13 [
  0x8b89000000000d3e89b0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g330 := certifiedBatch13 [
  0x9580800000000e33a310169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g331 := certifiedBatch13 [
  0xa2ca800000000f7a6f90189815, 0xa96f80000000101dd5d0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g332 := certifiedBatch13 [
  0xacc200000000106f88f01a1817, 0xb367000000001112ef301b1818, 0xb6b9800000001164a2501b9819, 0xbd5e80000000120808901c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g333 := certifiedBatch13 [
  0xd4a0000000001443ee7020181b, 0xdb450000000014e754b021181c, 0xe53c8000000015dc6e1022981d, 0xe88f00000000162e213023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g322 := certifiedUsing13 0x1a9400000000028d9900da00c (g323 ++ g324 ++ g325 ++ g326 ++ g327 ++ g328 ++ g329 ++ g330 ++ g331 ++ g332 ++ g333) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g335 := certifiedBatch13 [
  0x726f000000000ad5efb00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g336 := certifiedBatch13 [
  0x7d82000000000be6c85011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g337 := certifiedBatch13 [
  0x84e4000000000c9cae10121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g338 := certifiedBatch13 [
  0x8895000000000cf7a0f0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g339 := certifiedBatch13 [
  0x93a8000000000e087990141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g340 := certifiedBatch13 [
  0x9b0a000000000ebe5f50151813, 0xa61d000000000fcf37f0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g341 := certifiedBatch13 [
  0xb4e100000000113b0370189815, 0xbc430000000011f0e930199816, 0xbff400000000124bdc101a1817, 0xc756000000001301c1d01b1818,
  0xcb0700000000135cb4b01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g342 := certifiedBatch13 [
  0xd2690000000014129a701c981a, 0xec4000000000168f3e9020181b, 0xf3a2000000001745245021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g334 := certifiedUsing13 0x1d880000000002d79700f200d (g335 ++ g336 ++ g337 ++ g338 ++ g339 ++ g340 ++ g341 ++ g342) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g344 := certifiedBatch13 [
  0x81b1000000000c4e103011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g345 := certifiedBatch13 [
  0x8952000000000d0a2070121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g346 := certifiedBatch13 [
  0x8d22800000000d682890129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g347 := certifiedBatch13 [
  0x9894000000000e8240f0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g348 := certifiedBatch13 [
  0xa035000000000f3e5130151813, 0xaba68000000010586990169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g349 := certifiedBatch13 [
  0xbae88000000011d08a10189815, 0xc28980000000128c9a50199816, 0xc65a0000000012eaa2701a1817, 0xcdfb0000000013a6b2b01b1818,
  0xd1cb800000001404bad01b9819, 0xd96c8000000014c0cb101c981a, 0xf42000000000175303f020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g343 := certifiedUsing13 0x1e840000000002f04100fa00e (g344 ++ g345 ++ g346 ++ g347 ++ g348 ++ g349) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g351 := certifiedBatch13 [
  0x969c000000000e527790121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g352 := certifiedBatch13 [
  0x9acb000000000eb9bf70129811, 0xa758000000000fef9710141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g353 := certifiedBatch13 [
  0xafb60000000010be26d0151813, 0xbc430000000011f3fe70169814, 0xccff0000000013911df0189815, 0xd55d00000000145fadb0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g354 := certifiedBatch13 [
  0xd98c0000000014c6f5901a1817, 0xe1ea00000000159585501b1818, 0xe6190000000015fccd301b9819, 0xee770000000016cb5cf01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g350 := certifiedUsing13 0x217800000000033a3f011200f (g351 ++ g352 ++ g353 ++ g354) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g356 := certifiedBatch13 [
  0xa3e6000000000f9aceb0129811, 0xb1300000000010e325d0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g357 := certifiedBatch13 [
  0xba0c0000000011be0a90151813, 0xc75600000000130661b0169814, 0xd90e0000000014bc2b30189815, 0xe1ea0000000015970ff0199816,
  0xe65800000000160482501a1817, 0xef340000000016df67101b1818, 0xf3a200000000174cd9701b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g355 := certifiedUsing13 0x237000000000036b930122010 (g356 ++ g357) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g359 := certifiedBatch13 [
  0xb61c00000000115ced30141812, 0xbf3700000000123dfc70151813, 0xccdf80000000138f9350169814, 0xdf15800000001551b1d0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g360 := certifiedBatch13 [
  0xe830800000001632c110199816, 0xecbe0000000016a348b01a1817, 0xf5d900000000178457f01b1818, 0xfa668000000017f4df901b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g358 := certifiedUsing13 0x246c0000000003843d012a011 (g359 ++ g360) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g361 := certifiedBatch13 [
  0x27600000000003ce3b0142012, 0x29580000000003ff8f0152013] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g362 := certifiedBatch13 [
  0x2c4c0000000004498d016a014, 0x303c0000000004ac35018a015, 0x32340000000004dd89019a016] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g295 := certifiedUsing13 0x7e00000000000c5500aa809 ([g296, g309, g322, g334, g343, g350, g355, g358] ++ g361 ++ g362) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g365 := certifiedBatch13 [
  0x5cd00000000008c18db00f180d, 0x5fe800000000090d89d00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g366 := certifiedBatch13 [
  0x69300000000009f17e3011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g367 := certifiedBatch13 [
  0x6f60000000000a897670121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g368 := certifiedBatch13 [
  0x7278000000000ad57290129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g369 := certifiedBatch13 [
  0x7bc0000000000bb966f0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g370 := certifiedBatch13 [
  0x81f0000000000c515f30151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g371 := certifiedBatch13 [
  0x8b38000000000d355390169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g372 := certifiedBatch13 [
  0x9798000000000e654410189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g373 := certifiedBatch13 [
  0x9dc8000000000efd3c50199816, 0xa0e0000000000f4938701a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g374 := certifiedBatch13 [
  0xa710000000000fe130b01b1818, 0xaa2800000000102d2cd01b9819, 0xb0580000000010c525101c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g375 := certifiedBatch13 [
  0xc6000000000012d909f020181b, 0xcc30000000001371023021181c, 0xd578000000001454f69022981d, 0xd8900000000014a0f2b023181e,
  0xe80800000000161cdf5025981f, 0xeb20000000001668db70261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g364 := certifiedUsing13 0x18c000000000025fe100c200b (g365 ++ g366 ++ g367 ++ g368 ++ g369 ++ g370 ++ g371 ++ g372 ++ g373 ++ g374 ++ g375) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g377 := certifiedBatch13 [
  0x686a0000000009dfb5900f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g378 := certifiedBatch13 [
  0x6be5000000000a3564f00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g379 := certifiedBatch13 [
  0x7656000000000b36731011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g380 := certifiedBatch13 [
  0x7d4c000000000be1d1d0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g381 := certifiedBatch13 [
  0x80c7000000000c378130129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g382 := certifiedBatch13 [
  0x8b38000000000d388f50141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g383 := certifiedBatch13 [
  0x922e000000000de3ee10151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g384 := certifiedBatch13 [
  0x9c9f000000000ee4fc30169814, 0xaa8b00000000103bb9b0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g385 := certifiedBatch13 [
  0xb1810000000010e71870199816, 0xb4fc00000000113cc7d01a1817, 0xbbf20000000011e826901b1818, 0xbf6d00000000123dd5f01b9819,
  0xc6630000000012e934b01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g386 := certifiedBatch13 [
  0xdec0000000001541005020181b, 0xe5b60000000015ec5f1021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g376 := certifiedUsing13 0x1bd80000000002ad7b00da00c (g377 ++ g378 ++ g379 ++ g380 ++ g381 ++ g382 ++ g383 ++ g384 ++ g385 ++ g386) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g388 := certifiedBatch13 [
  0x77e2000000000b5d40100f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g389 := certifiedBatch13 [
  0x837c000000000c7b67f011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g390 := certifiedBatch13 [
  0x8b38000000000d3a2d30121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g391 := certifiedBatch13 [
  0x8f16000000000d998fd0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g392 := certifiedBatch13 [
  0x9ab0000000000eb7b7b0141812, 0xa26c000000000f767cf0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g393 := certifiedBatch13 [
  0xae06000000001094a4d0169814, 0xbd7e0000000012122f50189815, 0xc53a0000000012d0f490199816, 0xc91800000000133057301a1817,
  0xd0d40000000013ef1c701b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g394 := certifiedBatch13 [
  0xd4b200000000144e7f101b9819, 0xdc6e00000000150d44501c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g387 := certifiedUsing13 0x1ef00000000002fb1500f200d (g388 ++ g389 ++ g390 ++ g391 ++ g392 ++ g393 ++ g394) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g396 := certifiedBatch13 [
  0x87de000000000ce7b99011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g397 := certifiedBatch13 [
  0x8fdc000000000dacf650121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g398 := certifiedBatch13 [
  0x93db000000000e0f94b0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g399 := certifiedBatch13 [
  0x9fd8000000000f376fd0141812, 0xa7d6000000000ffcac90151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g400 := certifiedBatch13 [
  0xb3d300000000112487b0169814, 0xc3cf0000000012af0130189815, 0xcbcd0000000013743df0199816, 0xcfcc0000000013d6dc501a1817,
  0xd7ca00000000149c19101b1818, 0xdbc90000000014feb7701b9819, 0xe3c70000000015c3f4301c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g395 := certifiedUsing13 0x1ff8000000000314f300fa00e (g396 ++ g397 ++ g398 ++ g399 ++ g400) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g402 := certifiedBatch13 [
  0x9dc8000000000f0551b0121810, 0xa22a000000000f71a350129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g403 := certifiedBatch13 [
  0xaf500000000010b69830141812, 0xb81400000000118f3b70151813, 0xc53a0000000012d43050169814, 0xd6c200000000148576d0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g404 := certifiedBatch13 [
  0xdf8600000000155e1a10199816, 0xe3e80000000015ca6bb01a1817, 0xecac0000000016a30ef01b1818, 0xf10e00000000170f60901b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g401 := certifiedUsing13 0x23100000000003628d011200f (g402 ++ g403 ++ g404) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g406 := certifiedBatch13 [
  0xabb400000000105dad10129811, 0xb9a00000000011b60870141812, 0xc2e800000000129b9ab0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g407 := certifiedBatch13 [
  0xd0d40000000013f3f610169814, 0xe3640000000015bf1a90189815, 0xecac0000000016a4acd0199816, 0xf15000000000171775f01a1817,
  0xfa980000000017fd08301b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g405 := certifiedUsing13 0x2520000000000396490122010 (g406 ++ g407) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g408 := certifiedBatch13 [
  0x26280000000003b027012a011] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g409 := certifiedBatch13 [
  0x29400000000003fdc10142012, 0x2b500000000004317d0152013, 0x2e6800000000047f17016a014, 0x32880000000004e68f018a015] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g363 := certifiedUsing13 0x8400000000000cef00b280a ([g364, g376, g387, g395, g401, g405] ++ g408 ++ g409) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g412 := certifiedBatch13 [
  0x71e8000000000acad8500f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g413 := certifiedBatch13 [
  0x75b4000000000b2880300f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g414 := certifiedBatch13 [
  0x8118000000000c4177d011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g415 := certifiedBatch13 [
  0x88b0000000000cfcc790121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g416 := certifiedBatch13 [
  0x8c7c000000000d5a6f70129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g417 := certifiedBatch13 [
  0x97e0000000000e736710141812, 0x9f78000000000f2eb6d0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g418 := certifiedBatch13 [
  0xaadc000000001047ae70169814, 0xba0c0000000011be4df0189815, 0xc1a40000000012799db0199816, 0xc5700000000012d745901a1817,
  0xcd0800000000139295501b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g419 := certifiedBatch13 [
  0xd0d40000000013f03d301b9819, 0xd86c0000000014ab8cf01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g411 := certifiedUsing13 0x1e600000000002ed3f00da00c (g412 ++ g413 ++ g414 ++ g415 ++ g416 ++ g417 ++ g418 ++ g419) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g421 := certifiedBatch13 [
  0x82c8000000000c6be0d00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g422 := certifiedBatch13 [
  0x8f70000000000da4a73011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g423 := certifiedBatch13 [
  0x97e0000000000e752b70121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g424 := certifiedBatch13 [
  0x9c18000000000edd6d90129811, 0xa8c000000000101633f0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g425 := certifiedBatch13 [
  0xb1300000000010e6b830151813, 0xbdd800000000121f7e90169814, 0xceb80000000013c08710189815, 0xd7280000000014910b50199816,
  0xdb600000000014f94d701a1817, 0xe3d00000000015c9d1b01b1818, 0xe80800000000163213d01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g420 := certifiedUsing13 0x21c00000000003421100f200d (g421 ++ g422 ++ g423 ++ g424 ++ g425) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g427 := certifiedBatch13 [
  0x9438000000000e1b0c5011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g428 := certifiedBatch13 [
  0x9cf0000000000ef2a210121810, 0xa14c000000000f5e6cf0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g429 := certifiedBatch13 [
  0xae600000000010a1cd90141812, 0xb7180000000011796350151813, 0xc42c0000000012bcc3f0169814, 0xd59c00000000146bef70189815,
  0xde540000000015438530199816, 0xe2b00000000015af50101a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g430 := certifiedBatch13 [
  0xeb68000000001686e5d01b1818, 0xefc40000000016f2b0b01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g426 := certifiedUsing13 0x22e000000000035e5700fa00e (g427 ++ g428 ++ g429 ++ g430) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g432 := certifiedBatch13 [
  0xac2000000000106b05f0121810, 0xb0e80000000010e16b10129811, 0xbf400000000012449a70141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g433 := certifiedBatch13 [
  0xc8d000000000133164b0151813, 0xd7280000000014949410169814, 0xea4800000000166e2890189815, 0xf3d800000000175af2d0199816,
  0xf8a00000000017d157f01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g431 := certifiedUsing13 0x26400000000003b329011200f (g432 ++ g433) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g434 := certifiedBatch13 [
  0x28800000000003ebb50122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g435 := certifiedBatch13 [
  0x29a0000000000407fb012a011, 0x2d0000000000045ccd0142012, 0x2f40000000000495590152013, 0x32a00000000004ea2b016a014] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g410 := certifiedUsing13 0x9000000000000e2300c280b ([g411, g420, g426, g431] ++ g434 ++ g435) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g438 := certifiedBatch13 [
  0x9321000000000e01d1f00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g439 := certifiedBatch13 [
  0xa15e000000000f62861011180f, 0xaadc00000000104da8d0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g440 := certifiedBatch13 [
  0xaf9b0000000010c33a30129811, 0xbdd8000000001223ee50141812, 0xc75600000000130f1110151813, 0xd59300000000146fc530169814,
  0xe88f0000000016460ab0189815, 0xf20d0000000017312d70199816, 0xf6cc0000000017a6bed01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g437 := certifiedUsing13 0x25f80000000003ac8b00f200d (g438 ++ g439 ++ g440) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g442 := certifiedBatch13 [
  0xa6bf000000000fe8087011180f, 0xb08e0000000010db23b0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g443 := certifiedBatch13 [
  0xb575800000001154b150129811, 0xc42c0000000012c15a30141812, 0xcdfb0000000013b47570151813, 0xdcb18000000015211e50169814,
  0xf04f80000000170754d0189815, 0xfa1e8000000017fa7010199816, 0xff06000000001873fdb01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g441 := certifiedUsing13 0x273c0000000003cc6d00fa00e (g442 ++ g443) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g444 := certifiedBatch13 [
  0x2b0800000000042c13011200f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g445 := certifiedBatch13 [
  0x2d9000000000046bd70122010, 0x2ed400000000048bb9012a011, 0x32a00000000004eb5f0142012, 0x352800000000052b230152013] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g436 := certifiedUsing13 0xa200000000000ff100da80c ([g437, g441] ++ g444 ++ g445) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g448 := certifiedBatch13 [
  0xb9460000000011b5049011180f, 0xc42c0000000012c3a550121810, 0xc99f00000000134af5b0129811, 0xd9f80000000014e0e6d0141812,
  0xe4de0000000015ef8790151813, 0xf53700000000178578b0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g449 := certifiedBatch13 [
  0x10b030000000019a2ba30189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g447 := certifiedUsing13 0x2b9800000000043a8300fa00e (g448 ++ g449) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g450 := certifiedBatch13 [
  0x2fd00000000004a4fd011200f, 0x32a00000000004ebf90122010, 0x340800000000050f77012a011, 0x3840000000000579f10142012] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g446 := certifiedUsing13 0xb4000000000011bf00f280d ([g447] ++ g450) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g451 := certifiedBatch13 [
  0x3c000000000005b70052804, 0xa350000000000fcf5007a806, 0xba30000000001210d0082807, 0x107d00000000019bc5009a808,
  0x14310000000001f99d00aa809, 0x162f00000000022c2500b280a, 0x1a730000000002986d00c280b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g452 := certifiedBatch13 [
  0xba0000000000125900fa80e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g453 := certifiedBatch13 [
  0xcc00000000001427011280f, 0xd80000000000155b0122810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g0 := certifiedUsing13 0x30000000000004d0033001 ([g1, g30, g116, g207, g295, g363, g410, g436, g446] ++ g451 ++ g452 ++ g453) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g455 := certifiedBatch13 [
  0x3e580000000005ff3007a806, 0x428000000000066910082807, 0x4ef80000000007a6b009a808, 0x574800000000087a700aa809,
  0x5b700000000008e4500b280a, 0x63c00000000009b8100c280b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g456 := certifiedBatch13 [
  0x7038000000000af5b00da80c, 0x7cb0000000000c33500f280d, 0x80d8000000000c9d300fa80e, 0x8d50000000000ddad011280f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g457 := certifiedBatch13 [
  0x95a0000000000eae90122810, 0x99c8000000000f187012a811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g454 := certifiedUsing13 0x214000000000034f0033001 (g455 ++ g456 ++ g457) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g460 := certifiedBatch13 [
  0x10bc000000000194e1011200f, 0x11b80000000001ad0d0122010, 0x12360000000001b923012a011, 0x13b00000000001dd650142012,
  0x14ac0000000001f5910152013, 0x1626000000000219d3016a014, 0x181e00000000024a2b018a015] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g461 := certifiedBatch13 [
  0x191a00000000026257019a016, 0x199800000000026e6d01a2017] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g462 := certifiedBatch13 [
  0x1a940000000002869901b2018] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g463 := certifiedBatch13 [
  0x1b12000000000292af01ba019] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g464 := certifiedBatch13 [
  0x1c0e0000000002aadb01ca01a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g465 := certifiedBatch13 [
  0x1f800000000002ff75020201b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g466 := certifiedBatch13 [
  0x207c000000000317a1021201c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g467 := certifiedBatch13 [
  0x21f600000000033be3022a01d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g468 := certifiedBatch13 [
  0x2274000000000347f9023201e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g469 := certifiedBatch13 [
  0x24ea00000000038467025a01f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g470 := certifiedBatch13 [
  0x25680000000003907d0262020, 0x26e20000000003b4bf027a021] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g471 := certifiedBatch13 [
  0x285c0000000003d9010292022, 0x29580000000003f12d02a2023, 0x2ad20000000004156f02ba024, 0x2c4c000000000439b102d2025,
  0x2cca000000000445c702da026] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g459 := certifiedUsing13 0x3f0000000000060b004a803 (g460 ++ g461 ++ g462 ++ g463 ++ g464 ++ g465 ++ g466 ++ g467 ++ g468 ++ g469 ++ g470 ++ g471) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g474 := certifiedBatch13 [
  0x94c0000000000e07cfd020181b, 0x9966000000000e78f09021181c, 0xa05f000000000f22a1b022981d, 0xa2b2000000000f5b321023181e,
  0xae5100000000107603f025981f, 0xb0a40000000010ae9450261820, 0xb79d0000000011584570279821, 0xbe96000000001201f690291822,
  0xc33c00000000127317502a1823, 0xca3500000000131cc8702b9824] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g475 := certifiedBatch13 [
  0xd12e0000000013c679902d1825, 0xd3810000000013ff09f02d9826, 0xdf20000000001519dbd0301827, 0xe1730000000015526c30309828,
  0xe6190000000015c38cf0319829, 0xe86c0000000015fc1d5032182a, 0xf65e00000000174f7f9035182b, 0x104500000000018a2e1d038182c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g476 := certifiedBatch13 [
  0x108f6000000001914029039182d, 0x10b4900000000194c92f039982e, 0x10fef0000000019bdb3b03a982f, 0x116e8000000001a6764d03c1830] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g473 := certifiedUsing13 0x12980000000001c483011200f (g474 ++ g475 ++ g476) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g478 := certifiedBatch13 [
  0x8c46000000000d3aa9701c981a, 0x9d80000000000ede3f9020181b, 0xa26c000000000f56215021181c, 0xa9ce000000001009f3f022981d,
  0xac44000000001045e4d023181e, 0xb892000000001171993025981f, 0xbb080000000011ad8a10261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g479 := certifiedBatch13 [
  0xc26a0000000012615cb0279821, 0xc9cc0000000013152f50291822, 0xceb800000000138d11102a1823, 0xd61a000000001440e3b02b9824,
  0xdd7c0000000014f4b6502d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g480 := certifiedBatch13 [
  0xdff2000000001530a7302d9826, 0xec4000000000165c5b90301827, 0xeeb60000000016984c70309828, 0xf3a20000000017102e30319829,
  0xf61800000000174c1f1032182a, 0x104dc0000000018b3c45035182b, 0x113a0000000001a1b699038182c, 0x1188c000000001a934b5039182d,
  0x11b02000000001acf3c3039982e, 0x11fee000000001b471df03a982f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g477 := certifiedUsing13 0x13b00000000001df870122010 (g478 ++ g479 ++ g480) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g482 := certifiedBatch13 [
  0x8895000000000ce12c301b1818, 0x8b1c800000000d1ecd501b9819, 0x902b800000000d9a0f901c981a, 0xa1e0000000000f49777020181b,
  0xa6ef000000000fc4b9b021181c, 0xae8580000000107d9d1022981d, 0xb10d0000000010bb3e3023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g483 := certifiedBatch13 [
  0xbdb28000000011ef63d025981f, 0xc03a00000000122d04f0261820, 0xc7d08000000012e5e850279821, 0xcf6700000000139ecbb0291822] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g484 := certifiedBatch13 [
  0xd47600000000141a0df02a1823, 0xdc0c8000000014d2f1502b9824, 0xe3a300000000158bd4b02d1825, 0xe62a8000000015c975d02d9826,
  0xf2d00000000016fd9b70301827] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g485 := certifiedBatch13 [
  0xf55780000000173b3c90309828, 0xfa668000000017b67ed0319829, 0xfcee0000000017f41ff032182a, 0x10c1b000000001965e6b035182b,
  0x11b48000000001ad7ad7038182c, 0x12057000000001b52efb039182d, 0x122de800000001b9090d039982e, 0x127ed800000001c0bd3103a982f,
  0x12f84000000001cc4b6703c1830] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g481 := certifiedUsing13 0x143c0000000001ed09012a011 (g482 ++ g483 ++ g484 ++ g485) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g487 := certifiedBatch13 [
  0x85fc000000000ca2b2f0189815, 0x8b74000000000d2816b0199816, 0x8e30000000000d6ac8901a1817, 0x93a8000000000df02c501b1818,
  0x9664000000000e32de301b9819, 0x9bdc000000000eb841f01c981a, 0xaf0000000000108b1f1020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g488 := certifiedBatch13 [
  0xb47800000000111082d021181c, 0xbcac0000000011d8987022981d, 0xbf6800000000121b4a5023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g489 := certifiedBatch13 [
  0xcd14000000001368c3b025981f, 0xcfd00000000013ab7590261820, 0xd8040000000014738b30279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g490 := certifiedBatch13 [
  0xe03800000000153ba0d0291822, 0xe5b00000000015c104902a1823, 0xede40000000016891a302b9824, 0xf6180000000017512fd02d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g491 := certifiedBatch13 [
  0xf8d4000000001793e1b02d9826, 0x106800000000018e15b10301827, 0x1093c0000000019240cf0309828, 0x10eb40000000019a970b0319829,
  0x111700000000019ec229032182a, 0x121d8000000001b7c4dd035182b, 0x13240000000001d0c791038182c, 0x137b8000000001d91dcd039182d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g486 := certifiedUsing13 0x15e00000000002158f0142012 (g487 ++ g488 ++ g489 ++ g490 ++ g491) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g493 := certifiedBatch13 [
  0x8caf000000000d467b30189815, 0x926d000000000dd29ff0199816, 0x954c000000000e18b2501a1817, 0x9b0a000000000ea4d7101b1818,
  0x9de9000000000eeae9701b9819, 0xa3a7000000000f770e301c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g494 := certifiedBatch13 [
  0xb7c00000000011618ed020181b, 0xbd7e0000000011edb39021181c, 0xc61b0000000012bfeab022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g495 := certifiedBatch13 [
  0xc8fa000000001305fd1023181e, 0xd75500000000146458f025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g496 := certifiedBatch13 [
  0xda340000000014aa6b50261820, 0xe2d100000000157ca270279821, 0xeb6e00000000164ed990291822] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g497 := certifiedBatch13 [
  0xf12c0000000016dafe502a1823, 0xf9c90000000017ad35702b9824, 0x1026600000000187f6c902d1825, 0x105450000000018c57ef02d9826] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g498 := certifiedBatch13 [
  0x113a0000000001a23dad0301827, 0x1167f000000001a69ed30309828, 0x11c3d000000001af611f0319829, 0x11f1c000000001b3c245032182a,
  0x13056000000001ce0929035182b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g492 := certifiedUsing13 0x16f8000000000230930152013 (g493 ++ g494 ++ g495 ++ g496 ++ g497 ++ g498) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g500 := certifiedBatch13 [
  0x96bb800000000e3c2790189815, 0x9ce2800000000ed26dd0199816, 0x9ff6000000000f1d90f01a1817, 0xa61d000000000fb3d7301b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g501 := certifiedBatch13 [
  0xa930800000000ffefa501b9819, 0xaf5780000000109540901c981a, 0xc4e00000000012a3367020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g502 := certifiedBatch13 [
  0xcb070000000013397cb021181c, 0xd44180000000141ae61022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g503 := certifiedBatch13 [
  0xd755000000001466093023181e, 0xe6b68000000015ddb8d025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g504 := certifiedBatch13 [
  0xe9ca000000001628dbf0261820, 0xf30480000000170a4550279821, 0xfc3f0000000017ebaeb0291822] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g505 := certifiedBatch13 [
  0x10266000000001881f4f02a1823, 0x10ba08000000019635e502b9824, 0x114db000000001a44c7b02d1825, 0x117ee800000001a8fead02d9826,
  0x12750000000001c079a70301827, 0x12a63800000001c52bd90309828, 0x1308a800000001ce903d0319829, 0x1339e000000001d3426f032182a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g499 := certifiedUsing13 0x189c00000000025919016a014 (g500 ++ g501 ++ g502 ++ g503 ++ g504 ++ g505) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g507 := certifiedBatch13 [
  0xaad48000000010278050199816, 0xae2e00000000107964701a1817, 0xb4e100000000111d2cb01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g508 := certifiedBatch13 [
  0xb83a80000000116f10d01b9819, 0xbeed800000001212d9101c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g509 := certifiedBatch13 [
  0xd66000000000145015f020181b, 0xdd130000000014f3de3021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g510 := certifiedBatch13 [
  0xe71f8000000015e98a9022981d, 0xea7900000000163b6eb023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g511 := certifiedBatch13 [
  0xfb388000000017d4e35025981f, 0xfe92000000001826c770261820, 0x1089e80000000191c73d0279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g512 := certifiedBatch13 [
  0x112ab000000001a122030291822, 0x1195e000000001ab5e8702a1823, 0x1236a800000001bab94d02b9824, 0x12d77000000001ca141302d1825,
  0x130d0800000001cf325502d9826, 0x14190000000001e8c99f0301827] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g506 := certifiedUsing13 0x1acc00000000028f21018a015 (g507 ++ g508 ++ g509 ++ g510 ++ g511 ++ g512) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g514 := certifiedBatch13 [
  0xb54a0000000011274e301a1817, 0xbc430000000011d1d7701b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g515 := certifiedBatch13 [
  0xbfbf8000000012271c101b9819, 0xc6b88000000012d1a5501c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g516 := certifiedBatch13 [
  0xdf2000000000152685b020181b, 0xe6190000000015d10ef021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g517 := certifiedBatch13 [
  0xf08e8000000016d0dcd022981d, 0xf40b000000001726217023181e, 0x105798000000018d0789025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g518 := certifiedBatch13 [
  0x108f6000000001925bd30261820, 0x1136b800000001a258b10279821, 0x11de1000000001b2558f0291822, 0x124da000000001bcfe2302a1823,
  0x12f4f800000001ccfb0102b9824, 0x139c5000000001dcf7df02d1825, 0x13d41800000001e24c2902d9826] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g513 := certifiedUsing13 0x1be40000000002aa25019a016 (g514 ++ g515 ++ g516 ++ g517 ++ g518) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g520 := certifiedBatch13 [
  0xbff400000000122c2cd01b1818, 0xc38200000000128321b01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g521 := certifiedBatch13 [
  0xca9e0000000013310b701c981a, 0xe380000000001591bd9020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g522 := certifiedBatch13 [
  0xea9c00000000163fa75021181c, 0xf54600000000174485f022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g523 := certifiedBatch13 [
  0xf8d400000000179b7ad023181e, 0x10a9a00000000194e433025981f, 0x10e280000000019a53810261820, 0x118d2000000001aaa16b0279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g524 := certifiedBatch13 [
  0x1237c000000001baef550291822, 0x12a98000000001c5cdf102a1823, 0x13542000000001d61bdb02b9824, 0x13fec000000001e669c502d1825,
  0x1437a000000001ebd91302d9826] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g519 := certifiedUsing13 0x1c700000000002b7a701a2017 (g520 ++ g521 ++ g522 ++ g523 ++ g524) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g526 := certifiedBatch13 [
  0xcb0700000000133b2cf01b9819, 0xd2690000000013efd7b01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g527 := certifiedBatch13 [
  0xec400000000016682d5020181b, 0xf3a200000000171cd81021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g528 := certifiedBatch13 [
  0xfeb500000000182bd83022981d, 0x102660000000018862d9023181e, 0x114db000000001a49d87025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g529 := certifiedBatch13 [
  0x1188c000000001aa42dd0261820, 0x1239f000000001bb32df0279821, 0x12eb2000000001cc22e10291822, 0x13614000000001d76d8d02a1823,
  0x14127000000001e85d8f02b9824, 0x14c3a000000001f94d9102d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g525 := certifiedUsing13 0x1d880000000002d2ab01b2018 (g526 ++ g527 ++ g528 ++ g529) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g531 := certifiedBatch13 [
  0xd64e80000000144f3dd01c981a, 0xf0a00000000016d3653020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g532 := certifiedBatch13 [
  0xf82500000000178b707021181c, 0x1036c80000000189f815022981d, 0x1072f0000000018fb86f023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g533 := certifiedBatch13 [
  0x119fb800000001ac7a31025981f, 0x11dbe000000001b23a8b0261820, 0x12905800000001c37b990279821, 0x1344d000000001d4bca70291822,
  0x13bd2000000001e03d5b02a1823, 0x14719800000001f17e6902b9824, 0x1526100000000202bf7702d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g530 := certifiedUsing13 0x1e140000000002e02d01ba019 (g531 ++ g532 ++ g533) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g535 := certifiedBatch13 [
  0xf9600000000017a9d4f020181b, 0x1012b000000001868a13021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g536 := certifiedBatch13 [
  0x10cdb800000001986d39022981d, 0x110c10000000019e639b023181e, 0x1243c800000001bc3385025981f, 0x12822000000001c229e70261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g537 := certifiedBatch13 [
  0x133d2800000001d40d0d0279821, 0x13f83000000001e5f0330291822, 0x1474e000000001f1dcf702a1823, 0x152fe80000000203c01d02b9824] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g534 := certifiedUsing13 0x1f2c0000000002fb3101ca01a (g535 ++ g536 ++ g537) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g539 := certifiedBatch13 [
  0x120c0000000001b6ecbd021181c, 0x12de0000000001cb0737022981d, 0x13240000000001d1bab5023181e, 0x14820000000001f33c2b025981f,
  0x14c80000000001f9efa90261820, 0x159a00000000020e0a230279821, 0x166c000000000222249d0291822, 0x16f800000000022f8b9902a1823] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g538 := certifiedUsing13 0x2300000000000359bf020201b (g539) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g540 := certifiedBatch13 [
  0xd2000000000013d6f00c200b, 0xec4000000000165f500da00c, 0x106800000000018e7b00f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g541 := certifiedBatch13 [
  0x10f400000000019bfd00fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g542 := certifiedBatch13 [
  0x2418000000000374c3021201c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g543 := certifiedBatch13 [
  0x25bc00000000039d49022a01d, 0x26480000000003aacb023201e, 0x29040000000003ee55025a01f, 0x29900000000003fbd70262020] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g472 := certifiedUsing13 0x46000000000006c10052804 ([g473, g477, g481, g486, g492, g499, g506, g513, g519, g525, g530, g534, g538] ++ g540 ++ g541 ++ g542 ++ g543) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g546 := certifiedBatch13 [
  0x6e40000000000a64b4b020181b, 0x71b2000000000ab881f021181c, 0x76dd000000000b3635d022981d, 0x7896000000000b601c7023181e,
  0x8133000000000c319d9025981f, 0x82ec000000000c5b8430261820, 0x8817000000000cd93810279821, 0x8d42000000000d56ebf0291822] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g547 := certifiedBatch13 [
  0x90b4000000000daab9302a1823, 0x95df000000000e286d102b9824, 0x9b0a000000000ea620f02d1825, 0x9cc3000000000ed007902d9826] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g548 := certifiedBatch13 [
  0xa560000000000fa188b0301827, 0xa719000000000fcb6f50309828, 0xaa8b00000000101f3c90319829, 0xac44000000001049233032182a,
  0xb69a0000000011448af035182b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g549 := certifiedBatch13 [
  0xc0f000000000123ff2b038182c, 0xc462000000001293bff039182d, 0xc61b0000000012bda69039982e, 0xc98d00000000131173d03a982f,
  0xceb800000000138f27b03c1830, 0xd0710000000013b90e503c9831, 0xd90e00000000148a8f703f1832, 0xde390000000015084350409833] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g545 := certifiedUsing13 0xdc800000000014f3500aa009 (g546 ++ g547 ++ g548 ++ g549) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g551 := certifiedBatch13 [
  0x617400000000092f0c501b1818, 0x634200000000095afe301b9819, 0x66de0000000009b2e1f01c981a, 0x7380000000000ae67f1020181b,
  0x771c000000000b3e62d021181c, 0x7c86000000000bc2387022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g552 := certifiedBatch13 [
  0x7e54000000000bee2a5023181e, 0x875a000000000cc9e3b025981f, 0x8928000000000cf5d590261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g553 := certifiedBatch13 [
  0x8e92000000000d79ab30279821, 0x93fc000000000dfd80d0291822] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g554 := certifiedBatch13 [
  0x9798000000000e5564902a1823, 0x9d02000000000ed93a302b9824, 0xa26c000000000f5d0fd02d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g555 := certifiedBatch13 [
  0xa43a000000000f8901b02d9826, 0xad40000000001064bb10301827, 0xaf0e000000001090acf0309828] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g556 := certifiedBatch13 [
  0xb2aa0000000010e890b0319829, 0xb478000000001114829032182a, 0xbf4c00000000121c2dd035182b, 0xca20000000001323d91038182c,
  0xcdbc00000000137bbcd039182d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g557 := certifiedBatch13 [
  0xcf8a0000000013a7aeb039982e, 0xd3260000000013ff92703a982f, 0xd89000000000148368103c1830, 0xda5e0000000014af59f03c9831,
  0xe36400000000158b13503f1832] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g550 := certifiedUsing13 0xe7000000000015f8f00b200a (g551 ++ g552 ++ g553 ++ g554 ++ g555 ++ g556 ++ g557) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g559 := certifiedBatch13 [
  0x589800000000085974b0169814, 0x60780000000009199630189815, 0x6468000000000979a6f0199816, 0x66600000000009a9af501a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g560 := certifiedBatch13 [
  0x6a50000000000a09c0101b1818, 0x6c48000000000a39c8701b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g561 := certifiedBatch13 [
  0x7038000000000a99d9301c981a, 0x7e00000000000bea13d020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g562 := certifiedBatch13 [
  0x81f0000000000c4a249021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g563 := certifiedBatch13 [
  0x87d8000000000cda3db022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g564 := certifiedBatch13 [
  0x89d0000000000d0a461023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g565 := certifiedBatch13 [
  0x93a8000000000dfa6ff025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g566 := certifiedBatch13 [
  0x95a0000000000e2a7850261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g567 := certifiedBatch13 [
  0x9b88000000000eba9170279821, 0xa170000000000f4aaa90291822] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g568 := certifiedBatch13 [
  0xa560000000000faabb502a1823, 0xab4800000000103ad4702b9824, 0xb1300000000010caed902d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g569 := certifiedBatch13 [
  0xb3280000000010faf5f02d9826, 0xbd000000000011eb1fd0301827, 0xbef800000000121b2830309828, 0xc2e800000000127b38f0319829,
  0xc4e00000000012ab415032182a, 0xd0b00000000013cb739035182b, 0xdc800000000014eba5d038182c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g558 := certifiedUsing13 0xfc00000000001804300c200b (g559 ++ g560 ++ g561 ++ g562 ++ g563 ++ g564 ++ g565 ++ g566 ++ g567 ++ g568 ++ g569) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g571 := certifiedBatch13 [
  0x4fbc000000000782d770121810, 0x51f30000000007b90190129811, 0x589800000000085b7ff0141812, 0x5d060000000008c7d430151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g572 := certifiedBatch13 [
  0x63ab00000000096a5290169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g573 := certifiedBatch13 [
  0x6c87000000000a42fb10189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g574 := certifiedBatch13 [
  0x70f5000000000aaf4f50199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g575 := certifiedBatch13 [
  0x732c000000000ae579701a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g576 := certifiedBatch13 [
  0x779a000000000b51cdb01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g577 := certifiedBatch13 [
  0x79d1000000000b87f7d01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g578 := certifiedBatch13 [
  0x7e3f000000000bf44c101c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g579 := certifiedBatch13 [
  0x8dc0000000000d6f72f020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g580 := certifiedBatch13 [
  0x922e000000000ddbc73021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g581 := certifiedBatch13 [
  0x98d3000000000e7e459022981d, 0x9b0a000000000eb46fb023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g582 := certifiedBatch13 [
  0xa61d000000000fc3425025981f, 0xa854000000000ff96c70261820, 0xaef900000000109bead0279821, 0xb59e00000000113e6930291822] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g583 := certifiedBatch13 [
  0xba0c0000000011aabd702a1823, 0xc0b100000000124d3bd02b9824, 0xc7560000000012efba302d1825, 0xc98d000000001325e4502d9826,
  0xd4a0000000001434b6f0301827] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g570 := certifiedUsing13 0x11b80000000001b15100da00c (g571 ++ g572 ++ g573 ++ g574 ++ g575 ++ g576 ++ g577 ++ g578 ++ g579 ++ g580 ++ g581 ++ g582 ++ g583) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g585 := certifiedBatch13 [
  0x53ac0000000007e3edd011180f, 0x589800000000085c8590121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g586 := certifiedBatch13 [
  0x5b0e000000000898d170129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g587 := certifiedBatch13 [
  0x627000000000094db510141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g588 := certifiedBatch13 [
  0x675c0000000009c64cd0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g589 := certifiedBatch13 [
  0x6ebe000000000a7b3070169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g590 := certifiedBatch13 [
  0x7896000000000b6c5ff0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g591 := certifiedBatch13 [
  0x7d82000000000be4f7b0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g592 := certifiedBatch13 [
  0x7ff8000000000c2143901a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g593 := certifiedBatch13 [
  0x84e4000000000c99db501b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g594 := certifiedBatch13 [
  0x875a000000000cd627301b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g595 := certifiedBatch13 [
  0x8c46000000000d4ebef01c981a, 0x9d80000000000ef4d21020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g596 := certifiedBatch13 [
  0xa26c000000000f6d69d021181c, 0xa9ce0000000010224d7022981d, 0xac4400000000105e995023181e, 0xb89200000000118c14b025981f,
  0xbb080000000011c86090261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g597 := certifiedBatch13 [
  0xc26a00000000127d4430279821, 0xc9cc00000000133227d0291822, 0xceb80000000013aabf902a1823] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g584 := certifiedUsing13 0x13b00000000001e25f00f200d (g585 ++ g586 ++ g587 ++ g588 ++ g589 ++ g590 ++ g591 ++ g592 ++ g593 ++ g594 ++ g595 ++ g596 ++ g597) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g599 := certifiedBatch13 [
  0x567600000000082866b011180f, 0x5b8c0000000008a514f0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g600 := certifiedBatch13 [
  0x5e170000000008e36c10129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g601 := certifiedBatch13 [
  0x65b800000000099e7170141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g602 := certifiedBatch13 [
  0x6ace000000000a1b1fb0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g603 := certifiedBatch13 [
  0x726f000000000ad62510169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g604 := certifiedBatch13 [
  0x7c9b000000000bcf8190189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g605 := certifiedBatch13 [
  0x81b1000000000c4c2fd0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g606 := certifiedBatch13 [
  0x843c000000000c8a86f01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g607 := certifiedBatch13 [
  0x8952000000000d0735301b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g608 := certifiedBatch13 [
  0x8bdd000000000d458c501b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g609 := certifiedBatch13 [
  0x90f3000000000dc23a901c981a, 0xa2c0000000000f769c7020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g610 := certifiedBatch13 [
  0xa7d6000000000ff34ab021181c, 0xaf770000000010ae501022981d, 0xb2020000000010eca73023181e, 0xbeb90000000012245ad025981f,
  0xc144000000001262b1f0261820, 0xc8e500000000131db750279821, 0xd0860000000013d8bcb0291822, 0xd59c0000000014556af02a1823] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g598 := certifiedUsing13 0x14580000000001f2b900fa00e (g599 ++ g600 ++ g601 ++ g602 ++ g603 ++ g604 ++ g605 ++ g606 ++ g607 ++ g608 ++ g609 ++ g610) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g612 := certifiedBatch13 [
  0x646800000000097ec310121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g613 := certifiedBatch13 [
  0x67320000000009c33bf0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g614 := certifiedBatch13 [
  0x6f90000000000a90a690141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g615 := certifiedBatch13 [
  0x7524000000000b199850151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g616 := certifiedBatch13 [
  0x7d82000000000be702f0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g617 := certifiedBatch13 [
  0x88aa000000000cf8e670189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g618 := certifiedBatch13 [
  0x8e3e000000000d81d830199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g619 := certifiedBatch13 [
  0x9108000000000dc651101a1817, 0x969c000000000e4f42d01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g620 := certifiedBatch13 [
  0x9966000000000e93bbb01b9819, 0x9efa000000000f1cad701c981a, 0xb2800000000010fbfb9020181b, 0xb814000000001184ed5021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g621 := certifiedBatch13 [
  0xc07200000000125257f022981d, 0xc33c000000001296d0d023181e, 0xd12e0000000013ed2d3025981f, 0xd3f8000000001431a610261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g611 := certifiedUsing13 0x1650000000000223c7011200f (g612 ++ g613 ++ g614 ++ g615 ++ g616 ++ g617 ++ g618 ++ g619 ++ g620 ++ g621) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g623 := certifiedBatch13 [
  0x6d44000000000a587130129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g624 := certifiedBatch13 [
  0x7620000000000b321f50141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g625 := certifiedBatch13 [
  0x7c08000000000bc33e10151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g626 := certifiedBatch13 [
  0x84e4000000000c9cec30169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g627 := certifiedBatch13 [
  0x90b4000000000dbf29b0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g628 := certifiedBatch13 [
  0x969c000000000e504870199816, 0x9990000000000e98d7d01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g629 := certifiedBatch13 [
  0x9f78000000000f29f6901b1818, 0xa26c000000000f7285f01b9819, 0xa854000000001003a4b01c981a, 0xbd000000000011ff905020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g630 := certifiedBatch13 [
  0xc2e8000000001290af1021181c, 0xcbc400000000136a5d3022981d, 0xceb80000000013b2ec9023181e, 0xdd7c00000000151db97025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g622 := certifiedUsing13 0x17a00000000002447b0122010 (g623 ++ g624 ++ g625 ++ g626 ++ g627 ++ g628 ++ g629 ++ g630) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g632 := certifiedBatch13 [
  0x7968000000000b82dbb0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g633 := certifiedBatch13 [
  0x7f7a000000000c1810f0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g634 := certifiedBatch13 [
  0x8895000000000cf7e0d0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g635 := certifiedBatch13 [
  0x94b9000000000e224b50189815, 0x9acb000000000eb78090199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g636 := certifiedBatch13 [
  0x9dd4000000000f021b301a1817, 0xa3e6000000000f9750701b1818, 0xa6ef000000000fe1eb101b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g637 := certifiedBatch13 [
  0xad0100000000107720501c981a, 0xc2400000000012815ab020181b, 0xc8520000000013168ff021181c, 0xd16d0000000013f65fd022981d,
  0xd476000000001440fa7023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g631 := certifiedUsing13 0x1848000000000254d5012a011 (g632 ++ g633 ++ g634 ++ g635 ++ g636 ++ g637) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g639 := certifiedBatch13 [
  0x89d0000000000d168990151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g640 := certifiedBatch13 [
  0x93a8000000000e08beb0169814, 0xa0c8000000000f4bb030189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g641 := certifiedBatch13 [
  0xa758000000000fed28f0199816, 0xaaa000000000103de5501a1817, 0xb1300000000010df5e101b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g642 := certifiedBatch13 [
  0xb4780000000011301a701b9819, 0xbb080000000011d193301c981a, 0xd200000000001406b9d020181b, 0xd8900000000014a8329021181c,
  0xe26800000000159a67b022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g638 := certifiedUsing13 0x1a40000000000285e30142012 (g639 ++ g640 ++ g641 ++ g642) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g644 := certifiedBatch13 [
  0x9b0a000000000ebea7f0169814, 0xa8d2000000001011f370189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g645 := certifiedBatch13 [
  0xafb60000000010bb9930199816, 0xb3280000000011106c101a1817, 0xba0c0000000011ba11d01b1818, 0xbd7e00000000120ee4b01b9819,
  0xc4620000000012b88a701c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g646 := certifiedBatch13 [
  0xdc8000000000150a4e9020181b, 0xe3640000000015b3f45021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g643 := certifiedUsing13 0x1b900000000002a6970152013 (g644 ++ g645 ++ g646) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g648 := certifiedBatch13 [
  0xb4e100000000113b5850189815, 0xbc430000000011f14190199816, 0xbff400000000124c36301a1817, 0xc7560000000013021f701b1818,
  0xcb0700000000135d14101b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g649 := certifiedBatch13 [
  0xd269000000001412fd501c981a, 0xec4000000000168fadb020181b, 0xf3a200000000174596f021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g647 := certifiedUsing13 0x1d880000000002d7a5016a014 (g648 ++ g649) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g650 := certifiedBatch13 [
  0xc7800000000012e81009a008] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g651 := certifiedBatch13 [
  0x20280000000003190d018a015, 0x2178000000000339c1019a016] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g652 := certifiedBatch13 [
  0x222000000000034a1b01a2017, 0x237000000000036acf01b2018, 0x241800000000037b2901ba019] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g544 := certifiedUsing13 0x540000000000082d0062805 ([g545, g550, g558, g570, g584, g598, g611, g622, g631, g638, g643, g647] ++ g650 ++ g651 ++ g652) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g655 := certifiedBatch13 [
  0x589800000000085919b01b1818, 0x5a3c0000000008810bd01b9819, 0x5d840000000008d0f0101c981a, 0x69000000000009e88ef020181b,
  0x6c48000000000a38733021181c, 0x7134000000000ab0499022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g656 := certifiedBatch13 [
  0x72d8000000000ad83bb023181e, 0x7b0c000000000b9ff65025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g657 := certifiedBatch13 [
  0x7cb0000000000bc7e870261820, 0x819c000000000c3fbed0279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g658 := certifiedBatch13 [
  0x8688000000000cb79530291822, 0x89d0000000000d0779702a1823] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g659 := certifiedBatch13 [
  0x8ebc000000000d7f4fd02b9824, 0x93a8000000000df726302d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g660 := certifiedBatch13 [
  0x954c000000000e1f18502d9826, 0x9d80000000000ee6d2f0301827] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g661 := certifiedBatch13 [
  0x9f24000000000f0ec510309828, 0xa26c000000000f5ea950319829, 0xa410000000000f869b7032182a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g662 := certifiedBatch13 [
  0xade8000000001076483035182b, 0xb7c0000000001165f4f038182c, 0xbb080000000011b5d93039182d, 0xbcac0000000011ddcb5039982e,
  0xbff400000000122daf903a982f, 0xc4e00000000012a585f03c1830, 0xc6840000000012cd78103c9831, 0xceb800000000139532b03f1832] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g654 := certifiedUsing13 0xd2000000000013f910082007 (g655 ++ g656 ++ g657 ++ g658 ++ g659 ++ g660 ++ g661 ++ g662) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g664 := certifiedBatch13 [
  0x423d80000000063d301011180f, 0x462300000000069c8ad0121810, 0x4815c000000006cc3830129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g665 := certifiedBatch13 [
  0x4dee00000000075b4050141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g666 := certifiedBatch13 [
  0x51d38000000007ba9b10151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g667 := certifiedBatch13 [
  0x57abc00000000849a330169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g668 := certifiedBatch13 [
  0x5f76c0000000090858b0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g669 := certifiedBatch13 [
  0x635c400000000967b370199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g670 := certifiedBatch13 [
  0x654f00000000099760d01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g671 := certifiedBatch13 [
  0x69348000000009f6bb901b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g672 := certifiedBatch13 [
  0x6b27400000000a2668f01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g673 := certifiedBatch13 [
  0x6f0cc00000000a85c3b01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g674 := certifiedBatch13 [
  0x7cb0000000000bd3815020181b, 0x8095800000000c32dc1021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g675 := certifiedBatch13 [
  0x866dc00000000cc1e43022981d, 0x8860800000000cf1919023181e, 0x921e400000000ddff47025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g676 := certifiedBatch13 [
  0x9411000000000e0fa1d0261820, 0x99e9400000000e9ea9f0279821, 0x9fc1800000000f2db210291822, 0xa3a7000000000f8d0cd02a1823,
  0xa97f40000000101c14f02b9824, 0xaf578000000010ab1d102d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g663 := certifiedUsing13 0xf9600000000017d6b009a008 (g664 ++ g665 ++ g666 ++ g667 ++ g668 ++ g669 ++ g670 ++ g671 ++ g672 ++ g673 ++ g674 ++ g675 ++ g676) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g678 := certifiedBatch13 [
  0x409980000000061687d00f180d, 0x42c0c0000000064b5cb00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g679 := certifiedBatch13 [
  0x49368000000006e9db5011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g680 := certifiedBatch13 [
  0x4d850000000007538510121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g681 := certifiedBatch13 [
  0x4fac40000000078859f0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g682 := certifiedBatch13 [
  0x5622000000000826d890141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g683 := certifiedBatch13 [
  0x5a708000000008908250151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g684 := certifiedBatch13 [
  0x60e640000000092f00f0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g685 := certifiedBatch13 [
  0x6983400000000a025470189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g686 := certifiedBatch13 [
  0x6dd1c00000000a6bfe30199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g687 := certifiedBatch13 [
  0x6ff9000000000aa0d3101a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g688 := certifiedBatch13 [
  0x7447800000000b0a7cd01b1818, 0x766ec00000000b3f51b01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g689 := certifiedBatch13 [
  0x7abd400000000ba8fb701c981a, 0x89d0000000000d1acd9020181b, 0x8e1e800000000d84775021181c, 0x9494400000000e22f5f022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g690 := certifiedBatch13 [
  0x96bb800000000e57cad023181e, 0xa17fc00000000f5ff33025981f, 0xa3a7000000000f94c810261820, 0xaa1cc0000000103346b0279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g677 := certifiedUsing13 0x113a0000000001a6a700aa009 (g678 ++ g679 ++ g680 ++ g681 ++ g682 ++ g683 ++ g684 ++ g685 ++ g686 ++ g687 ++ g688 ++ g689 ++ g690) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g692 := certifiedBatch13 [
  0x3ce88000000005bc54900d980c, 0x43ad0000000006628e700f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g693 := certifiedBatch13 [
  0x45ee800000000699f7100f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g694 := certifiedBatch13 [
  0x4cb300000000074030f011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g695 := certifiedBatch13 [
  0x51360000000007af0230121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g696 := certifiedBatch13 [
  0x53778000000007e66ad0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g697 := certifiedBatch13 [
  0x5a3c00000000088ca4b0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g698 := certifiedBatch13 [
  0x5ebf0000000008fb75f0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g699 := certifiedBatch13 [
  0x65838000000009a1afd0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g700 := certifiedBatch13 [
  0x6e89800000000a7f5250189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g701 := certifiedBatch13 [
  0x730c800000000aee2390199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g702 := certifiedBatch13 [
  0x754e000000000b258c301a1817, 0x79d1000000000b945d701b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g703 := certifiedBatch13 [
  0x7c12800000000bcbc6101b9819, 0x8095800000000c3a97501c981a, 0x9060000000000dbe73b020181b, 0x94e3000000000e2d44f021181c,
  0x9ba7800000000ed37ed022981d, 0x9de9000000000f0ae77023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g704 := certifiedBatch13 [
  0xa93080000000101ff29025981f, 0xab720000000010575b30261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g691 := certifiedUsing13 0x120c0000000001bb4500b200a (g692 ++ g693 ++ g694 ++ g695 ++ g696 ++ g697 ++ g698 ++ g699 ++ g700 ++ g701 ++ g702 ++ g703 ++ g704) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g706 := certifiedBatch13 [
  0x4272000000000644eb500d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g707 := certifiedBatch13 [
  0x49d40000000006fa9bb00f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g708 := certifiedBatch13 [
  0x4c4a0000000007372bd00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g709 := certifiedBatch13 [
  0x53ac0000000007ecdc3011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g710 := certifiedBatch13 [
  0x5898000000000865fc70121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g711 := certifiedBatch13 [
  0x5b0e0000000008a28c90129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g712 := certifiedBatch13 [
  0x62700000000009583cf0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g713 := certifiedBatch13 [
  0x675c0000000009d15d30151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g714 := certifiedBatch13 [
  0x6ebe000000000a870d90169814, 0x7896000000000b794e10189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g715 := certifiedBatch13 [
  0x7d82000000000bf26e50199816, 0x7ff8000000000c2efe701a1817, 0x84e4000000000ca81eb01b1818, 0x875a000000000ce4aed01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g716 := certifiedBatch13 [
  0x8c46000000000d5dcf101c981a, 0x9d80000000000f05bff020181b, 0xa26c000000000f7ee03021181c, 0xa9ce000000001034909022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g705 := certifiedUsing13 0x13b00000000001e48100c200b (g706 ++ g707 ++ g708 ++ g709 ++ g710 ++ g711 ++ g712 ++ g713 ++ g714 ++ g715 ++ g716) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g718 := certifiedBatch13 [
  0x530e8000000007deaf900f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g719 := certifiedBatch13 [
  0x55d3400000000822faf00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g720 := certifiedBatch13 [
  0x5e218000000008efdd1011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g721 := certifiedBatch13 [
  0x63ab00000000097873d0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g722 := certifiedBatch13 [
  0x666fc000000009bcbf30129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g723 := certifiedBatch13 [
  0x6ebe000000000a89a150141812, 0x7447800000000b123810151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g724 := certifiedBatch13 [
  0x7c95c00000000bdf1a30169814, 0x87a8c00000000cf047b0189815, 0x8d32400000000d78de70199816, 0x8ff7000000000dbd29d01a1817,
  0x9580800000000e45c0901b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g725 := certifiedBatch13 [
  0x9845400000000e8a0bf01b9819, 0x9dcec00000000f12a2b01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g717 := certifiedUsing13 0x16260000000002225b00da00c (g718 ++ g719 ++ g720 ++ g721 ++ g722 ++ g723 ++ g724 ++ g725) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g727 := certifiedBatch13 [
  0x5f5c80000000090eca100f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g728 := certifiedBatch13 [
  0x68970000000009f2ddf011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g729 := certifiedBatch13 [
  0x6ebe000000000a8aeb30121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g730 := certifiedBatch13 [
  0x71d1800000000ad6f1d0129811, 0x7b0c000000000bbb05b0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g731 := certifiedBatch13 [
  0x8133000000000c5312f0151813, 0x8a6d800000000d3726d0169814, 0x96bb800000000e674150189815, 0x9ce2800000000eff4e90199816,
  0x9ff6000000000f4b55301a1817, 0xa61d000000000fe362701b1818, 0xa93080000000102f69101b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g726 := certifiedUsing13 0x189c0000000002603500f200d (g727 ++ g728 ++ g729 ++ g730 ++ g731) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g733 := certifiedBatch13 [
  0x6c13800000000a49339011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g734 := certifiedBatch13 [
  0x726f000000000ae66850121810, 0x759cc00000000b3502b0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g735 := certifiedBatch13 [
  0x7f26000000000c20d1d0141812, 0x8581800000000cbe0690151813, 0x8f0ac00000000da9d5b0169814, 0x9bc1c00000000ee43f30189815,
  0xa21d400000000f8173f0199816, 0xa54b000000000fd00e501a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g736 := certifiedBatch13 [
  0xaba680000000106d43101b1818, 0xaed44000000010bbdd701b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g732 := certifiedUsing13 0x196e000000000274d300fa00e (g733 ++ g734 ++ g735 ++ g736) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g738 := certifiedBatch13 [
  0x7d82000000000bf8dfb0121810, 0x80fe800000000c4f3550129811, 0x8b74000000000d523630141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g739 := certifiedBatch13 [
  0x926d000000000dfee170151813, 0x9ce2800000000f01e250169814, 0xaad480000000105b38d0189815, 0xb1cd800000001107e410199816,
  0xb54a00000000115e39b01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g737 := certifiedUsing13 0x1be40000000002b2ad011200f (g738 ++ g739) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g740 := certifiedBatch13 [
  0x1d880000000002dbe90122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g741 := certifiedBatch13 [
  0x1e5a0000000002f087012a011, 0x20d000000000032e610142012, 0x22740000000003579d0152013, 0x24ea00000000039577016a014] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g653 := certifiedUsing13 0x6900000000000a4f007a806 ([g654, g663, g677, g691, g705, g717, g726, g732, g737] ++ g740 ++ g741) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g744 := certifiedBatch13 [
  0x3e580000000005df7a300f180d, 0x406c00000000061271500f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g745 := certifiedBatch13 [
  0x46a80000000006ab56b011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g746 := certifiedBatch13 [
  0x4ad000000000071144f0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g747 := certifiedBatch13 [
  0x4ce40000000007443c10129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g748 := certifiedBatch13 [
  0x53200000000007dd2170141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g749 := certifiedBatch13 [
  0x57480000000008430fb0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g750 := certifiedBatch13 [
  0x5d840000000008dbf510169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g751 := certifiedBatch13 [
  0x65d40000000009a7d190189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g752 := certifiedBatch13 [
  0x69fc000000000a0dbfd0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g753 := certifiedBatch13 [
  0x6c10000000000a40b6f01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g754 := certifiedBatch13 [
  0x7038000000000aa6a5301b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g755 := certifiedBatch13 [
  0x724c000000000ad99c501b9819, 0x7674000000000b3f8a901c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g756 := certifiedBatch13 [
  0x8500000000000ca44c7020181b, 0x8928000000000d0a3ab021181c, 0x8f64000000000da3201022981d, 0x9178000000000dd6173023181e,
  0x9bdc000000000ed4ead025981f, 0x9df0000000000f07e1f0261820, 0xa42c000000000fa0c750279821, 0xaa68000000001039acb0291822] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g743 := certifiedUsing13 0x10a0000000000197b9009a008 (g744 ++ g745 ++ g746 ++ g747 ++ g748 ++ g749 ++ g750 ++ g751 ++ g752 ++ g753 ++ g754 ++ g755 ++ g756) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g758 := certifiedBatch13 [
  0x3e040000000005d897100d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g759 := certifiedBatch13 [
  0x44e800000000068203f00f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g760 := certifiedBatch13 [
  0x47340000000006ba7d900f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g761 := certifiedBatch13 [
  0x4e18000000000763ea7011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g762 := certifiedBatch13 [
  0x52b00000000007d4ddb0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g763 := certifiedBatch13 [
  0x54fc00000000080d5750129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g764 := certifiedBatch13 [
  0x5be00000000008b6c430141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g765 := certifiedBatch13 [
  0x6078000000000927b770151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g766 := certifiedBatch13 [
  0x675c0000000009d12450169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g767 := certifiedBatch13 [
  0x708c000000000ab30ad0189815, 0x7524000000000b23fe10199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g768 := certifiedBatch13 [
  0x7770000000000b5c77b01a1817, 0x7c08000000000bcd6af01b1818, 0x7e54000000000c05e4901b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g769 := certifiedBatch13 [
  0x82ec000000000c76d7d01c981a, 0x9300000000000e022b3020181b, 0x9798000000000e731e7021181c, 0x9e7c000000000f1c8b5022981d,
  0xa0c8000000000f5504f023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g757 := certifiedUsing13 0x12600000000001c3cd00aa009 (g758 ++ g759 ++ g760 ++ g761 ++ g762 ++ g763 ++ g764 ++ g765 ++ g766 ++ g767 ++ g768 ++ g769) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g772 := certifiedBatch13 [
  0x2c8da0000000042f93a790279021, 0x2e3ec00000000458875c70291022, 0x2f5f800000000473d47fb02a1023, 0x3110a0000000049cc834902b9024,
  0x32c1c000000004c5bbe9702d1025, 0x33522000000004d3627b102d9026, 0x3624000000000517a35330301027, 0x36b460000000052549e4d0309028,
  0x37d5200000000540970810319029, 0x386580000000054e3d99b032102a, 0x3bc7c000000005a025037035102b, 0x3f2a0000000005f20c6d3038102c,
  0x404ac0000000060d59907039102d, 0x40db20000000061b00221039902e, 0x41fbe000000006364d45503a902f, 0x43ad00000000065f40fa303c1030,
  0x443d60000000066ce78bd03c9031, 0x470f4000000006b12863f03f1032, 0x48c06000000006da1c18d0409033, 0x4a718000000007030fcdb0421034,
  0x4c22a0000000072c038290439035, 0x4cb3000000000739aa1430441036, 0x4e642000000007629dc910459037, 0x4f84e0000000077deaec50469038] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g771 := certifiedUsing13 0x48300000000006d348d00f180d (g772) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g773 := certifiedBatch13 [
  0x39c000000000056fe7900c180b, 0x40f800000000062198300d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g774 := certifiedBatch13 [
  0x4a9800000000070e83b00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g775 := certifiedBatch13 [
  0x51d00000000007c0345011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g776 := certifiedBatch13 [
  0x56a0000000000836aa10121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g777 := certifiedBatch13 [
  0x5908000000000871e4f0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g778 := certifiedBatch13 [
  0x60400000000009239590141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g779 := certifiedBatch13 [
  0x651000000000099a0b50151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g780 := certifiedBatch13 [
  0x6c48000000000a4bbbf0169814, 0x75e8000000000b38a770189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g781 := certifiedBatch13 [
  0x7ab8000000000baf1d30199816, 0x7d20000000000bea58101a1817, 0x81f0000000000c60cdd01b1818, 0x8458000000000c9c08b01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g782 := certifiedBatch13 [
  0x8928000000000d127e701c981a, 0x9a00000000000eb11a9020181b, 0x9ed0000000000f27905021181c, 0xa608000000000fd940f022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g770 := certifiedUsing13 0x13400000000001d9d700b200a ([g771] ++ g773 ++ g774 ++ g775 ++ g776 ++ g777 ++ g778 ++ g779 ++ g780 ++ g781 ++ g782) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g785 := certifiedBatch13 [
  0x29874000000003e688e33025901f, 0x2a150000000003f3f01810261020, 0x2bbe40000000041c25b6b0279021, 0x2d678000000004445b5550291022,
  0x2e8300000000045f29bf102a1023, 0x302c4000000004875f5db02b9024, 0x31d58000000004af94fc502d1025, 0x32634000000004bcfc31302d9026,
  0x3528000000000500003990301027, 0x35b5c0000000050d676e70309028, 0x36d140000000052835d830319029, 0x375f0000000005359d0d1032102a,
  0x3ab1800000000586084a5035102b, 0x3e040000000005d673879038102c, 0x3f1f8000000005f141f15039102d, 0x3fad4000000005fea9263039902e,
  0x40c8c00000000619778ff03a902f, 0x4272000000000641ad2e903c1030, 0x42ffc0000000064f1463703c9031, 0x45c4800000000692186bd03f1032,
  0x476dc000000006ba4e0a70409033, 0x49170000000006e283a910421034, 0x4ac040000000070ab947b0439035, 0x4b4e000000000718207c90441036,
  0x4cf7400000000740561b30459037, 0x4e12c0000000075b2484f0469038] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g784 := certifiedUsing13 0x46e00000000006b39a700d980c (g785) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g786 := certifiedBatch13 [
  0x4ec0000000000775d2900f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g787 := certifiedBatch13 [
  0x51600000000007b68ff00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g788 := certifiedBatch13 [
  0x5940000000000878c81011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g789 := certifiedBatch13 [
  0x5e800000000008fa42d0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g790 := certifiedBatch13 [
  0x612000000000093b0030129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g791 := certifiedBatch13 [
  0x69000000000009fd3850141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g792 := certifiedBatch13 [
  0x6e40000000000a7eb310151813, 0x7620000000000b40eb30169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g793 := certifiedBatch13 [
  0x80a0000000000c43e0b0189815, 0x85e0000000000cc55b70199816, 0x8880000000000d0618d01a1817, 0x8dc0000000000d8793901b1818,
  0x9060000000000dc850f01b9819, 0x95a0000000000e49cbb01c981a, 0xa80000000000100ef95020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g783 := certifiedUsing13 0x1500000000000205eb00c200b ([g784] ++ g786 ++ g787 ++ g788 ++ g789 ++ g790 ++ g791 ++ g792 ++ g793) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g795 := certifiedBatch13 [
  0x5898000000000869a1300f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g796 := certifiedBatch13 [
  0x5b8c0000000008b2a2500f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g797 := certifiedBatch13 [
  0x646800000000098da5b011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g798 := certifiedBatch13 [
  0x6a50000000000a1fa7f0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g799 := certifiedBatch13 [
  0x6d44000000000a68a910129811, 0x7620000000000b43ac70141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g800 := certifiedBatch13 [
  0x7c08000000000bd5aeb0151813, 0x84e4000000000cb0b210169814, 0x90b4000000000dd4b690189815, 0x969c000000000e66b8d0199816,
  0x9990000000000eafb9f01a1817, 0x9f78000000000f41bc301b1818, 0xa26c000000000f8abd501b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g794 := certifiedUsing13 0x17a00000000002480900da00c (g795 ++ g796 ++ g797 ++ g798 ++ g799 ++ g800) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g802 := certifiedBatch13 [
  0x65b80000000009aeb4b00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g803 := certifiedBatch13 [
  0x6f90000000000aa2835011180f, 0x7620000000000b450d10121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g804 := certifiedBatch13 [
  0x7968000000000b9651f0129811, 0x8340000000000c8a2090141812, 0x89d0000000000d2caa50151813, 0x93a8000000000e2078f0169814,
  0xa0c8000000000f658c70189815, 0xa7580000000010081630199816, 0xaaa00000000010595b101a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g801 := certifiedUsing13 0x1a4000000000028a2700f200d (g802 ++ g803 ++ g804) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g806 := certifiedBatch13 [
  0x7348000000000afecd3011180f, 0x7a10000000000ba6d970121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g807 := certifiedBatch13 [
  0x7d74000000000bfadf90129811, 0x87a0000000000cf6f1f0141812, 0x8e68000000000d9efe30151813, 0x9894000000000e9b1090169814,
  0xa624000000000feb2910189815, 0xacec0000000010933550199816, 0xb0500000000010e73b701a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g805 := certifiedUsing13 0x1b200000000002a03100fa00e (g806 ++ g807) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g808 := certifiedBatch13 [
  0x2f1d000000000485bd500aa009, 0x33c30000000004f971d00b200a, 0x3db70000000005f162500c200b, 0x4e4900000000078e9dd00da00c,
  0x1dc00000000002e24f011200f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g809 := certifiedBatch13 [
  0x1f8000000000030e630122010, 0x20600000000003246d012a011, 0x23000000000003668b0142012, 0x24c00000000003929f0152013] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g742 := certifiedUsing13 0x7000000000000b050082807 ([g743, g757, g770, g783, g794, g801, g805] ++ g808 ++ g809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g813 := certifiedBatch13 [
  0x2866d400000003cb758ed0279021, 0x29ef9800000003f095c530291022, 0x2af570000000040955e9702a1023, 0x2c7e34000000042e761fd02b9024,
  0x2e06f800000004539656302d1025, 0x2e89e4000000045ff668502d9026, 0x311880000000049dd6c2f0301027, 0x319b6c00000004aa36d510309028,
  0x32a14400000004c2f6f950319029, 0x33243000000004cf570b7032102a, 0x3635b8000000051997783035102b, 0x3947400000000563d7e4f038102c,
  0x3a4d18000000057c98093039102d, 0x3ad0040000000588f81b5039902e, 0x3bd5dc00000005a1b83f903a902f, 0x3d5ea000000005c6d875f03c1030,
  0x3de18c00000005d33888103c9031, 0x407028000000061118e2b03f1032, 0x41f8ec0000000636391910409033, 0x4381b0000000065b594f70421034,
  0x450a7400000006807985d0439035, 0x458d60000000068cd997f0441036, 0x47162400000006b1f9ce50459037, 0x481bfc00000006cab9f290469038,
  0x489ee800000006d71a04b0471039, 0x4b2d840000000714fa5f5049903a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g812 := certifiedUsing13 0x417600000000063009100c180b (g813) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g814 := certifiedBatch13 [
  0x3c018000000005a939500b180a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g815 := certifiedBatch13 [
  0x49a4c000000006fa40b00d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g816 := certifiedBatch13 [
  0x51d38000000007c478500f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g817 := certifiedBatch13 [
  0x548dc00000000807e0300f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g818 := certifiedBatch13 [
  0x5cbc8000000008d217d011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g819 := certifiedBatch13 [
  0x6231000000000958e790121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g820 := certifiedBatch13 [
  0x64eb40000000099c4f70129811, 0x6d1a000000000a668710141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g821 := certifiedBatch13 [
  0x728e800000000aed56d0151813, 0x7abd400000000bb78e70169814, 0x85a6400000000cc52df0189815, 0x8b1ac00000000d4bfdb0199816,
  0x8dd5000000000d8f65901a1817, 0x9349800000000e1635501b1818, 0x9603c00000000e599d301b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g811 := certifiedUsing13 0x15d200000000021b3f00aa009 ([g812] ++ g814 ++ g815 ++ g816 ++ g817 ++ g818 ++ g819 ++ g820 ++ g821) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g824 := certifiedBatch13 [
  0x235c5000000003521f029021101c, 0x24f7c800000003790ed7b022901d, 0x2580f0000000038609741023101e, 0x282eb800000003c6ee81f025901f,
  0x28b7e000000003d3e91e50261020, 0x2a535800000003fad8f370279021, 0x2beed00000000421c8c890291022, 0x2d0120000000043bbe01502a1023,
  0x2e9c980000000462add6702b9024, 0x30381000000004899dab902d1025, 0x30c13800000004969847f02d9026, 0x336f0000000004d77d55d0301027,
  0x33f82800000004e477f230309028, 0x350a7800000004fe6d2af0319029, 0x3593a0000000050b67c75032102a, 0x38ca90000000055947719035102b,
  0x3c018000000005a7271bd038102c, 0x3d13d000000005c11c549039102d, 0x3d9cf800000005ce16f0f039902e, 0x3eaf4800000005e80c29b03a902f,
  0x404ac0000000060efbfed03c1030, 0x40d3e8000000061bf69b303c9031, 0x4381b0000000065cdba9103f1032, 0x451d280000000683cb7e30409033] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g823 := certifiedUsing13 0x449400000000067d4e300c180b (g824) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g825 := certifiedBatch13 [
  0x4d2680000000075163100d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g826 := certifiedBatch13 [
  0x55b900000000082577f00f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g827 := certifiedBatch13 [
  0x589480000000086c29900f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g828 := certifiedBatch13 [
  0x61270000000009403e7011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g829 := certifiedBatch13 [
  0x66de0000000009cda1b0121810, 0x69b9800000000a145350129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g830 := certifiedBatch13 [
  0x724c000000000ae86830141812, 0x7803000000000b75cb70151813, 0x8095800000000c49e050169814, 0x8c03800000000d64a6d0189815,
  0x91ba800000000df20a10199816, 0x9496000000000e38bbb01a1817, 0x9a4d000000000ec61ef01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g822 := certifiedUsing13 0x16dc0000000002358d00b200a ([g823] ++ g825 ++ g826 ++ g827 ++ g828 ++ g829 ++ g830) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g832 := certifiedBatch13 [
  0x542a0000000007ffa7d00d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g833 := certifiedBatch13 [
  0x5d840000000008e777300f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g834 := certifiedBatch13 [
  0x60a2000000000934bc500f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g835 := certifiedBatch13 [
  0x69fc000000000a1c8bb011180f, 0x7038000000000ab715f0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g836 := certifiedBatch13 [
  0x7356000000000b045b10129811, 0x7cb0000000000bec2a70141812, 0x82ec000000000c86b4b0151813, 0x8c46000000000d6e8410169814,
  0x98be000000000ea39890189815, 0x9efa000000000f3e22d0199816, 0xa218000000000f8b67f01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g831 := certifiedUsing13 0x18f000000000026a2900c200b (g832 ++ g833 ++ g834 ++ g835 ++ g836) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g838 := certifiedBatch13 [
  0x6934800000000a0a76100f180d, 0x6cb6400000000a6198700f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g839 := certifiedBatch13 [
  0x773b800000000b66ff9011180f, 0x7e3f000000000c154450121810, 0x81c0c00000000c6c66b0129811, 0x8c46000000000d71cdd0141812,
  0x9349800000000e201290151813, 0x9dcec00000000f2579b0169814, 0xabd5c000000010820330189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g837 := certifiedUsing13 0x1c0e0000000002b91300da00c (g838 ++ g839) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g840 := certifiedBatch13 [
  0x37f2700000000565d1700aa009, 0x3d779000000005efeaf00b200a, 0x4949500000000717d8700c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g841 := certifiedBatch13 [
  0x1f2c000000000307fd00f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g842 := certifiedBatch13 [
  0x20360000000003224b00fa00e, 0x235400000000037135011200f, 0x25680000000003a5d10122010, 0x26720000000003c01f012a011] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g810 := certifiedUsing13 0x8500000000000d27009a808 ([g811, g822, g831, g837] ++ g840 ++ g841 ++ g842) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g845 := certifiedBatch13 [
  0x4bcc000000000730e7f00c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g846 := certifiedBatch13 [
  0x554580000000081bea500d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g847 := certifiedBatch13 [
  0x5ebf000000000906ecb00f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g848 := certifiedBatch13 [
  0x61e780000000095542d00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g849 := certifiedBatch13 [
  0x6b61000000000a40453011180f, 0x71b2000000000adcf170121810, 0x74da800000000b2b4790129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g850 := certifiedBatch13 [
  0x7e54000000000c1649f0141812, 0x84a5000000000cb2f630151813, 0x8e1e800000000d9df890169814, 0x9ac0800000000ed75110189815,
  0xa111800000000f73fd50199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g844 := certifiedUsing13 0x1944000000000272b100b200a (g845 ++ g846 ++ g847 ++ g848 ++ g849 ++ g850) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g852 := certifiedBatch13 [
  0x5d060000000008dd06100d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g853 := certifiedBatch13 [
  0x675c0000000009dde4f00f180d, 0x6ace000000000a3384900f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g854 := certifiedBatch13 [
  0x7524000000000b34637011180f, 0x7c08000000000bdfa2b0121810, 0x7f7a000000000c354250129811, 0x89d0000000000d362130141812,
  0x90b4000000000de16070151813, 0x9b0a000000000ee23f50169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g851 := certifiedUsing13 0x1b900000000002acfd00c200b (g852 ++ g853 ++ g854) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g856 := certifiedBatch13 [
  0x7447800000000b2059500f180d, 0x7827c00000000b80e7300f980e, 0x83c8800000000ca290d011180f, 0x8b89000000000d63ac90121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g857 := certifiedBatch13 [
  0x8f69400000000dc43a70129811, 0x9b0a000000000ee5e410141812, 0xa2ca800000000fa6ffd0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g855 := certifiedUsing13 0x1f020000000003046f00da00c (g856 ++ g857) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g858 := certifiedBatch13 [
  0x43eff000000006943bb00b200a, 0x51003000000007dc27300c200b, 0x66bfd000000009feafb00da00c, 0x227400000000035be100f200d,
  0x239a0000000003790700fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g859 := certifiedBatch13 [
  0x270c0000000003d079011200f, 0x295800000000040ac50122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g843 := certifiedUsing13 0x9300000000000e9300aa809 ([g844, g851, g855] ++ g858 ++ g859) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g862 := certifiedBatch13 [
  0x617400000000094bb5300d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g863 := certifiedBatch13 [
  0x6c48000000000a591bd00f180d, 0x6fe4000000000ab2e8b00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g864 := certifiedBatch13 [
  0x7ab8000000000bc04f5011180f, 0x81f0000000000c73e910121810, 0x858c000000000ccdb5f0129811, 0x9060000000000ddb1c90141812,
  0x9798000000000e8eb650151813, 0xa26c000000000f9c1cf0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g861 := certifiedUsing13 0x1ce00000000002ce6700c200b (g862 ++ g863 ++ g864) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g865 := certifiedBatch13 [
  0x54dba0000000083e4e900c200b, 0x207c00000000032a1d00da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g866 := certifiedBatch13 [
  0x6ba4600000000a7b80100da00c, 0x2418000000000385d300f200d, 0x254c0000000003a46500fa00e, 0x28e80000000004001b011200f,
  0x2b5000000000043d3f0122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g860 := certifiedUsing13 0x9a00000000000f4900b280a ([g861] ++ g865 ++ g866) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g868 := certifiedBatch13 [
  0x23700000000003757900da00c, 0x756d800000000b7520d00da00c, 0x27600000000003d9b700f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g869 := certifiedBatch13 [
  0x28b00000000003fb2100fa00e, 0x2ca000000000045f5f011200f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g867 := certifiedUsing13 0xa8000000000010b500c280b (g868 ++ g869) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g870 := certifiedBatch13 [
  0x535800000000080530052804, 0x78f8000000000bc0b0062805, 0xbe880000000012af3007a806, 0xd938000000001559b0082807] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g871 := certifiedBatch13 [
  0x133c8000000001e6a3009a808, 0x178e8000000002558b00aa809, 0x19e18000000002914300b280a, 0x1edb8000000003113b00c280b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g872 := certifiedBatch13 [
  0xbd000000000012d700da80c, 0x27248000000003e68300da80c, 0xd2000000000014f900f280d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g458 := certifiedUsing13 0x38000000000005b003b002 ([g459, g472, g544, g653, g742, g810, g843, g860, g867] ++ g870 ++ g871 ++ g872) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g875 := certifiedBatch13 [
  0xf0300000000016f16900aa009, 0xfba000000000180feb00b200a, 0x11280000000001a4cef00c200b, 0x134d0000000001da87500da00c,
  0x15720000000002103fb00f200d, 0x162900000000022227d00fa00e, 0x184e000000000257e03011200f, 0x19bc00000000027bb070122010,
  0x1a7300000000028d989012a011] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g876 := certifiedBatch13 [
  0x1c980000000002c350f0142012, 0x1e060000000002e72130152013, 0x202b00000000031cd99016a014] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g874 := certifiedUsing13 0x5b800000000008f410082807 (g875 ++ g876) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g878 := certifiedBatch13 [
  0x11d39000000001b623300aa009, 0x12ace000000001cb82900b200a, 0x145f8000000001f641500c200b, 0x16eb7000000002365f700da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g879 := certifiedBatch13 [
  0x19776000000002767d900f200d, 0x1a50b0000000028bdcf00fa00e, 0x1cdca000000002cbfb1011200f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g880 := certifiedBatch13 [
  0x1e8f4000000002f6b9d0122010, 0x1f6890000000030c193012a011, 0x21f480000000034c3750142012, 0x23a7200000000376f610152013] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g877 := certifiedUsing13 0x6ca8000000000aafb009a808 (g878 ++ g879 ++ g880) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g882 := certifiedBatch13 [
  0x14a42000000001fd2fd00b200a, 0x168480000000022c8d900c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g883 := certifiedBatch13 [
  0x19551000000002739a300da00c, 0x1c25a000000002baa6d00f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g884 := certifiedBatch13 [
  0x1d15d000000002d255b00fa00e, 0x1fe6600000000319625011200f, 0x21c6c00000000348c010122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g885 := certifiedBatch13 [
  0x22b6f000000003606ef012a011, 0x25878000000003a77b90142012] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g881 := certifiedUsing13 0x7818000000000bd7700aa809 (g882 ++ g883 ++ g884 ++ g885) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g887 := certifiedBatch13 [
  0x1797000000000247b3b00c200b, 0x1a89e0000000029237900da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g888 := certifiedBatch13 [
  0x1d7cc000000002dcbb700f200d, 0x1e786000000002f592100fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g889 := certifiedBatch13 [
  0x216b40000000034015f011200f, 0x2362800000000371c330122010, 0x245e20000000038a99d012a011, 0x27510000000003d51db0142012] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g886 := certifiedUsing13 0x7dd0000000000c6b500b280a (g887 ++ g888 ++ g889) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g891 := certifiedBatch13 [
  0x1cf38000000002cf72500da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g892 := certifiedBatch13 [
  0x202b000000000320e4b00f200d, 0x213d80000000033c0ad00fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g893 := certifiedBatch13 [
  0x247500000000038d7d3011200f, 0x269a0000000003c3c970122010, 0x27ac8000000003deef9012a011] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g890 := certifiedUsing13 0x8940000000000d93100c280b (g891 ++ g892 ++ g893) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g894 := certifiedBatch13 [
  0x393000000000057cd0052804, 0x44a00000000006a490062805, 0x55c80000000008603007a806] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g895 := certifiedBatch13 [
  0x9a68000000000f4eb00da80c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g896 := certifiedBatch13 [
  0xab9000000000110a500f280d, 0xb14800000000119e300fa80e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g873 := certifiedUsing13 0x2dc000000000049f003b002 ([g874, g877, g881, g886, g890] ++ g894 ++ g895 ++ g896) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g900 := certifiedBatch13 [
  0x64320000000009713770261820, 0x68268000000009d143d0279821, 0x6c1b000000000a315030291822, 0x6ebe000000000a7158702a1823,
  0x72b2800000000ad164d02b9824, 0x76a7000000000b3171302d1825, 0x77f8800000000b5175502d9826, 0x7e90000000000bf189f0301827,
  0x7fe1800000000c118e10309828, 0x8284800000000c519650319829] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g901 := certifiedBatch13 [
  0x83d6000000000c719a7032182a, 0x8bbf000000000d31b33035182b, 0x93a8000000000df1cbf038182c, 0x964b000000000e31d43039182d,
  0x979c800000000e51d85039982e, 0x9a3f800000000e91e0903a982f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g902 := certifiedBatch13 [
  0x9e34000000000ef1ecf03c1830, 0x9f85800000000f11f1103c9831, 0xa61d000000000fb205b03f1832, 0xaa118000000010121210409833,
  0xae060000000010721e70421834, 0xb1fa8000000010d22ad0439835, 0xb34c0000000010f22ef0441836] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g899 := certifiedUsing13 0xa8c00000000010021007a006 (g900 ++ g901 ++ g902) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g904 := certifiedBatch13 [
  0x4bf0000000000726fd901b1818, 0x4d5800000000074936f01b9819, 0x502800000000078da9b01c981a, 0x5a0000000000087d3b5020181b,
  0x5cd00000000008c1ae1021181c, 0x61080000000009285a3022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g905 := certifiedBatch13 [
  0x627000000000094a939023181e, 0x69780000000009f5b27025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g906 := certifiedBatch13 [
  0x6ae0000000000a17ebd0261820, 0x6f18000000000a7e97f0279821] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g907 := certifiedBatch13 [
  0x7350000000000ae54410291822, 0x7620000000000b29b6d02a1823] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g908 := certifiedBatch13 [
  0x7a58000000000b9062f02b9824, 0x7e90000000000bf70f102d1825] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g909 := certifiedBatch13 [
  0x7ff8000000000c1948702d9826, 0x8700000000000cc46750301827] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g910 := certifiedBatch13 [
  0x8868000000000ce6a0b0309828, 0x8b38000000000d2b1370319829] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g911 := certifiedBatch13 [
  0x8ca0000000000d4d4cd032182a, 0x9510000000000e1aa51035182b, 0x9d80000000000ee7fd5038182c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g912 := certifiedBatch13 [
  0xa050000000000f2c701039182d, 0xa1b8000000000f4ea97039982e, 0xa488000000000f931c303a982f, 0xa8c0000000000ff9c8503c1830,
  0xaa2800000000101c01b03c9831, 0xb1300000000010c720903f1832, 0xb56800000000112dccb0409833, 0xb9a000000000119478d0421834] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g903 := certifiedUsing13 0xb40000000000111cb0082007 (g904 ++ g905 ++ g906 ++ g907 ++ g908 ++ g909 ++ g910 ++ g911 ++ g912) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g914 := certifiedBatch13 [
  0x38c700000000055869b011180f, 0x3c1e0000000005aa1bf0121810, 0x3dc98000000005d2f510129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g915 := certifiedBatch13 [
  0x42cc00000000064d8070141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g916 := certifiedBatch13 [
  0x462300000000069f32b0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g917 := certifiedBatch13 [
  0x4b25800000000719be10169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g918 := certifiedBatch13 [
  0x51d38000000007bd2290189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g919 := certifiedBatch13 [
  0x552a80000000080ed4d0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g920 := certifiedBatch13 [
  0x56d6000000000837adf01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g921 := certifiedBatch13 [
  0x5a2d00000000088960301b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g922 := certifiedBatch13 [
  0x5bd88000000008b239501b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g923 := certifiedBatch13 [
  0x5f2f800000000903eb901c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g924 := certifiedBatch13 [
  0x6ae0000000000a21db7020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g925 := certifiedBatch13 [
  0x6e37000000000a738db021181c, 0x7339800000000aee191022981d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g926 := certifiedBatch13 [
  0x74e5000000000b16f23023181e, 0x7d3e800000000be32fd025981f, 0x7eea000000000c0c08f0261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g927 := certifiedBatch13 [
  0x83ec800000000c869450279821, 0x88ef000000000d011fb0291822, 0x8c46000000000d52d1f02a1823, 0x9148800000000dcd5d502b9824,
  0x964b000000000e47e8b02d1825, 0x97f6800000000e70c1d02d9826] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g913 := certifiedUsing13 0xd5c000000000146c9009a008 (g914 ++ g915 ++ g916 ++ g917 ++ g918 ++ g919 ++ g920 ++ g921 ++ g922 ++ g923 ++ g924 ++ g925 ++ g926 ++ g927) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g930 := certifiedBatch13 [
  0x2f3d0c00000004701cdc702d9026, 0x31d58000000004aee1a350301027, 0x325a6400000004bb6f64b0309028, 0x33642c00000004d48ae770319029,
  0x33e91000000004e118a8d032102a, 0x370668000000052c6b311035102b, 0x3a23c00000000577bdb95038102c, 0x3b2d880000000590d93c1039102d,
  0x3bb26c000000059d66fd7039902e, 0x3cbc3400000005b68280303a902f, 0x3e4ae000000005dc2bc4503c1030, 0x3ecfc400000005e8b985b03c9031,
  0x41683800000006277e4c903f1032, 0x42f6e4000000064d2790b0409033, 0x4485900000000672d0d4d0421034, 0x46143c00000006987a18f0439035,
  0x46992000000006a507da50441036, 0x4827cc00000006cab11e70459037, 0x49319400000006e3cca130469038, 0x49b67800000006f05a6290471039,
  0x4c4eec000000072f1f297049903a, 0x4ff1280000000786ff73104d103b, 0x50faf000000007a01af5d04e103c, 0x517fd400000007aca8b7304e903d,
  0x52899c00000007c5c439f04f903e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g929 := certifiedUsing13 0x4272000000000646e0b0121810 (g930) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g932 := certifiedBatch13 [
  0x2cd0e40000000435c3b0302a1023, 0x2e6aa3000000045c7c8a102b9024, 0x30046200000004833563f02d1025, 0x308cf700000004901dac902d9026,
  0x3337e000000004d0a717b0301027, 0x33c07500000004dd8f6050309028, 0x34d19f00000004f75ff190319029, 0x355a340000000504483a3032102a,
  0x388db20000000551b9edf035102b, 0x3bc130000000059f2ba1b038102c, 0x3cd25a00000005b8fc32f039102d, 0x3d5aef00000005c5e47b9039902e,
  0x3e6c1900000005dfb50cd03a902f, 0x4005d800000006066de6b03c1030, 0x408e6d0000000613562f503c9031, 0x4339560000000653df9a703f1032,
  0x44d315000000067a987450409033, 0x466cd400000006a1514e30421034, 0x48069300000006c80a2810439035, 0x488f2800000006d4f270b0441036,
  0x4a28e700000006fbab4a90459037, 0x4b3a1100000007157bdbd0469038, 0x4bc2a60000000722642470471039, 0x4e6d8f0000000762ed8f9049903a,
  0x5229a200000007bd478bf04d103b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g931 := certifiedUsing13 0x444a8000000006742450129811 (g932) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g933 := certifiedBatch13 [
  0x375f0000000005374af00f180d, 0x39378000000005648e900f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g934 := certifiedBatch13 [
  0x3ec10000000005ec597011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g935 := certifiedBatch13 [
  0x49d40000000006fbef30141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g936 := certifiedBatch13 [
  0x4d850000000007567670151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g937 := certifiedBatch13 [
  0x530e8000000007de4150169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g938 := certifiedBatch13 [
  0x5a708000000008934fd0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g939 := certifiedBatch13 [
  0x5e218000000008edd710199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g940 := certifiedBatch13 [
  0x5ffa00000000091b1ab01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g941 := certifiedBatch13 [
  0x63ab000000000975a1f01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g942 := certifiedBatch13 [
  0x65838000000009a2e5901b9819, 0x69348000000009fd6cd01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g943 := certifiedBatch13 [
  0x7620000000000b3a463020181b, 0x79d1000000000b94cd7021181c, 0x7f5a800000000c1c985022981d, 0x8133000000000c49dbf023181e,
  0x8a6d800000000d2c2e1025981f, 0x8c46000000000d5971b0261820, 0x91cf800000000de13c90279821, 0x9759000000000e690770291822] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g928 := certifiedUsing13 0xec400000000016a1d00aa009 ([g929, g931] ++ g933 ++ g934 ++ g935 ++ g936 ++ g937 ++ g938 ++ g939 ++ g940 ++ g941 ++ g942 ++ g943) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g946 := certifiedBatch13 [
  0x2b24b0000000040d6f0b302a1023, 0x2caf240000000432b4f3102b9024, 0x2e39980000000457fadaf02d1025, 0x2ebd140000000464677d902d9026,
  0x314e8000000004a286aab0301027, 0x31d1fc00000004aef34d50309028, 0x32d8f400000004c7cc9290319029, 0x335c7000000004d439353032102a,
  0x367158000000051ec504f035102b, 0x398640000000056950d4b038102c, 0x3a8d3800000005822a19f039102d, 0x3b10b4000000058e96bc9039902e,
  0x3c17ac00000005a77001d03a902f, 0x3da22000000005ccb5e9b03c1030, 0x3e259c00000005d9228c503c9031, 0x40b708000000061741b9703f1032,
  0x42417c000000063c87a150409033, 0x43cbf00000000661cd8930421034, 0x4556640000000687137110439035, 0x45d9e000000006938013b0441036,
  0x47645400000006b8c5fb90459037, 0x486b4c00000006d19f40d0469038, 0x48eec800000006de0be370471039, 0x4b8034000000071c2b109049903a,
  0x4f189800000007732382f04d103b, 0x501f90000000078bfcc8304e103c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g945 := certifiedUsing13 0x41be000000000636515011180f (g946) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g948 := certifiedBatch13 [
  0x28c96800000003d4e0085025901f, 0x2954a000000003e20a8e70261020, 0x2af64800000004098a20d0279021, 0x2c97f0000000043109b330291022,
  0x2dae60000000044b5ebf702a1023, 0x2f50080000000472de51d02b9024, 0x30f1b0000000049a5de4302d1025, 0x317ce800000004a7886a502d9026,
  0x34350000000004e95d08f0301027, 0x34c03800000004f6878f10309028, 0x35d6a80000000510dc9b50319029, 0x3661e0000000051e07217032102a,
  0x39a530000000056d06463035102b, 0x3ce88000000005bc056af038102c, 0x3dfef000000005d65a773039102d, 0x3e8a2800000005e384fd5039902e,
  0x3fa09800000005fdda09903a902f, 0x4142400000000625599bf03c1030, 0x41cd7800000006328422103c9031, 0x448590000000067458c0b03f1032,
  0x462738000000069bd85310409033, 0x47c8e000000006c357e570421034, 0x496a8800000006ead777d0439035, 0x49f5c000000006f801fdf0441036] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g947 := certifiedUsing13 0x459c0000000006954310121810 (g948) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g950 := certifiedBatch13 [
  0x2690ee000000039f48937022901d, 0x27200400000003acd20b5023101e, 0x29eb7200000003f08162b025901f, 0x2a7a8800000003fe0ada90261020,
  0x2c27ca0000000426a74230279021, 0x2dd50c000000044f43a9d0291022, 0x2ef338000000046a5699902a1023, 0x30a07a0000000492f301302b9024,
  0x324dbc00000004bb8f68d02d1025, 0x32dcd200000004c918e0b02d9026, 0x35a840000000050cc83810301027, 0x363756000000051a51aff0309028,
  0x3755820000000535649fb0319029, 0x37e4980000000542ee179032102a, 0x3b3f1c000000059426e6d035102b, 0x3e99a000000005e55fb61038102c,
  0x3fb7cc000000060072a5d039102d, 0x4046e2000000060dfc1db039902e, 0x41650e00000006290f0d703a902f, 0x4312500000000651ab75103c1030,
  0x43a166000000065f34ecf03c9031, 0x466cd400000006a2e444503f1032, 0x481a1600000006cb80abf0409033, 0x49c75800000006f41d1390421034] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g949 := certifiedUsing13 0x478b0000000006c4bbf0129811 (g950) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g951 := certifiedBatch13 [
  0x34350000000004ea03300d980c, 0x3a020000000005786dd00f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g952 := certifiedBatch13 [
  0x3bf10000000005a7e6b00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g953 := certifiedBatch13 [
  0x4d580000000007532690141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g954 := certifiedBatch13 [
  0x51360000000007b21850151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g955 := certifiedBatch13 [
  0x570300000000084082f0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g956 := certifiedBatch13 [
  0x5ebf0000000008fe6670189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g957 := certifiedBatch13 [
  0x629d00000000095d5830199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g958 := certifiedBatch13 [
  0x648c00000000098cd1101a1817, 0x686a0000000009ebc2d01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g959 := certifiedBatch13 [
  0x6a59000000000a1b3bb01b9819, 0x6e37000000000a7a2d701c981a, 0x7bc0000000000bc67b9020181b, 0x7f9e000000000c256d5021181c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g960 := certifiedBatch13 [
  0x856b000000000cb3d7f022981d, 0x875a000000000ce350d023181e, 0x9105000000000dd0ad3025981f, 0x92f4000000000e002610261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g944 := certifiedUsing13 0xf7800000000017bc700b200a ([g945, g947, g949] ++ g951 ++ g952 ++ g953 ++ g954 ++ g955 ++ g956 ++ g957 ++ g958 ++ g959 ++ g960) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g963 := certifiedBatch13 [
  0x29874000000003e68b22f02a1023, 0x2b02f0000000040a6b58502b9024, 0x2c7ea0000000042e4b8db02d1025, 0x2cfd30000000043a40f4d02d9026,
  0x2f760000000004760bf870301027, 0x2ff4900000000482015f90309028, 0x30f1b00000000499ec2dd0319029, 0x31704000000004a5e194f032102a,
  0x3467a000000004eda1ffb035102b, 0x375f000000000535626a7038102c, 0x385c20000000054d4d38b039102d, 0x38dab00000000559429fd039902e,
  0x39d7d000000005712d6e103a902f, 0x3b538000000005950da3703c1030, 0x3bd21000000005a1030a903c9031, 0x3e4ae000000005dcce0e303f1032,
  0x3fc6900000000600ae4390409033, 0x41424000000006248e78f0421034, 0x42bdf000000006486eae50439035, 0x433c800000000654641570441036,
  0x44b8300000000678444ad0459037, 0x45b55000000006902f1910469038, 0x4633e0000000069c248030471039, 0x48acb000000006d7ef83d049903a,
  0x4c22a0000000072ba555b04d103b, 0x4d1fc000000007439023f04e103c, 0x4d9e50000000074f858b104e903d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g962 := certifiedUsing13 0x3f480000000005fab3900f180d (g963) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g965 := certifiedBatch13 [
  0x285bb800000003ca929130279021, 0x29e41000000003efaa1ad0291022, 0x2ae9a000000004086476902a1023, 0x2c71f8000000042d7c00302b9024,
  0x2dfa5000000004529389d02d1025, 0x2e7d18000000045ef0b7b02d9026, 0x310b00000000049cc29d10301027, 0x318dc800000004a91fcaf0309028,
  0x32935800000004c1da26b0319029, 0x33162000000004ce37549032102a, 0x3626d000000005186667d035102b, 0x3937800000000562957b1038102c,
  0x3a3d10000000057b4fd6d039102d, 0x3abfd80000000587ad04b039902e, 0x3bc56800000005a06760703a902f, 0x3d4dc000000005c57eea103c1030,
  0x3dd08800000005d1dc17f03c9031, 0x405e70000000060fadfd503f1032, 0x41e6c80000000634c586f0409033, 0x436f200000000659dd1090421034,
  0x44f778000000067ef49a30439035, 0x457a40000000068b51c810441036, 0x47029800000006b06951b0459037, 0x48082800000006c923ad70469038] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g964 := certifiedUsing13 0x416400000000062e96f00f980e (g965) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g966 := certifiedBatch13 [
  0x38f400000000055f09700d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g967 := certifiedBatch13 [
  0x47b80000000006ca411011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g968 := certifiedBatch13 [
  0x4bf000000000073207d0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g969 := certifiedBatch13 [
  0x4e0c000000000765eb30129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g970 := certifiedBatch13 [
  0x54600000000008019550141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g971 := certifiedBatch13 [
  0x58980000000008695c10151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g972 := certifiedBatch13 [
  0x5eec0000000009050630169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g973 := certifiedBatch13 [
  0x675c0000000009d493b0189815, 0x6b94000000000a3c5a70199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g974 := certifiedBatch13 [
  0x6db0000000000a703dd01a1817, 0x71e8000000000ad804901b1818, 0x7404000000000b0be7f01b9819, 0x783c000000000b73aeb01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g975 := certifiedBatch13 [
  0x8700000000000cdee65020181b, 0x8b38000000000d46ad1021181c, 0x918c000000000de2573022981d, 0x93a8000000000e163a9023181e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g961 := certifiedUsing13 0x10e000000000019f1b00c200b ([g962, g964] ++ g966 ++ g967 ++ g968 ++ g969 ++ g970 ++ g971 ++ g972 ++ g973 ++ g974 ++ g975) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g977 := certifiedBatch13 [
  0x47310000000006be1c300f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g978 := certifiedBatch13 [
  0x49908000000006f89f500f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g979 := certifiedBatch13 [
  0x50af0000000007a828b011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g980 := certifiedBatch13 [
  0x556e00000000081d2ef0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g981 := certifiedBatch13 [
  0x57cd800000000857b210129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g982 := certifiedBatch13 [
  0x5eec0000000009073b70141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g983 := certifiedBatch13 [
  0x63ab00000000097c41b0151813, 0x6ac9800000000a2bcb10169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g984 := certifiedBatch13 [
  0x7447800000000b15d790189815, 0x7906800000000b8addd0199816, 0x7b66000000000bc560f01a1817, 0x8025000000000c3a67301b1818,
  0x8284800000000c74ea501b9819, 0x8743800000000ce9f0901c981a, 0x97e0000000000e83867020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g976 := certifiedUsing13 0x12fc0000000001d41900da00c (g977 ++ g978 ++ g979 ++ g980 ++ g981 ++ g982 ++ g983 ++ g984) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g986 := certifiedBatch13 [
  0x51bd0000000007c2a7b00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g987 := certifiedBatch13 [
  0x59a6000000000886105011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g988 := certifiedBatch13 [
  0x5eec0000000009085610121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g989 := certifiedBatch13 [
  0x618f00000000094978f0129811, 0x6978000000000a0ce190141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g990 := certifiedBatch13 [
  0x6ebe000000000a8f2750151813, 0x76a7000000000b528ff0169814, 0x8133000000000c571b70189815, 0x8679000000000cd96130199816,
  0x891c000000000d1a84101a1817, 0x8e62000000000d9cc9d01b1818, 0x9105000000000dddecb01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g985 := certifiedUsing13 0x15180000000002091700f200d (g986 ++ g987 ++ g988 ++ g989 ++ g990) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g992 := certifiedBatch13 [
  0x5ca30000000008d0083011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g993 := certifiedBatch13 [
  0x6216000000000956b870121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g994 := certifiedBatch13 [
  0x64cf80000000099a1090129811, 0x6cfc000000000a6418f0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g995 := certifiedBatch13 [
  0x726f000000000aeac930151813, 0x7a9b800000000bb4d190169814, 0x8581800000000cc23210189815, 0x8af4800000000d48e250199816,
  0x8dae000000000d8c3a701a1817, 0x9321000000000e12eab01b1818, 0x95da800000000e5642d01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g991 := certifiedUsing13 0x15cc00000000021ac100fa00e (g992 ++ g993 ++ g994 ++ g995) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g997 := certifiedBatch13 [
  0x6b94000000000a41df90121810, 0x6e91000000000a8bd770129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g998 := certifiedBatch13 [
  0x7788000000000b69bf10141812, 0x7d82000000000bfdaed0151813, 0x8679000000000cdb9670169814, 0x926d000000000e0375f0189815,
  0x9867000000000e9765b0199816, 0x9b64000000000ee15d901a1817, 0xa15e000000000f754d501b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g996 := certifiedUsing13 0x17e800000000024fbf011200f (g997 ++ g998) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g999 := certifiedBatch13 [
  0x3197a000000004c35f500c200b, 0x3ee860000000060e92d00da00c, 0x1950000000000273130122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1000 := certifiedBatch13 [
  0x1a04000000000284bd012a011, 0x1c200000000002b9bb0142012, 0x1d880000000002dd0f0152013] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1001 := certifiedBatch13 [
  0x1fa40000000003120d016a014] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g898 := certifiedUsing13 0x5a000000000008d50052804 ([g899, g903, g913, g928, g944, g961, g976, g985, g991, g996] ++ g999 ++ g1000 ++ g1001) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1005 := certifiedBatch13 [
  0x307974000000048df202f035102b, 0x3337e000000004d0414ab038102c, 0x34220400000004e65bb7f039102d, 0x34971600000004f168ee9039902e,
  0x35813a0000000507835bd03a902f, 0x36e0700000000528aaffb03c1030, 0x3755820000000533b836503c9031, 0x399edc000000056afa47703f1032,
  0x3afe12000000058c21eb50409033, 0x3c5d4800000005ad498f30421034, 0x3dbc7e00000005ce713310439035, 0x3e319000000005d97e69b0441036,
  0x3f90c600000005faa60d90459037, 0x407aea0000000610c07ad0469038, 0x40effc000000061bcdb170471039, 0x43395600000006530fc29049903a,
  0x466cd400000006a06c40f04d103b, 0x4756f800000006b686ae304e103c, 0x47cc0a00000006c193e4d04e903d, 0x48b62e00000006d7ae52104f903e,
  0x4be9ac00000007250ad07053103f, 0x4d48e20000000746327450549040, 0x4f923c000000077d748570571041, 0x50074e000000078881bc10579042,
  0x50f172000000079e9c2950589043, 0x5250a800000007bfc3cd305a1044, 0x5424f000000007ebf8a7b05c1045] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1004 := certifiedUsing13 0x3a890000000005869b50129811 (g1005) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1007 := certifiedBatch13 [
  0x288a2000000003cebcbe90291022, 0x29874000000003e6a83f502a1023, 0x2b02f0000000040a8980702b9024, 0x2c7ea0000000042e6ac1902d1025,
  0x2cfd30000000043a6081f02d9026, 0x2f760000000004762d43d0301027, 0x2ff4900000000482230430309028, 0x30f1b0000000049a0e84f0319029,
  0x31704000000004a604455032102a, 0x3467a000000004edc6c79035102b, 0x375f0000000005358949d038102c, 0x385c20000000054d74ca9039102d,
  0x38dab000000005596a8af039902e, 0x39d7d00000000571560bb03a902f, 0x3b53800000000595374cd03c1030, 0x3bd21000000005a12d0d303c9031,
  0x3e4ae000000005dcf9cf103f1032, 0x3fc6900000000600db1030409033, 0x4142400000000624bc5150421034, 0x42bdf000000006489d9270439035,
  0x433c8000000006549352d0441036, 0x44b83000000006787493f0459037, 0x45b55000000006906014b0469038, 0x4633e0000000069c55d510471039,
  0x48acb000000006d82296f049903a, 0x4c22a0000000072bdad9904d103b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1006 := certifiedUsing13 0x3f480000000005fae030141812 (g1007) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1009 := certifiedBatch13 [
  0x26eecc00000003a821e03025901f, 0x2773b000000003b4b2a710261020, 0x29025c00000003da64fbb0279021, 0x2a91080000000400175050291022,
  0x2b9ad0000000041938de102a1023, 0x2d297c000000043eeb32b02b9024, 0x2eb82800000004649d87502d1025, 0x2f3d0c00000004712e4e302d9026,
  0x31d58000000004b0023090301027, 0x325a6400000004bc92f770309028, 0x33642c00000004d5b48530319029, 0x33e91000000004e2454c1032102a,
  0x370668000000052da9f55035102b, 0x3a23c000000005790e9e9038102c, 0x3b2d880000000592302c5039102d, 0x3bb26c000000059ec0f33039902e,
  0x3cbc3400000005b7e280f03a902f, 0x3e4ae000000005dd94d5903c1030, 0x3ecfc400000005ea259c703c9031, 0x4168380000000628f97ed03f1032,
  0x42f6e4000000064eabd370409033, 0x44859000000006745e2810421034, 0x46143c000000069a107cb0439035, 0x46992000000006a6a14390441036,
  0x4827cc00000006cc539830459037, 0x49319400000006e57525f0469038] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1008 := certifiedUsing13 0x42720000000006486370151813 (g1009) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1011 := certifiedBatch13 [
  0x24b54400000003728a20f021101c, 0x26606a000000039af612d022901d, 0x26eecc00000003a86f637023101e, 0x29b6b600000003ebcdf69025901f,
  0x2a451800000003f9474730261020, 0x2bf03e0000000421b33910279021, 0x2d9b64000000044a1f2af0291022, 0x2eb828000000046511cc302a1023,
  0x30634e000000048d7dbe102b9024, 0x320e7400000004b5e9aff02d1025, 0x329cd600000004c36300902d9026, 0x3564c00000000506c193b0301027,
  0x35f32200000005143ae450309028, 0x370fe6000000052f2d8590319029, 0x379e48000000053ca6d63032102a, 0x3af494000000058d7eb9f035102b,
  0x3e4ae000000005de569db038102c, 0x3f67a400000005f9493ef039102d, 0x3ff6060000000606c28f9039902e, 0x4112ca0000000621b530d03a902f,
  0x42bdf0000000064a2122b03c1030, 0x434c5200000006579a73503c9031, 0x46143c000000069af906703f1032] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1010 := certifiedUsing13 0x47310000000006bca850169814 (g1011) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1012 := certifiedBatch13 [
  0x2f760000000004774ff00f180d, 0x310b00000000049e11900f980e, 0x35ca000000000512567011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1013 := certifiedBatch13 [
  0x38f400000000055fd9b0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1014 := certifiedBatch13 [
  0x4d85000000000757aed0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1015 := certifiedBatch13 [
  0x50af0000000007a53210199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1016 := certifiedBatch13 [
  0x52440000000007cbf3b01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1017 := certifiedBatch13 [
  0x556e00000000081976f01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1018 := certifiedBatch13 [
  0x570300000000084038901b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1019 := certifiedBatch13 [
  0x5a2d00000000088dbbd01c981a, 0x654000000000099d073020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1020 := certifiedBatch13 [
  0x686a0000000009ea8a7021181c, 0x6d29000000000a5ecf5022981d, 0x6ebe000000000a8590f023181e, 0x76a7000000000b47591025981f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1021 := certifiedBatch13 [
  0x783c000000000b6e1ab0261820, 0x7cfb000000000be25f90279821, 0x81ba000000000c56a470291822, 0x84e4000000000ca427b02a1823,
  0x89a3000000000d186c902b9824] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1003 := certifiedUsing13 0xca80000000001360d007a006 ([g1004, g1006, g1008, g1010] ++ g1012 ++ g1013 ++ g1014 ++ g1015 ++ g1016 ++ g1017 ++ g1018 ++ g1019 ++ g1020 ++ g1021) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1024 := certifiedBatch13 [
  0x24c1800000000373b02470291022, 0x25a70000000003895fa7b02a1023, 0x26ff4000000003a9e6ec902b9024, 0x28578000000003ca6e31702d1025,
  0x28ca4000000003d545f3102d9026, 0x2b0800000000040b7cbb30301027, 0x2b7ac00000000416547cd0309028, 0x2c6040000000042c040010319029,
  0x2cd3000000000436dbc1b032102a, 0x2f83800000000477ea4b7035102b, 0x32340000000004b8f8d53038102c, 0x33198000000004cea8587039102d,
  0x338c4000000004d9801a1039902e, 0x3471c000000004ef2f9d503a902f, 0x35ca00000000050fb6e2303c1030, 0x363cc0000000051a8ea3d03c9031,
  0x387a800000000550c56bf03f1032, 0x39d2c000000005714cb0d0409033, 0x3b2b000000000591d3f5b0421034, 0x3c834000000005b25b3a90439035,
  0x3cf60000000005bd32fc30441036, 0x3e4e4000000005ddba4110459037, 0x3f33c000000005f369c450469038, 0x3fa68000000005fe4185f0471039,
  0x41e4400000000634784e1049903a, 0x45078000000006805e99704d103b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1025 := certifiedBatch13 [
  0x45ed0000000006960e1cb04e103c, 0x465fc000000006a0e5de504e903d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1023 := certifiedUsing13 0x396000000000056be0d011180f (g1024 ++ g1025) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1027 := certifiedBatch13 [
  0x239880000000035803bfd025901f, 0x24120000000003638138f0261020, 0x257e800000000385f9a450279021, 0x26eb0000000003a8720fb0291022,
  0x27de0000000003bf6d01f02a1023, 0x294a8000000003e1e56d502b9024, 0x2ab70000000004045dd8b02d1025, 0x2b3080000000040fdb51d02d9026,
  0x2d900000000004494eaf70301027, 0x2e09800000000454cc2890309028, 0x2efc80000000046bc71ad0319029, 0x2f760000000004774493f032102a,
  0x324f0000000004bc356ab035102b, 0x352800000000050126417038102c, 0x361b0000000005182133b039102d, 0x36948000000005239eacd039902e,
  0x378780000000053a999f103a902f, 0x38f400000000055d120a703c1030, 0x396d8000000005688f83903c9031, 0x3bcd0000000005a202e1303f1032,
  0x3d398000000005c47b4c90409033, 0x3ea60000000005e6f3b7f0421034, 0x40128000000006096c2350439035, 0x408c000000000614e99c70441036] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1028 := certifiedBatch13 [
  0x41f88000000006376207d0459037] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1026 := certifiedUsing13 0x3cc00000000005bebc90121810 (g1027 ++ g1028) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1030 := certifiedBatch13 [
  0x21a86000000003293eb5f022901d, 0x22254000000003350f0ad023101e, 0x2495a0000000037020b33025901f, 0x251280000000037bf10810261020,
  0x268920000000039f6206b0279021, 0x27ffc000000003c2d30550291022, 0x28f98000000003da73af102a1023, 0x2a702000000003fde4adb02b9024,
  0x2be6c0000000042155ac502d1025, 0x2c63a0000000042d2601302d9026, 0x2ed400000000046837a990301027, 0x2f50e0000000047407fe70309028,
  0x304aa0000000048ba8a830319029, 0x30c780000000049778fd1032102a, 0x33b4c000000004de5afa5035102b, 0x36a20000000005253cf79038102c,
  0x379bc0000000053cdda15039102d, 0x3818a00000000548adf63039902e, 0x39126000000005604e9ff03a902f, 0x3a89000000000583bf9e903c1030,
  0x3b05e0000000058f8ff3703c9031, 0x3d764000000005caa19bd03f1032, 0x3eece000000005ee129a70409033] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1029 := certifiedUsing13 0x3e700000000005e82a70129811 (g1030) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1031 := certifiedBatch13 [
  0x2d90000000000449dfb00d980c, 0x32a00000000004c629500f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1032 := certifiedBatch13 [
  0x34500000000004ef97300f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1033 := certifiedBatch13 [
  0x43800000000006647410141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1034 := certifiedBatch13 [
  0x46e00000000006b74fd0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1035 := certifiedBatch13 [
  0x4bf00000000007339970169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1036 := certifiedBatch13 [
  0x52b00000000007d950f0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1037 := certifiedBatch13 [
  0x561000000000082c2cb0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1038 := certifiedBatch13 [
  0x57c00000000008559a901a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1039 := certifiedBatch13 [
  0x5b200000000008a876501b1818, 0x5cd00000000008d1e4301b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1040 := certifiedBatch13 [
  0x6030000000000924bff01c981a, 0x6c00000000000a46c11020181b, 0x6f60000000000a999cd021181c, 0x7470000000000b15e67022981d,
  0x7620000000000b3f545023181e, 0x7e90000000000c0e79b025981f, 0x8040000000000c37e790261820] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1022 := certifiedUsing13 0xd8000000000014b6f0082007 ([g1023, g1026, g1029] ++ g1031 ++ g1032 ++ g1033 ++ g1034 ++ g1035 ++ g1036 ++ g1037 ++ g1038 ++ g1039 ++ g1040) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1043 := certifiedBatch13 [
  0x27d3e000000003bdc2b01035102b, 0x2a150000000003f43af45038102c, 0x2ad5600000000406630b1039102d, 0x2b3590000000040f77167039902e,
  0x2bf5f000000004219f2d303a902f, 0x2d1680000000043cdb4f503c1030, 0x2d76b00000000445ef5ab03c9031, 0x2f57a000000004735393903f1032,
  0x307830000000048e8fb5b0409033, 0x3198c000000004a9cbd7d0421034, 0x32b95000000004c507f9f0439035, 0x33198000000004ce1c0550441036,
  0x343a1000000004e9582770459037, 0x34fa7000000004fb803e30469038, 0x355aa00000000504944990471039, 0x373b900000000531f8827049903a,
  0x39dce0000000057184d2104d103b, 0x3a9d400000000583ace8d04e103c, 0x3afd70000000058cc0f4304e903d, 0x3bbdd0000000059ee90af04f903e,
  0x3e5f2000000005de755a9053103f, 0x3f7fb000000005f9b17cb0549040, 0x4160a0000000062715b590571041, 0x41c0d0000000063029c0f0579042,
  0x428130000000064251d7b0589043, 0x43a1c0000000065d8df9d05a1044, 0x4522800000000681de27505c1045, 0x464310000000069d1a49705d9046] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1044 := certifiedBatch13 [
  0x4763a000000006b8566b905f1047] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1042 := certifiedUsing13 0x301800000000048a05b00c180b (g1043 ++ g1044) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1046 := certifiedBatch13 [
  0x1be5ec000000029e89e0b021101c, 0x1d2a8e00000002bd40121022901d, 0x1d96c400000002c77ccd3023101e, 0x1fb3d200000002faac74d025901f,
  0x2020080000000304e92ff0261020, 0x2164aa00000003239f6150279021, 0x22a94c00000003425592b0291022, 0x2381b80000000356cf08f02a1023,
  0x24c65a0000000375853a502b9024, 0x260afc00000003943b6bb02d1025, 0x267732000000039e7826d02d9026, 0x28944000000003d1a7ce70301027,
  0x29007600000003dbe48990309028, 0x29d8e200000003f05dffd0319029, 0x2a451800000003fa9abaf032102a, 0x2cce5c0000000438071db035102b,
  0x2f57a0000000047573807038102c, 0x30300c0000000489ecf6b039102d, 0x309c42000000049429b1d039902e, 0x3174ae00000004a8a328103a902f,
  0x32b95000000004c75959703c1030, 0x33258600000004d19614903c9031] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1047 := certifiedBatch13 [
  0x3542940000000504c5bc303f1032, 0x36873600000005237bed90409033] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1045 := certifiedUsing13 0x361b00000000051e5d900d980c (g1046 ++ g1047) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1048 := certifiedBatch13 [
  0x2a150000000003f5add00a9809, 0x2c1600000000042720700b180a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1049 := certifiedBatch13 [
  0x3c1e0000000005b2b5700f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1050 := certifiedBatch13 [
  0x3e1f0000000005e428100f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1051 := certifiedBatch13 [
  0x44220000000006787ff011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1052 := certifiedBatch13 [
  0x48240000000006db6530121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1053 := certifiedBatch13 [
  0x4a2500000000070cd7d0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1054 := certifiedBatch13 [
  0x50280000000007a12fb0141812, 0x542a00000000080414f0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1055 := certifiedBatch13 [
  0x5a2d0000000008986cd0169814, 0x623100000000095e3750189815, 0x66330000000009c11c90199816, 0x68340000000009f28f301a1817,
  0x6c36000000000a5574701b1818, 0x6e37000000000a86e7101b9819, 0x7239000000000ae9cc501c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1041 := certifiedUsing13 0x100800000000018b95009a008 ([g1042, g1045] ++ g1048 ++ g1049 ++ g1050 ++ g1051 ++ g1052 ++ g1053 ++ g1054 ++ g1055) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1058 := certifiedBatch13 [
  0x2242c80000000337b89e902d1025, 0x22a43c0000000340ecbcf02d9026, 0x248b80000000036ef154d0301027, 0x24ecf40000000378257330309028,
  0x25afdc000000038a8daff0319029, 0x2611500000000393c1ce5032102a, 0x285a0800000003cafa849035102b, 0x2aa2c00000000402333ad038102c,
  0x2b65a800000004149b779039102d, 0x2bc71c000000041dcf95f039902e, 0x2c8a04000000043037d2b03a902f, 0x2dae60000000044bd42dd03c1030,
  0x2e0fd40000000455084c303c9031, 0x2ff71800000004830ce4103f1032, 0x311b74000000049ea93f30409033, 0x323fd000000004ba459a50421034,
  0x33642c00000004d5e1f570439035, 0x33c5a000000004df1613d0441036, 0x34e9fc00000004fab26ef0459037, 0x35ace4000000050d1aabb0469038,
  0x360e5800000005164eca10471039, 0x37f59c00000005445361f049903a, 0x3a9fc80000000584c036904d103b, 0x3b62b000000005972873504e103c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1059 := certifiedBatch13 [
  0x3bc42400000005a05c91b04e903d, 0x3c870c00000005b2c4ce704f903e, 0x3f313800000005f331a31053103f, 0x405594000000060ecdfe30549040] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1057 := certifiedUsing13 0x30ba00000000049a0f300b180a (g1058 ++ g1059) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1061 := certifiedBatch13 [
  0x1a9400000000027ecb129020101b, 0x1b68a00000000292e9a85021101c, 0x1ca79000000002b11788f022901d, 0x1d11e000000002bb26d3d023101e,
  0x1f257000000002ed734a3025901f, 0x1f8fc000000002f7829510261020, 0x20ceb00000000315b075b0279021, 0x220da00000000333de5650291022,
  0x22e2400000000347fcec102a1023, 0x24213000000003662accb02b9024, 0x256020000000038458ad502d1025, 0x25ca70000000038e67f8302d9026,
  0x27de0000000003c0b46e90301027, 0x28485000000003cac3b970309028, 0x291cf000000003dee24f30319029, 0x29874000000003e8f19a1032102a,
  0x2c052000000004254d5b5035102b, 0x2e83000000000461a91c9038102c, 0x2f57a00000000475c7b25039102d, 0x2fc1f0000000047fd6fd3039902e,
  0x3096900000000493f592f03a902f, 0x31d58000000004b22373903c1030] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1062 := certifiedBatch13 [
  0x323fd000000004bc32be703c9031, 0x34536000000004ee7f34d03f1032, 0x359250000000050cad1570409033] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1060 := certifiedUsing13 0x3528000000000507a5700c180b (g1061 ++ g1062) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1063 := certifiedBatch13 [
  0x3bcd0000000005ac06d00d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1064 := certifiedBatch13 [
  0x427200000000065068300f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1065 := certifiedBatch13 [
  0x44a900000000068733500f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1066 := certifiedBatch13 [
  0x4b4e00000000072b94b011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1067 := certifiedBatch13 [
  0x4fbc0000000007992af0121810, 0x51f30000000007cff610129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1068 := certifiedBatch13 [
  0x58980000000008745770141812, 0x5d060000000008e1edb0151813, 0x63ab0000000009864f10169814, 0x6c87000000000a617b90189815,
  0x70f5000000000acf11d0199816, 0x732c000000000b05dcf01a1817, 0x779a000000000b7373301b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1056 := certifiedUsing13 0x11b80000000001b65900aa009 ([g1057, g1060] ++ g1063 ++ g1064 ++ g1065 ++ g1066 ++ g1067 ++ g1068) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1071 := certifiedBatch13 [
  0x18cc60000000025419c8501c901a, 0x1bd800000000029df432b020101b, 0x1cb6c000000002b30e07f021101c, 0x1e04e000000002d2b4c7d022901d,
  0x1e744000000002dd41b27023101e, 0x20a120000000031202479025901f, 0x211080000000031c8f3230261020, 0x225ea0000000033c35f210279021,
  0x23acc0000000035bdcb1f0291022, 0x248b800000000370f687302a1023, 0x25d9a000000003909d47102b9024, 0x2727c000000003b04406f02d1025,
  0x27972000000003bad0f1902d9026, 0x29c40000000003ef9186b0301027, 0x2a336000000003fa1e7150309028, 0x2b1220000000040f384690319029,
  0x2b81800000000419c5313032102a, 0x2e1dc0000000045912b0f035102b, 0x30ba0000000004986030b038102c, 0x3198c000000004ad7a05f039102d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1070 := certifiedUsing13 0x37b000000000054675500c180b (g1071) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1072 := certifiedBatch13 [
  0x3ea60000000005f2db700d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1073 := certifiedBatch13 [
  0x459c00000000069f41900f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1074 := certifiedBatch13 [
  0x47ee0000000006d8b8f00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1075 := certifiedBatch13 [
  0x4ee40000000007851f1011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1076 := certifiedBatch13 [
  0x53880000000007f80dd0121810, 0x55da0000000008318530129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1077 := certifiedBatch13 [
  0x5cd00000000008ddeb50141812, 0x6174000000000950da10151813, 0x686a0000000009fd4030169814, 0x71b2000000000ae31db0189815,
  0x7656000000000b560c70199816, 0x78a8000000000b8f83d01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1069 := certifiedUsing13 0x12900000000001cbbb00b200a ([g1070] ++ g1072 ++ g1073 ++ g1074 ++ g1075 ++ g1076 ++ g1077) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1079 := certifiedBatch13 [
  0x445800000000068084b00d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1080 := certifiedBatch13 [
  0x4bf000000000073cf4500f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1081 := certifiedBatch13 [
  0x4e7800000000077bc4300f980e, 0x561000000000083833d011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1082 := certifiedBatch13 [
  0x5b200000000008b5d390121810, 0x5da80000000008f4a370129811, 0x65400000000009b11310141812, 0x6a50000000000a2eb2d0151813,
  0x71e8000000000aeb2270169814, 0x7c08000000000be661f0189815, 0x8118000000000c6401b0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1078 := certifiedUsing13 0x14400000000001f67f00c200b (g1079 ++ g1080 ++ g1081 ++ g1082) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1084 := certifiedBatch13 [
  0x556e00000000082980700f180d, 0x584700000000087055100f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1085 := certifiedBatch13 [
  0x60d2000000000944d2f011180f, 0x66840000000009d27c30121810, 0x695d000000000a1950d0129811, 0x71e8000000000aedceb0141812,
  0x779a000000000b7b77f0151813, 0x8025000000000c4ff5d0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1083 := certifiedUsing13 0x16c8000000000236a500da00c (g1084 ++ g1085) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1086 := certifiedBatch13 [
  0x16f7400000000231f79007a006, 0x1a2ec000000002822710082007, 0x2519400000000392c89009a008, 0x2d6e40000000046344100aa009,
  0x31e9c000000004d386900b200a, 0x3b82c000000005c415100c200b, 0x4b7d40000000075502900da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1087 := certifiedBatch13 [
  0x1950000000000276cb00f200d, 0x5d5dc000000009160c900f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1088 := certifiedBatch13 [
  0x1a2800000000028c2d00fa00e, 0x63bf4000000009b66b900fa00e, 0x1cb00000000002cc53011200f, 0x1e600000000002f7170122010,
  0x1f3800000000030c79012a011] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1002 := certifiedUsing13 0x6c00000000000ab10062805 ([g1003, g1022, g1041, g1056, g1069, g1078, g1083] ++ g1086 ++ g1087 ++ g1088) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1090 := certifiedBatch13 [
  0x1239f000000001bdb2b007a006, 0x13710000000001dc6f90082007, 0x1716300000000238a63009a008, 0x19845000000002761ff00aa009,
  0x1abb600000000294dcd00b200a, 0x1d298000000002d256900c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1091 := certifiedBatch13 [
  0x20ceb0000000032e8d300da00c, 0x2473e0000000038ac3d00f200d, 0x25aaf000000003a980b00fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1092 := certifiedBatch13 [
  0x2950200000000405b75011200f, 0x2bbe4000000004433110122010, 0x2cf5500000000461edf012a011, 0x309a8000000004be2490142012] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1089 := certifiedUsing13 0x9b88000000000f5e70062805 (g1090 ++ g1091 ++ g1092) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1096 := certifiedBatch13 [
  0x1f257000000002ecc2ff702d1025, 0x1f7e0800000002f520b5102d9026, 0x213900000000031ef54130301027, 0x219198000000032752f6d0309028,
  0x2242c800000003380e6210319029, 0x229b6000000003406c17b032102a, 0x24aef000000003729e597035102b, 0x26c28000000003a4d09b3038102c,
  0x2773b000000003b58c067039102d, 0x27cc4800000003bde9bc1039902e, 0x287d7800000003cea527503a902f, 0x29874000000003e7be48303c1030,
  0x29dfd800000003f01bfdd03c9031, 0x2b9ad00000000419f089f03f1032, 0x2ca498000000043309aad0409033, 0x2dae60000000044c22cbb0421034,
  0x2eb82800000004653bec90439035, 0x2f10c0000000046d99a230441036, 0x301a880000000486b2c310459037, 0x30cbb800000004976e2e50469038,
  0x312450000000049fcbe3f0471039, 0x32df4800000004c9a0701049903a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1097 := certifiedBatch13 [
  0x354b7000000005043067704d103b, 0x35fca00000000514ebd2b04e103c, 0x365538000000051d4988504e903d, 0x370668000000052e04f3904f903e,
  0x397290000000056894eaf053103f, 0x3a7c580000000581ae0bd0549040, 0x3c375000000005ab8297f0571041] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1095 := certifiedUsing13 0x2c4c00000000042edad00a9809 (g1096 ++ g1097) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1099 := certifiedBatch13 [
  0x1b30f0000000028daca43025901f, 0x1b8dc0000000029672d310261020, 0x1ca43000000002b0c55fb0279021, 0x1dbaa000000002cb17ec50291022,
  0x1e744000000002dca44a102a1023, 0x1f8ab000000002f6f6d6b02b9024, 0x20a12000000003114963502d1025, 0x20fdf0000000031a0f92302d9026,
  0x22ce000000000345ee7c90301027, 0x232ad0000000034eb4ab70309028, 0x23e4700000000360410930319029, 0x244140000000036907381032102a,
  0x266e20000000039dac515035102b, 0x289b0000000003d2516a9038102c, 0x2954a000000003e3ddc85039102d, 0x29b17000000003eca3f73039902e,
  0x2a6b1000000003fe3054f03a902f, 0x2b8180000000041882e1903c1030, 0x2bde5000000004214910703c9031, 0x2dae60000000044d27fad03f1032] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1100 := certifiedBatch13 [
  0x2ec4d000000004677a8770409033, 0x2fdb400000000481cd1410421034, 0x30f1b0000000049c1fa0b0439035, 0x314e8000000004a4e5cf90441036,
  0x3264f000000004bf385c30459037, 0x331e9000000004d0c4b9f0469038, 0x337b6000000004d98ae8d0471039] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1098 := certifiedUsing13 0x2e6800000000046317700b180a (g1099 ++ g1100) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1102 := certifiedBatch13 [
  0x168b40000000021ddaddb01c901a, 0x1950000000000260fcc75020101b, 0x1a1a8000000002742b0a1021101c, 0x1b4a400000000290f06e3022901d,
  0x1baf80000000029a878f9023101e, 0x1da9c000000002ca7b367025901f, 0x1e0f0000000002d41257d0261020, 0x1f3ec000000002f0d7bbf0279021,
  0x206e80000000030d9d2010291022, 0x2139000000000320cb62d02a1023, 0x2268c0000000033d90c6f02b9024, 0x239880000000035a562b102d1025,
  0x23fdc00000000363ed4c702d9026, 0x25f8000000000393e0f350301027, 0x265d40000000039d7814b0309028, 0x2727c000000003b0a65770319029,
  0x278d0000000003ba3d78d032102a, 0x29ec8000000003f3c8411035102b, 0x2c4c00000000042d53095038102c, 0x2d16800000000440814c1039102d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1101 := certifiedUsing13 0x32a00000000004cb90b00c180b (g1102) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1103 := certifiedBatch13 [
  0x28140000000003c66190099808] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1104 := certifiedBatch13 [
  0x38f400000000056846900d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1105 := certifiedBatch13 [
  0x3f48000000000604fc700f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1106 := certifiedBatch13 [
  0x416400000000063939100f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1107 := certifiedBatch13 [
  0x47b80000000006d5eef011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1108 := certifiedBatch13 [
  0x4bf000000000073e6830121810, 0x4e0c000000000772a4d0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1109 := certifiedBatch13 [
  0x546000000000080f5ab0141812, 0x5898000000000877d3f0151813, 0x5eec00000000091489d0169814, 0x675c0000000009e57c50189815,
  0x6b94000000000a4df590199816, 0x6db0000000000a8232301a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1094 := certifiedUsing13 0x10e00000000001a1e50082007 ([g1095, g1098, g1101] ++ g1103 ++ g1104 ++ g1105 ++ g1106 ++ g1107 ++ g1108 ++ g1109) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1111 := certifiedBatch13 [
  0x349a4000000004fe1df00a9809] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1112 := certifiedBatch13 [
  0x371b80000000053c76d00b180a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1113 := certifiedBatch13 [
  0x3c1e0000000005b928900c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1114 := certifiedBatch13 [
  0x43a1c0000000067433300d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1115 := certifiedBatch13 [
  0x4b2580000000072f3dd00f180d, 0x4da6c0000000076d96b00f980e, 0x552a800000000828a15011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1116 := certifiedBatch13 [
  0x5a2d0000000008a55310121810, 0x5cae4000000008e3abf0129811, 0x643200000000099eb690141812, 0x6934800000000a1b6850151813,
  0x70b8400000000ad672f0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1110 := certifiedUsing13 0x140a0000000001f2c7009a008 (g1111 ++ g1112 ++ g1113 ++ g1114 ++ g1115 ++ g1116) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1118 := certifiedBatch13 [
  0x3ce88000000005cd61100b180a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1119 := certifiedBatch13 [
  0x42720000000006578dd00c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1120 := certifiedBatch13 [
  0x4ac0400000000726d0f00d980c, 0x530e8000000007f614100f180d, 0x55d340000000083b2a700f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1121 := certifiedBatch13 [
  0x5e2180000000090a6d9011180f, 0x63ab0000000009949a50121810, 0x666fc000000009d9b0b0129811, 0x6ebe000000000aa8f3d0141812,
  0x7447800000000b332090151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1117 := certifiedUsing13 0x1626000000000228b300aa009 (g1118 ++ g1119 ++ g1120 ++ g1121) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1123 := certifiedBatch13 [
  0x459c0000000006a6c0700c180b, 0x4e4f8000000007801fd00d980c, 0x1037e8c00000018d8696100d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1124 := certifiedBatch13 [
  0x57030000000008597f300f180d, 0x140f2440000001eca050100f180d, 0x59e98000000008a1f4500f980e, 0x156e16c00000020e9737100f980e,
  0x629d00000000097b53b011180f, 0x686a000000000a0c3df0121810, 0x6b50800000000a54b310129811, 0x7404000000000b2e1270141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1122 := certifiedUsing13 0x1734000000000243a900b200a (g1123 ++ g1124) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1125 := certifiedBatch13 [
  0x20ba700000000329abb0082007, 0x2e5f9000000004816c3009a008, 0x38c9d000000005884ab00aa009, 0x3e64300000000615d6300b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1126 := certifiedBatch13 [
  0x19500000000002799500c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1127 := certifiedBatch13 [
  0x4a6370000000074525b00c200b, 0x1c7a0000000002ca7700da00c, 0x5e5c90000000093eaa300da00c, 0x1fa400000000031b5900f200d,
  0x74b5300000000b74d8300f200d, 0x20b20000000003364f00fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1093 := certifiedUsing13 0x8700000000000d7b007a806 ([g1094, g1110, g1117, g1122] ++ g1125 ++ g1126 ++ g1127) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1129 := certifiedBatch13 [
  0x1e9f0000000002f56f10082007, 0x245cd0000000038808b009a008] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1130 := certifiedBatch13 [
  0x2830b000000003e9c4700aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1131 := certifiedBatch13 [
  0x2a1aa0000000041aa2500b200a, 0x2dee80000000047c5e100c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1132 := certifiedBatch13 [
  0x33ac50000000050ef7b00da00c, 0x396a2000000005a191500f200d, 0x3b541000000005d26f300fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1128 := certifiedUsing13 0xf4f800000000186ef007a806 (g1129 ++ g1130 ++ g1131 ++ g1132) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1135 := certifiedBatch13 [
  0x381c00000000055643500a9809] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1136 := certifiedBatch13 [
  0x3ac8000000000598e8f00b180a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1137 := certifiedBatch13 [
  0x402000000000061e34300c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1138 := certifiedBatch13 [
  0x48240000000006e625100d980c, 0x50280000000007ae15f00f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1139 := certifiedBatch13 [
  0x52d40000000007f0bb900f980e, 0x5ad80000000008b8ac7011180f, 0x603000000000093df7b0121810, 0x62dc0000000009809d50129811,
  0x6ae0000000000a488e30141812, 0x7038000000000acdd970151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1134 := certifiedUsing13 0x15600000000002152d009a008 (g1135 ++ g1136 ++ g1137 ++ g1138 ++ g1139) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1141 := certifiedBatch13 [
  0x40f8000000000633d1b00b180a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1142 := certifiedBatch13 [
  0x46e00000000006c785f00c180b, 0xd049a000000013ea197100c180b, 0x4fbc0000000007a514500d980c, 0x10836600000001952d34900d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1143 := certifiedBatch13 [
  0x5898000000000882a2b00f180d, 0x146c8200000001f61b7e900f180d, 0x5b8c0000000008cc7cd00f980e, 0x15d1d60000000218b9bd900f980e,
  0x64680000000009aa0b3011180f, 0x6a50000000000a3dbf70121810, 0x6d44000000000a879990129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1140 := certifiedUsing13 0x17a000000000024ed100aa009 (g1141 ++ g1142 ++ g1143) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1145 := certifiedBatch13 [
  0x4a4000000000071c2ed00c180b, 0xda34c000000014e2c98300c180b, 0x53880000000008048bf00d980c, 0x114cb400000001a8f0f8b00d980c,
  0x5cd00000000008ece9100f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1146 := certifiedBatch13 [
  0x15657c000000020e99b6b00f180d, 0x5fe800000000093a5d700f980e, 0x16dbd40000000232e843b00f980e, 0x6930000000000a22ba9011180f,
  0x6f60000000000abda350121810, 0x7278000000000b0b17b0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1144 := certifiedUsing13 0x18c000000000026ba300b200a (g1145 ++ g1146) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1147 := certifiedBatch13 [
  0x31770000000004d0f81009a008, 0x3c930000000005e9f7900aa009, 0x428d00000000068146100b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1148 := certifiedBatch13 [
  0x1b000000000002a54700c200b, 0x4f590000000007c580900c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1149 := certifiedBatch13 [
  0x1e600000000002fbbd00da00c, 0x64a70000000009e1e2100da00c, 0x21c00000000003523300f200d, 0x7c7d000000000c3f1c100f200d,
  0x22e000000000036f0500fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1133 := certifiedUsing13 0x9000000000000e690082807 ([g1134, g1140, g1144] ++ g1147 ++ g1148 ++ g1149) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1151 := certifiedBatch13 [
  0x2974b00000000409073009a008] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1152 := certifiedBatch13 [
  0x2dd1d00000000478b4f00aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1153 := certifiedBatch13 [
  0x30006000000004b08bd00b200a, 0x345d80000000052039900c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1154 := certifiedBatch13 [
  0x3ae93000000005c7be300da00c, 0x4174e0000000066f42d00f200d, 0x43a37000000006a719b00fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1150 := certifiedUsing13 0x11748000000001beb70082807 (g1151 ++ g1152 ++ g1153 ++ g1154) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1157 := certifiedBatch13 [
  0x4d2680000000076723900b180a, 0xcf738600000013e52f9300b180a, 0x542a0000000008176e500c180b, 0xf7576e00000017c4d40b00c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1158 := certifiedBatch13 [
  0x5eaf40000000091fde700d980c, 0x139c0920000001e3990d300d980c, 0x6934800000000a284e900f180d, 0x1840da60000002574a1b300f180d,
  0x6cb6400000000a8073f00f980e, 0x19e92e20000002809ba0300f980e, 0x773b800000000b88e41011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1156 := certifiedUsing13 0x1c0e0000000002c12b00aa009 (g1157 ++ g1158) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1159 := certifiedBatch13 [
  0x47ee90000000070efe300aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1160 := certifiedBatch13 [
  0x1d640000000002e39100b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1161 := certifiedBatch13 [
  0x4f077000000007c395b00b200a, 0x20100000000003285d00c200b, 0x5e39b0000000094691300c200b, 0x241200000000038f8f00da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1162 := certifiedBatch13 [
  0x7786500000000bcb89b00da00c, 0x28140000000003f6c100f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1155 := certifiedUsing13 0xab00000000001133009a808 ([g1156] ++ g1159 ++ g1160 ++ g1161 ++ g1162) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1164 := certifiedBatch13 [
  0x40ec30000000065eb3700aa009, 0x4403a000000006ae3f500b200a, 0x4a3280000000074d57100c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1165 := certifiedBatch13 [
  0x5378d0000000083bfab00da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1163 := certifiedUsing13 0x18bb80000000027c5f009a808 (g1164 ++ g1165) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1167 := certifiedBatch13 [
  0x207c0000000003338500b200a, 0x575910000000089a75700b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1168 := certifiedBatch13 [
  0x237000000000037fc100c200b, 0x6824d00000000a4746f00c200b, 0x27de0000000003f21b00da00c, 0x841b300000000d11f9700da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1166 := certifiedUsing13 0xbd0000000000130f00aa809 (g1167 ++ g1168) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1169 := certifiedBatch13 [
  0x6b28000000000a7cf0052804] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1170 := certifiedBatch13 [
  0x1e4980000000030d6700aa809, 0xc6000000000013fd00b280a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1171 := certifiedBatch13 [
  0x214680000000035b7f00b280a, 0xd8000000000015d900c280b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g897 := certifiedUsing13 0x480000000000077004b003 ([g898, g1002, g1089, g1093, g1128, g1133, g1150, g1155, g1163, g1166] ++ g1169 ++ g1170 ++ g1171) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1174 := certifiedBatch13 [
  0xd7dc000000001496dd007a006, 0xe6400000000016025f0082007, 0x1116c000000001a44e5009a008, 0x12e34000000001d1be900aa009,
  0x13c98000000001e876b00b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1175 := certifiedBatch13 [
  0x1596000000000215e6f00c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1176 := certifiedBatch13 [
  0x1848c0000000025a0f500da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1177 := certifiedBatch13 [
  0x1afb80000000029e37b00f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1178 := certifiedBatch13 [
  0x1be1c000000002b4efd00fa00e, 0x1e948000000002f9183011200f, 0x20610000000003268870122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1179 := certifiedBatch13 [
  0x214740000000033d409012a011, 0x23fa00000000038168f0142012] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1173 := certifiedUsing13 0x7320000000000b5c10062805 (g1174 ++ g1175 ++ g1176 ++ g1177 ++ g1178 ++ g1179) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1182 := certifiedBatch13 [
  0x40ed2c000000062a372100b180a, 0x46d43000000006bd06ad00c180b, 0x4faeb600000007993dff00d980c, 0x58893c0000000875755100f180d,
  0x5b7cbe00000008bedd1700f980e, 0x645744000000099b1469011180f, 0x6a3e480000000a2de3f50121810, 0x6d31ca0000000a774bbb0129811,
  0x760c500000000b53830d0141812, 0x7bf3540000000be652990151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1183 := certifiedBatch13 [
  0x84cdda0000000cc289eb0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1181 := certifiedUsing13 0x179c10000000024b3e300aa009 (g1182 ++ g1183) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1184 := certifiedBatch13 [
  0x11fd0000000001bc0350082007] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1185 := certifiedBatch13 [
  0x155c700000000211f37009a008] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1186 := certifiedBatch13 [
  0x18bbe00000000267e3900b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1187 := certifiedBatch13 [
  0x1afb8000000002a12e500c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1188 := certifiedBatch13 [
  0x1e5af000000002f71e700da00c, 0x21ba60000000034d0e900f200d, 0x22da300000000369b3f00fa00e, 0x2639a000000003bfa41011200f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1180 := certifiedUsing13 0x8fe8000000000e52b007a806 ([g1181] ++ g1184 ++ g1185 ++ g1186 ++ g1187 ++ g1188) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1191 := certifiedBatch13 [
  0x3ea8c000000005f2777f00b180a, 0x445b000000000680177300c180b, 0x4ce6600000000754876100d980c, 0x5571c00000000828f74f00f180d,
  0x584ae0000000086fc74900f980e, 0x60d64000000009443737011180f, 0x66888000000009d1d72b0121810, 0x6961a00000000a18a7250129811,
  0x71ed000000000aed17130141812, 0x779f400000000b7ab7070151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1192 := certifiedBatch13 [
  0x802aa00000000c4f26f50169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1190 := certifiedUsing13 0x16c90000000002367fd009a008 (g1191 ++ g1192) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1194 := certifiedBatch13 [
  0x45414000000006970ecb00b180a, 0x4b8d000000000733fe4f00c180b, 0x54fea0000000081f659500d980c, 0x5e7040000000090accdb00f180d,
  0x6196200000000959449d00f980e, 0x6b07c00000000a44abe3011180f, 0x7153800000000ae19b670121810, 0x7479600000000b3013290129811,
  0x7deb000000000c1b7a6f0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1195 := certifiedBatch13 [
  0x8436c00000000cb869f30151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1193 := certifiedUsing13 0x192f000000000273be100aa009 (g1194 ++ g1195) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1196 := certifiedBatch13 [
  0x1a620000000002925d300b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1197 := certifiedBatch13 [
  0x1cc80000000002cf9b700c200b, 0x206100000000032b78d00da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1198 := certifiedBatch13 [
  0x23fa00000000038756300f200d, 0x252d0000000003a5f5500fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1189 := certifiedUsing13 0x9980000000000f4f90082807 ([g1190, g1193] ++ g1196 ++ g1197 ++ g1198) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1200 := certifiedBatch13 [
  0x1de7d000000002ed3db00aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1201 := certifiedBatch13 [
  0x1f54600000000311ca100b200a, 0x222d80000000035ae2d00c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1202 := certifiedBatch13 [
  0x26733000000003c887f00da00c, 0x2ab8e000000004362d100f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1199 := certifiedUsing13 0xb6480000000012463009a808 (g1200 ++ g1201 ++ g1202) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1203 := certifiedBatch13 [
  0x5ff000000000096250052804] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1204 := certifiedBatch13 [
  0xc97800000000143ff00aa809, 0xd31000000000153cd00b280a, 0xe640000000001736900c280b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1172 := certifiedUsing13 0x4cc00000000007e7004b003 ([g1173, g1180, g1189, g1199] ++ g1203 ++ g1204) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1209 := certifiedBatch13 [
  0x1e679800000002dadf1b90291022, 0x1f257000000002ecce98502a1023, 0x2042340000000307b5d3702b9024, 0x215ef800000003229d0e902d1025,
  0x21bde4000000032b94ccf02d9026, 0x23988000000003586b84d0301027, 0x23f76c0000000361634330309028, 0x24b544000000037352bff0319029,
  0x251430000000037c4a7e5032102a, 0x274db800000003b218f49035102b, 0x29874000000003e7e76ad038102c, 0x2a451800000003f9d6e79039102d,
  0x2aa4040000000402cea5f039902e, 0x2b61dc0000000414be22b03a902f, 0x2c7ea0000000042fa55dd03c1030, 0x2cdd8c00000004389d1c303c9031,
  0x2eb828000000046573d4103f1032, 0x2fd4ec00000004805b0f30409033, 0x30f1b0000000049b424a50421034, 0x320e7400000004b6298570439035,
  0x326d6000000004bf2143d0441036, 0x338a2400000004da087ef0459037] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1210 := certifiedBatch13 [
  0x3447fc00000004ebf7fbb0469038, 0x34a6e800000004f4efba10471039, 0x3681840000000521c671f049903a, 0x3919f800000005608ca6904d103b,
  0x39d7d000000005727c23504e103c, 0x3a36bc000000057b73e1b04e903d, 0x3af494000000058d635e704f903e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1208 := certifiedUsing13 0x2f7600000000047bdf300d980c (g1209 ++ g1210) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1212 := certifiedBatch13 [
  0x1a5e000000000279eb163020101b, 0x1b30f0000000028de25d7021101c, 0x1c6d5800000002abd5485022901d, 0x1cd6d000000002b5d0ebf023101e,
  0x1ee62800000002e7bb1e1025901f, 0x1f4fa000000002f1b6c1b0261020, 0x208c08000000030fa9ac90279021, 0x21c870000000032d9c9770291022,
  0x229b60000000034193deb02a1023, 0x23d7c8000000035f86c9902b9024, 0x251430000000037d79b4702d1025, 0x257da800000003877558102d9026,
  0x278d0000000003b95f8a30301027, 0x27f67800000003c35b2dd0309028, 0x28c96800000003d7527510319029, 0x2932e000000003e14e18b032102a,
  0x2babb0000000041d33ee7035102b, 0x2e2480000000045919c43038102c, 0x2ef770000000046d110b7039102d, 0x2f60e800000004770caf1039902e,
  0x3033d8000000048b03f6503a902f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1213 := certifiedBatch13 [
  0x31704000000004a8f6e1303c1030, 0x31d9b800000004b2f284d03c9031] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1211 := certifiedUsing13 0x34bc0000000004fdd1d00f180d (g1212 ++ g1213) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1215 := certifiedBatch13 [
  0x1b3f00000000028f68355020101b, 0x1c18f800000002a40cc01021101c, 0x1d5fec00000002c303903022901d, 0x1dcce800000002cd55d59023101e,
  0x1fedd40000000300f1307025901f, 0x205ad0000000030b4375d0261020, 0x21a1c4000000032a3a45f0279021, 0x22e8b80000000349311610291022,
  0x23c2b0000000035dd5a0d02a1023, 0x2509a4000000037ccc70f02b9024, 0x265098000000039bc341102d1025, 0x26bd9400000003a61586702d9026,
  0x28de8000000003d9b0e150301027, 0x294b7c00000003e40326b0309028, 0x2a257400000003f8a7b170319029, 0x2a92700000000402f9f6d032102a,
  0x2d20580000000440e7971035102b, 0x2fae40000000047ed5375038102c, 0x308838000000049379c21039102d, 0x30f534000000049dcc077039902e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1214 := certifiedUsing13 0x367e00000000052922b00f980e (g1215) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1216 := certifiedBatch13 [
  0x26ac0000000003a34ad00b180a, 0x2a300000000003f9ec900c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1217 := certifiedBatch13 [
  0x3bc40000000005ab155011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1218 := certifiedBatch13 [
  0x3f48000000000601b710121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1219 := certifiedBatch13 [
  0x410a00000000062d07f0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1220 := certifiedBatch13 [
  0x46500000000006aefa90141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1221 := certifiedBatch13 [
  0x49d40000000007059c50151813, 0x4f1a0000000007878ef0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1222 := certifiedBatch13 [
  0x5622000000000834d270189815, 0x59a600000000088b7430199816, 0x5b680000000008b6c5101a1817, 0x5eec00000000090d66d01b1818,
  0x60ae000000000938b7b01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1223 := certifiedBatch13 [
  0x643200000000098f59701c981a, 0x7080000000000abe8f9020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1207 := certifiedUsing13 0xe1000000000015a87007a006 ([g1208, g1211, g1214] ++ g1216 ++ g1217 ++ g1218 ++ g1219 ++ g1220 ++ g1221 ++ g1222 ++ g1223) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1226 := certifiedBatch13 [
  0x1d880000000002c5d4ff502a1023, 0x1e960000000002df55c0702b9024, 0x1fa40000000002f8d681902d1025, 0x1ffe00000000030156c1f02d9026,
  0x21c000000000032bd803d0301027, 0x221a000000000334584430309028, 0x22ce00000000034558c4f0319029, 0x232800000000034dd9055032102a,
  0x2544000000000380da879035102b, 0x27600000000003b3dc09d038102c, 0x28140000000003c4dc8a9039102d, 0x286e0000000003cd5ccaf039902e,
  0x29220000000003de5d4bb03a902f, 0x2a300000000003f7de0cd03c1030, 0x2a8a0000000004005e4d303c9031, 0x2c4c00000000042adf8f103f1032,
  0x2d5a000000000444605030409033, 0x2e6800000000045de11150421034, 0x2f7600000000047761d270439035, 0x2fd000000000047fe212d0441036,
  0x30de00000000049962d3f0459037, 0x31920000000004aa6354b0469038] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1227 := certifiedBatch13 [
  0x31ec0000000004b2e39510471039, 0x33ae0000000004dd64d6f049903a, 0x3624000000000518e699904d103b, 0x36d8000000000529e71a504e103c,
  0x3732000000000532675ab04e903d, 0x37e600000000054367db704f903e, 0x3a5c00000000057ee99e1053103f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1225 := certifiedUsing13 0x2d0000000000044020300c180b (g1226 ++ g1227) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1229 := certifiedBatch13 [
  0x1950000000000260b97ef020101b, 0x1a1a800000000273e5a33021101c, 0x1b4a400000000290a7d99022901d, 0x1baf80000000029a3debb023101e,
  0x1da9c000000002ca2c465025901f, 0x1e0f0000000002d3c25870261020, 0x1f3ec000000002f0848ed0279021, 0x206e80000000030d46c530291022,
  0x213900000000032072e9702a1023, 0x2268c0000000033d351fd02b9024, 0x2398800000000359f756302d1025, 0x23fdc000000003638d68502d9026,
  0x25f80000000003937bc2f0301027, 0x265d40000000039d11d510309028, 0x2727c000000003b03df950319029, 0x278d0000000003b9d40b7032102a,
  0x29ec8000000003f358783035102b, 0x2c4c00000000042cdce4f038102c, 0x2d1680000000044009093039102d, 0x2d7bc000000004499f1b5039902e,
  0x2e4640000000045ccb3f903a902f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1230 := certifiedBatch13 [
  0x2f760000000004798d75f03c1030] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1228 := certifiedUsing13 0x32a00000000004cb09100d980c (g1229 ++ g1230) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1231 := certifiedBatch13 [
  0x27600000000003b537500a9809] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1232 := certifiedBatch13 [
  0x29400000000003e384f00b180a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1233 := certifiedBatch13 [
  0x3840000000000555f1f00f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1234 := certifiedBatch13 [
  0x3a200000000005843f900f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1235 := certifiedBatch13 [
  0x3fc000000000060f287011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1236 := certifiedBatch13 [
  0x438000000000066bc3b0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1237 := certifiedBatch13 [
  0x456000000000069a1150129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1238 := certifiedBatch13 [
  0x4b00000000000724fa30141812, 0x4ec00000000007819570151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1239 := certifiedBatch13 [
  0x546000000000080c7e50169814, 0x5be00000000008c5b4d0189815, 0x5fa00000000009225010199816, 0x61800000000009509db01a1817,
  0x65400000000009ad38f01b1818, 0x67200000000009db86901b9819, 0x6ae0000000000a3821d01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1224 := certifiedUsing13 0xf000000000001726d0082007 ([g1225, g1228] ++ g1231 ++ g1232 ++ g1233 ++ g1234 ++ g1235 ++ g1236 ++ g1237 ++ g1238 ++ g1239) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1242 := certifiedBatch13 [
  0x17610000000002320ac89020101b, 0x181c080000000243be865021101c, 0x193494000000025e4c22f022901d, 0x19921800000002672601d023101e,
  0x1b65ac0000000293675c3025901f, 0x1bc330000000029c413b10261020, 0x1cdbbc00000002b6ced7b0279021, 0x1df44800000002d15c7450291022,
  0x1eaf5000000002e31032102a1023, 0x1fc7dc00000002fd9dceb02b9024, 0x20e06800000003182b6b502d1025, 0x213dec0000000321054a302d9026,
  0x231180000000034d46a490301027, 0x236f040000000356208370309028, 0x242a0c0000000367d44130319029, 0x2487900000000370ae201032102a,
  0x26b8a800000003a5c9595035102b, 0x28e9c000000003dae4929038102c, 0x29a4c800000003ec98505039102d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1243 := certifiedBatch13 [
  0x2a024c00000003f5722f3039902e, 0x2abd54000000040725ecf03a902f, 0x2bd5e00000000421b389903c1030, 0x2c3364000000042a8d68703c9031] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1241 := certifiedUsing13 0x2ec200000000046cef700a9809 (g1242 ++ g1243) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1245 := certifiedBatch13 [
  0x14aa5000000001f0a172701b1018, 0x150c4800000001f9e9d9101b9019, 0x15d038000000020c7aa6501c901a, 0x187e00000000024d7574b020101b,
  0x1941f000000002600641f021101c, 0x1a67d8000000027bdf75d022901d, 0x1ac9d0000000028527dc7023101e, 0x1cb3a800000002b391dd9025901f,
  0x1d15a000000002bcda4430261020, 0x1e3b8800000002d8b37810279021, 0x1f617000000002f48cabf0291022, 0x20256000000003071d79302a1023,
  0x214b480000000322f6ad102b9024, 0x227130000000033ecfe0f02d1025, 0x22d32800000003481847902d9026, 0x24bd0000000003768248b0301027,
  0x251ef8000000037fcaaf50309028, 0x25e2e800000003925b7c90319029, 0x2644e0000000039ba3e33032102a, 0x2890b000000003d3564af035102b,
  0x2adc80000000040b08b2b038102c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1244 := certifiedUsing13 0x30fc0000000004a433500b180a (g1245) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1246 := certifiedBatch13 [
  0x3570000000000512bb100c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1247 := certifiedBatch13 [
  0x3c1e0000000005b886b00d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1248 := certifiedBatch13 [
  0x42cc00000000065e52500f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1249 := certifiedBatch13 [
  0x450600000000069596300f980e, 0x4bb400000000073b61d011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1250 := certifiedBatch13 [
  0x50280000000007a9e990121810, 0x52620000000007e12d70129811, 0x5910000000000886f910141812, 0x5d840000000008f580d0151813,
  0x643200000000099b4c70169814, 0x6d1a000000000a785bf0189815, 0x718e000000000ae6e3b0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1240 := certifiedUsing13 0x11d00000000001ba1f009a008 ([g1241, g1244] ++ g1246 ++ g1247 ++ g1248 ++ g1249 ++ g1250) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1252 := certifiedBatch13 [
  0x3624000000000524a7900b180a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1253 := certifiedBatch13 [
  0x3b1000000000059f22500c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1254 := certifiedBatch13 [
  0x4272000000000656da700d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1255 := certifiedBatch13 [
  0x49d400000000070e92900f180d, 0x4c4a00000000074bcff00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1256 := certifiedBatch13 [
  0x53ac000000000803881011180f, 0x589800000000087e02d0121810, 0x5b0e0000000008bb4030129811, 0x6270000000000972f850141812,
  0x675c0000000009ed7310151813, 0x6ebe000000000aa52b30169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1251 := certifiedUsing13 0x13b00000000001e9eb00aa009 (g1252 ++ g1253 ++ g1254 ++ g1255 ++ g1256) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1258 := certifiedBatch13 [
  0x3de00000000005e555f00c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1259 := certifiedBatch13 [
  0x459c0000000006a604500d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1260 := certifiedBatch13 [
  0x4d58000000000766b2b00f180d, 0x4fec0000000007a6ecd00f980e, 0x57a80000000008679b3011180f, 0x5cd00000000008e80f70121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1261 := certifiedBatch13 [
  0x5f640000000009284990129811, 0x67200000000009e8f7f0141812, 0x6c48000000000a696c30151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1257 := certifiedUsing13 0x14a0000000000201d100b200a (g1258 ++ g1259 ++ g1260 ++ g1261) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1263 := certifiedBatch13 [
  0x4bf000000000074458100d980c, 0x5460000000000816f2f00f180d, 0x573000000000085d26900f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1264 := certifiedBatch13 [
  0x5fa000000000092fc17011180f, 0x65400000000009bc28b0121810, 0x6810000000000a025c50129811, 0x7080000000000ad4f730141812,
  0x7620000000000b615e70151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1262 := certifiedUsing13 0x16800000000002319d00c200b (g1263 ++ g1264) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1265 := certifiedBatch13 [
  0x198480000000027414b007a006, 0x1d178000000002cdb330082007, 0x29388000000003fe67b009a008, 0x327a8000000004e76a300aa009,
  0x3775800000000564e1b00b200a, 0x421f800000000671bd300c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1266 := certifiedBatch13 [
  0x19500000000002794f00da00c, 0x53e0800000000831d5b00da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1267 := certifiedBatch13 [
  0x1c200000000002c10100f200d, 0x67bd800000000a27b3b00f200d, 0x1d100000000002d8e700fa00e, 0x6ed4800000000adaf0b00fa00e,
  0x1fe000000000032099011200f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1206 := certifiedUsing13 0x7800000000000bf30062805 ([g1207, g1224, g1240, g1251, g1257, g1262] ++ g1265 ++ g1266 ++ g1267) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1269 := certifiedBatch13 [
  0x14406000000001f2221007a006, 0x159a0000000002147cb0082007, 0x19a6e0000000027b8c9009a008] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1270 := certifiedBatch13 [
  0x1c5a2000000002c041d00aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1271 := certifiedBatch13 [
  0x1db3c000000002e29c700b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1272 := certifiedBatch13 [
  0x206700000000032751b00c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1273 := certifiedBatch13 [
  0x2473e0000000038e61900da00c, 0x2880c000000003f571700f200d, 0x29da600000000417cc100fa00e, 0x2de740000000047edbf011200f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1268 := certifiedUsing13 0xacd000000000112d50062805 (g1269 ++ g1270 ++ g1271 ++ g1272 ++ g1273) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1277 := certifiedBatch13 [
  0x12c96000000001c36fcf901b1018, 0x13227000000001cbdff4f01b9019, 0x13d49000000001dcc03fb01c901a, 0x1644000000000217d1455020101b,
  0x16f6200000000228b1901021101c, 0x180150000000024202003022901d, 0x185a60000000024a72259023101e, 0x1a17b00000000274a2e07025901f,
  0x1a70c0000000027d1305d0261020, 0x1b7bf000000002966375f0279021, 0x1c872000000002afb3e610291022, 0x1d394000000002c09430d02a1023,
  0x1e447000000002d9e4a0f02b9024, 0x1f4fa000000002f33511102d1025, 0x1fa8b000000002fba536702d9026, 0x2166000000000325d5f150301027,
  0x21bf10000000032e4616b0309028, 0x227130000000033f266170319029, 0x22ca4000000003479686d032102a, 0x24e0a0000000037a37671035102b,
  0x26f70000000003acd8475038102c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1276 := certifiedUsing13 0x2c8800000000043812b0099808 (g1277) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1278 := certifiedBatch13 [
  0x31380000000004acd6700a9809] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1279 := certifiedBatch13 [
  0x33900000000004e738500b180a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1280 := certifiedBatch13 [
  0x384000000000055bfc100c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1281 := certifiedBatch13 [
  0x3f4800000000060b21b00d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1282 := certifiedBatch13 [
  0x46500000000006ba47500f180d, 0x48a80000000006f4a9300f980e, 0x4fb00000000007a3ced011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1283 := certifiedBatch13 [
  0x54600000000008189290121810, 0x56b8000000000852f470129811, 0x5dc00000000009021a10141812, 0x6270000000000976ddd0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1275 := certifiedUsing13 0x12c00000000001d30f0082007 ([g1276] ++ g1278 ++ g1279 ++ g1280 ++ g1281 ++ g1282 ++ g1283) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1285 := certifiedBatch13 [
  0x3a728000000005947bd00a9809, 0x95dbac0000000e4c7d4500a9809] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1286 := certifiedBatch13 [
  0x3d3b0000000005da2a700b180a, 0xa4a4d40000000fba520d00b180a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1287 := certifiedBatch13 [
  0x42cc00000000066587b00c180b, 0xc44d8400000012ca3e9500c180b, 0x4b2580000000073693900d980c, 0xf9027c00000017e4c8cd00d980c,
  0x537f0000000008079f700f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1288 := certifiedBatch13 [
  0x133fa940000001d9c1bed00f180d, 0x564780000000084d4e100f980e, 0x14906dc0000001fa6b99d00f980e, 0x5ea100000000091e59f011180f,
  0x64320000000009a9b730121810, 0x66fa8000000009ef65d0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1284 := certifiedUsing13 0x164400000000022d75009a008 (g1285 ++ g1286 ++ g1287 ++ g1288) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1290 := certifiedBatch13 [
  0x43ad00000000067c21300b180a, 0xb5f98c000000116d993100b180a, 0x49d40000000007168f700c180b, 0xd8f75c00000014d2455900c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1291 := certifiedBatch13 [
  0x530e8000000007fe34d00d980c, 0x11338a40000001a7a0ef100d980c, 0x5c490000000008e5da300f180d, 0x15465cc00000020cf949100f180d,
  0x5f5c80000000093311500f980e, 0x16ba9440000002312b20100f980e, 0x6897000000000a1ab6b011180f, 0x6ebe000000000ab524f0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1289 := certifiedUsing13 0x189c000000000269b900aa009 (g1290 ++ g1291) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1292 := certifiedBatch13 [
  0x245d600000000388ed10082007] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1293 := certifiedBatch13 [
  0x3386a000000005091e9009a008, 0x3f1920000000062eea100aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1294 := certifiedBatch13 [
  0x19c8000000000287db00b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1295 := certifiedBatch13 [
  0x4552e000000006cd1c900b200a, 0x1c200000000002c41f00c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1296 := certifiedBatch13 [
  0x52a76000000008201b100c200b, 0x1fa400000000031e8500da00c, 0x68d8a00000000a5518900da00c, 0x2328000000000378eb00f200d,
  0x81ace00000000ccde2900f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1274 := certifiedUsing13 0x9600000000000f11007a806 ([g1275, g1284, g1289] ++ g1292 ++ g1293 ++ g1294 ++ g1295 ++ g1296) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1298 := certifiedBatch13 [
  0x220600000000034e8b30082007] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1299 := certifiedBatch13 [
  0x28672000000003f2641009a008] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1300 := certifiedBatch13 [
  0x2ca7e0000000045f9f500aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1301 := certifiedBatch13 [
  0x2ec84000000004963cf00b200a, 0x330900000000050378300c200b, 0x396a2000000005a751100da00c, 0x3fcb40000000064b29f00f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1297 := certifiedUsing13 0x11030000000001b4ed007a806 (g1298 ++ g1299 ++ g1300 ++ g1301) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1304 := certifiedBatch13 [
  0x3e580000000005f6fff00a9809, 0x9fd9400000000f48efd700a9809] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1305 := certifiedBatch13 [
  0x41500000000006417cd00b180a, 0xaf9ec000000010cfff6f00b180a, 0x47400000000006d676900c180b, 0xd163c00000001415fc4700c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1306 := certifiedBatch13 [
  0x50280000000007b5ed300d980c, 0x1099c40000000198aa1af00d980c, 0x591000000000089563d00f180d, 0x14882c00000001fa6e00f00f180d,
  0x5c080000000008dfe0b00f980e, 0x15ef64000000021d5889f00f980e, 0x64f00000000009bf575011180f, 0x6ae0000000000a545110121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1303 := certifiedUsing13 0x17c0000000000253e7009a008 (g1304 ++ g1305 ++ g1306) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1308 := certifiedBatch13 [
  0x48300000000006ee9f100b180a, 0xc21b4000000012a14b7b00b180a, 0x4ec0000000000793b3d00c180b, 0xe76e400000001641e03300c180b,
  0x589800000000088b52f00d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1309 := certifiedBatch13 [
  0x12591c00000001c4d82bb00d980c, 0x6270000000000982f2100f180d, 0x16b17400000002312dc9b00f180d, 0x65b80000000009d57c700f980e,
  0x183e7c0000000257dea6b00f980e, 0x6f90000000000acd1b9011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1307 := certifiedUsing13 0x1a400000000002945300aa009 (g1308 ++ g1309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1310 := certifiedBatch13 [
  0x36f6000000000562063009a008, 0x434e00000000069c14b00aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1311 := certifiedBatch13 [
  0x1b800000000002b48900b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1312 := certifiedBatch13 [
  0x49f200000000074530300b200a, 0x1e000000000002f4f500c200b, 0x582a0000000008af8fb00c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1313 := certifiedBatch13 [
  0x21c00000000003559700da00c, 0x6fd6000000000b0b84300da00c, 0x25800000000003b63900f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1302 := certifiedUsing13 0xa00000000000101b0082807 ([g1303, g1307] ++ g1310 ++ g1311 ++ g1312 ++ g1313) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1315 := certifiedBatch13 [
  0x2e0fe000000004828f9009a008] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1316 := certifiedBatch13 [
  0x32e92000000004ff60d00aa009, 0x3555c0000000053dc9700b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1317 := certifiedBatch13 [
  0x3a2f0000000005ba9ab00c200b, 0x4174e00000000675d4900da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1314 := certifiedUsing13 0x13650000000001f3450082807 (g1315 ++ g1316 ++ g1317) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1319 := certifiedBatch13 [
  0x1f2c0000000003142100aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1320 := certifiedBatch13 [
  0x4feca000000007e394900aa009, 0x20a800000000033a9300b200a, 0x57cf6000000008ad6b100b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1321 := certifiedBatch13 [
  0x23a00000000003877700c200b, 0x68b1e00000000a5ded900c200b, 0x28140000000003facd00da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1318 := certifiedUsing13 0xbe00000000001339009a808 (g1319 ++ g1320 ++ g1321) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1322 := certifiedBatch13 [
  0x1b7b0000000002c73d009a808] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1323 := certifiedBatch13 [
  0xd20000000000154d00aa809, 0x21a70000000003695500aa809, 0xdc0000000000165700b280a, 0x24f90000000003c09d00b280a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1205 := certifiedUsing13 0x5000000000000850053004 ([g1206, g1268, g1274, g1297, g1302, g1314, g1318] ++ g1322 ++ g1323) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1326 := certifiedBatch13 [
  0x10be40000000019b805007a006, 0x11dc0000000001b7e170082007, 0x153540000000020d04d009a008] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1327 := certifiedBatch13 [
  0x1770c00000000245c7100aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1328 := certifiedBatch13 [
  0x188e80000000026228300b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1329 := certifiedBatch13 [
  0x1aca00000000029aea700c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1330 := certifiedBatch13 [
  0x1e234000000002f00dd00da00c, 0x217c80000000034531300f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1331 := certifiedBatch13 [
  0x229a40000000036192500fa00e, 0x25f38000000003b6b5b011200f, 0x282f0000000003ef77f0122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1325 := certifiedUsing13 0x8ee0000000000e3090062805 (g1326 ++ g1327 ++ g1328 ++ g1329 ++ g1330 ++ g1331) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1334 := certifiedBatch13 [
  0x42f900000000065d3b5300c180b, 0x4b5820000000072d380100d980c, 0x53b74000000007fd34af00f180d, 0x5681a0000000084288e900f980e,
  0x5ee0c000000009128597011180f, 0x647580000000099d2e0b0121810, 0x673fe000000009e282450129811, 0x6f9f000000000ab27ef30141812,
  0x7533c00000000b3d27670151813, 0x7d92e00000000c0d24150169814, 0x88bc600000000d2274fd0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1333 := certifiedUsing13 0x165300000000022aa1d0082007 (g1334) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1336 := certifiedBatch13 [
  0x4596ba00000006a0530700a9809, 0x48e70c00000006f3126500b180a, 0x4f87b00000000798912100c180b, 0x5978a60000000890cf3b00d980c,
  0x63699c00000009890d5500f180d, 0x66b9ee00000009dbccb300f980e, 0x70aae40000000ad40acd011180f, 0x774b880000000b7989890121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1337 := certifiedBatch13 [
  0x7a9bda0000000bcc48e70129811, 0x848cd00000000cc487010141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1335 := certifiedUsing13 0x1a82900000000295faf009a008 (g1336 ++ g1337) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1338 := certifiedBatch13 [
  0x1d4cf000000002dd8bb00aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1339 := certifiedBatch13 [
  0x1eb220000000030154100b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1340 := certifiedBatch13 [
  0x217c800000000348e4d00c200b, 0x25ac1000000003b43df00da00c, 0x29dba0000000041f97100f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1332 := certifiedUsing13 0xb2980000000011e43007a806 ([g1333, g1335] ++ g1338 ++ g1339 ++ g1340) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1343 := certifiedBatch13 [
  0x4a3a6000000007154fed00a9809, 0x4dc340000000076dc43700b180a, 0x54d500000000081eaccb00c180b, 0x5f6fa0000000092809a900d980c,
  0x6a0a400000000a31668700f180d, 0x6d93200000000a89dad100f980e, 0x782dc00000000b9337af011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1344 := certifiedBatch13 [
  0x7f3f800000000c4420430121810, 0x82c8600000000c9c948d0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1342 := certifiedUsing13 0x1c470000000002c3a25009a008 (g1343 ++ g1344) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1345 := certifiedBatch13 [
  0x1f4100000000031022900aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1346 := certifiedBatch13 [
  0x20be00000000033662b00b200a, 0x23b8000000000382e2f00c200b, 0x282f0000000003f5a3500da00c, 0x2ca600000000046863b00f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1341 := certifiedUsing13 0xbe8000000000132010082807 ([g1342] ++ g1345 ++ g1346) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1347 := certifiedBatch13 [
  0xe2380000000016d3b009a808] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1348 := certifiedBatch13 [
  0xfa0800000000194b700aa809, 0x105f0000000001a87500b280a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1324 := certifiedUsing13 0x5f400000000009df0053004 ([g1325, g1332, g1341] ++ g1347 ++ g1348) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1352 := certifiedBatch13 [
  0x357000000000051b74f0099808, 0x7ba9800000000bcf7e6b0099808] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1353 := certifiedBatch13 [
  0x3b100000000005a8cdb00a9809, 0x976f800000000e808f1300a9809] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1354 := certifiedBatch13 [
  0x3de00000000005ef7a100b180a, 0xa660800000000ff3980b00b180a, 0x438000000000067cd2d00c180b, 0xc65e80000000130eab4300c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1355 := certifiedBatch13 [
  0x4bf0000000000750d7f00d980c, 0xfba180000000183bcb4b00d980c, 0x5460000000000824dd100f180d, 0x13738800000001e07ef2b00f180d,
  0x573000000000086b89700f980e, 0x14c7d800000002019fbfb00f980e, 0x5fa000000000093f8e9011180f, 0x190848000000026ba24fb011180f,
  0x65400000000009cce750121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1351 := certifiedUsing13 0x1680000000000235630082007 (g1352 ++ g1353 ++ g1354 ++ g1355) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1357 := certifiedBatch13 [
  0x46230000000006c137900a9809, 0xb3d468000000114f1e6100a9809, 0x497a00000000071591b00b180a, 0xc592980000001309f78900b180a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1358 := certifiedBatch13 [
  0x50280000000007be45f00c180b, 0xeb903800000016beed7100c180b, 0x5a2d0000000008bb54500d980c, 0x12acfc80000001cec874900d980c,
  0x64320000000009b862b00f180d, 0x171931800000023d7ebe900f180d, 0x6789000000000a0cbcd00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1356 := certifiedUsing13 0x1ab80000000002a2d1009a008 (g1357 ++ g1358) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1359 := certifiedBatch13 [
  0x2ba34000000004476fd0082007] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1360 := certifiedBatch13 [
  0x3dd4c00000000618835009a008] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1361 := certifiedBatch13 [
  0x1d880000000002ebc500aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1362 := certifiedBatch13 [
  0x4bb7c0000000077c28d00aa009, 0x1ef00000000003103f00b200a, 0x533040000000083ba9500b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1363 := certifiedBatch13 [
  0x21c00000000003593300c200b, 0x632f4000000009d605d00c200b, 0x25f80000000003c6a100da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1350 := certifiedUsing13 0xb40000000000123d007a806 ([g1351, g1356] ++ g1359 ++ g1360 ++ g1361 ++ g1362 ++ g1363) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1365 := certifiedBatch13 [
  0x28d4000000000400c370082007] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1366 := certifiedBatch13 [
  0x307bc000000004c71ad009a008, 0x359640000000054b55100aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1367 := certifiedBatch13 [
  0x382380000000058d72300b200a, 0x3d3e000000000611ac700c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1364 := certifiedUsing13 0x146a000000000210e9007a806 (g1365 ++ g1366 ++ g1367) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1370 := certifiedBatch13 [
  0x4ad000000000073879300a9809, 0xbfd1800000001280b68b00a9809, 0x4e60000000000792a4900b180a, 0xd2be80000000145a1a4300b180a,
  0x5580000000000846fb500c180b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1371 := certifiedBatch13 [
  0xfb44800000001850823b00c180b, 0x60300000000009557d700d980c, 0x13ebb800000001eeb2f8300d980c, 0x6ae0000000000a63ff900f180d,
  0x18a36800000002650be6300f180d, 0x6e70000000000abe2af00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1369 := certifiedUsing13 0x1c800000000002d15b009a008 (g1370 ++ g1371) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1372 := certifiedBatch13 [
  0x41f4000000000684227009a008] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1373 := certifiedBatch13 [
  0x1f8000000000031f5700aa009, 0x50c40000000008004ef00aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1374 := certifiedBatch13 [
  0x21000000000003465500b200a, 0x58bc0000000008cd04700b200a, 0x24000000000003945100c200b, 0x69cc000000000a83adf00c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1368 := certifiedUsing13 0xc00000000000137f0082807 ([g1369] ++ g1372 ++ g1373 ++ g1374) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1375 := certifiedBatch13 [
  0x174600000000025c610082807] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1376 := certifiedBatch13 [
  0xe400000000001745009a808, 0x20fa00000000035cf9009a808, 0xfc000000000019c900aa809, 0x28620000000004213100aa809] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1349 := certifiedUsing13 0x6000000000000a10063005 ([g1350, g1364, g1368] ++ g1375 ++ g1376) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1380 := certifiedBatch13 [
  0x4cf4a0000000075778190099808, 0x550e600000000822a7ad00a9809, 0x591b4000000008883f7700b180a, 0x61350000000009536f0b00c180b,
  0x6d5ba00000000a84366900d980c, 0x7982400000000bb4fdc700f180d, 0x7d8f200000000c1a959100f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1381 := certifiedBatch13 [
  0x89b5c00000000d4b5cef011180f, 0x91cf800000000e168c830121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1379 := certifiedUsing13 0x206700000000032cbe50082007 (g1380 ++ g1381) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1382 := certifiedBatch13 [
  0x267a5000000003ca0c7009a008, 0x2a87300000000432eb300aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1383 := certifiedBatch13 [
  0x2c8da000000004675a900b200a, 0x309a8000000004d039500c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1378 := certifiedUsing13 0x10338000000001a37b007a806 ([g1379] ++ g1382 ++ g1383) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1384 := certifiedBatch13 [
  0x11480000000001c0690082807] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1385 := certifiedBatch13 [
  0x148580000000021733009a808, 0x16ae8000000002510f00aa809] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1377 := certifiedUsing13 0x8a40000000000e770063005 ([g1378] ++ g1384 ++ g1385) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1388 := certifiedBatch13 [
  0x23a000000000038d89009a008, 0x52710000000008374cd009a008, 0x27600000000003efdd00aa009, 0x64f5000000000a16a6500aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1389 := certifiedBatch13 [
  0x29400000000004210700b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1387 := certifiedUsing13 0xf0000000000018950082807 (g1388 ++ g1389) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1390 := certifiedBatch13 [
  0x1d178000000002fa0b0082807, 0x11d00000000001d57009a808, 0x293880000000043d93009a808] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1386 := certifiedUsing13 0x7800000000000cb007b006 ([g1387] ++ g1390) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1391 := certifiedBatch13 [
  0x16e000000000024650033001, 0x25300000000003c13003b002, 0x51900000000008657004b003, 0x7120000000000bb8d0053004,
  0xd9c00000000016ff007b006, 0x8000000000000d90083007, 0xf840000000001a470083007] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_1 := certifiedUsing13 0x40000000000007002f800 ([g0, g454, g458, g873, g897, g1172, g1205, g1324, g1349, g1377, g1386] ++ g1391) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1394 := certifiedBatch13 [
  0xfc7e0000000018364f00da00c, 0x1188c000000001af40100f200d, 0x121e6000000001bdde700fa00e, 0x13df4000000001e9b99011200f,
  0x150a800000000206f650122010, 0x15a020000000021594b012a011] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1395 := certifiedBatch13 [
  0x17610000000002416fd0142012, 0x188c40000000025eac90152013, 0x1a4d20000000028a87b016a014, 0x1ca3a000000002c5013018a015] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1393 := certifiedUsing13 0x4ad000000000074f300c280b (g1394 ++ g1395) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1397 := certifiedBatch13 [
  0x13b9d800000001e64db00f200d, 0x14622c00000001f6c9d00fa00e, 0x165b2800000002283e3011200f, 0x17abd000000002493670122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1398 := certifiedBatch13 [
  0x1854240000000259b29012a011, 0x1a4d20000000028b26f0142012, 0x1b9dc800000002ac1f30152013, 0x1d96c400000002dd939016a014] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1396 := certifiedUsing13 0x542a00000000083e100da80c (g1397 ++ g1398) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1400 := certifiedBatch13 [
  0x16a5f8000000022fb5300fa00e, 0x18d7100000000266c2d011200f, 0x1a4d20000000028b7690122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1401 := certifiedBatch13 [
  0x1b0828000000029dd07012a011, 0x1d394000000002d4de10142012, 0x1eaf5000000002f991d0152013, 0x20e06800000003309f7016a014] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1399 := certifiedUsing13 0x5d8400000000092cf00f280d (g1400 ++ g1401) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1402 := certifiedBatch13 [
  0x2568000000000393b0062805, 0x2ec20000000004829007a806, 0x31e00000000004d230082807, 0x3b3a0000000005c11009a808] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1403 := certifiedBatch13 [
  0x4176000000000660500aa809] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1404 := certifiedBatch13 [
  0x44940000000006aff00b280a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1405 := certifiedBatch13 [
  0x60a200000000097c900fa80e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1406 := certifiedBatch13 [
  0x69fc000000000a6b7011280f, 0x7038000000000b0ab0122810, 0x7356000000000b5a5012a811, 0x7cb0000000000c4930142812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1392 := certifiedUsing13 0x18f000000000027d003b002 ([g1393, g1396, g1399] ++ g1402 ++ g1403 ++ g1404 ++ g1405 ++ g1406) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1409 := certifiedBatch13 [
  0x9048000000000dbd7900c200b, 0xa251000000000f7e8300da00c, 0xb45a00000000113f8d00f200d, 0xba5d0000000011d53b00fa00e,
  0xcc6600000000139645011200f, 0xd86c0000000014c1a10122010, 0xde6f0000000015574f012a011, 0xf078000000001718590142012,
  0xfc7e000000001843b50152013] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1410 := certifiedBatch13 [
  0x10e87000000001a04bf016a014, 0x12693000000001c5b77018a015, 0x13299000000001d86d3019a016, 0x1389c000000001e1c8101a2017] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1408 := certifiedUsing13 0x30180000000004ad70062805 (g1409 ++ g1410) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1412 := certifiedBatch13 [
  0x783c000000000b6d430082007, 0x8ec7400000000da371009a008, 0x9dcec00000000f1ce500aa009, 0xa552800000000fd99f00b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1413 := certifiedBatch13 [
  0xb45a0000000011531300c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1414 := certifiedBatch13 [
  0xcae54000000013894100da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1415 := certifiedBatch13 [
  0xe1708000000015bf6f00f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1416 := certifiedBatch13 [
  0xe8f440000000167c2900fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1417 := certifiedBatch13 [
  0xff7f8000000018b257011200f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1418 := certifiedBatch13 [
  0x10e87000000001a2bcb0122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1419 := certifiedBatch13 [
  0x1160ac00000001ae885012a011, 0x12c96000000001d1eb30142012, 0x13b9d800000001e98270152013, 0x15228c000000020ce55016a014] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1411 := certifiedUsing13 0x3c1e0000000005e5d007a806 (g1412 ++ g1413 ++ g1414 ++ g1415 ++ g1416 ++ g1417 ++ g1418 ++ g1419) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1422 := certifiedBatch13 [
  0x32b95000000004d01fe900f180d, 0x346a2800000004f9e43f00f980e, 0x397cb000000005773141011180f, 0x3cde6000000005cab9ed0121810,
  0x3e8f3800000005f47e430129811, 0x43a1c00000000671cb450141812, 0x47037000000006c553f10151813, 0x4c15f80000000742a0f30169814,
  0x52d95800000007e9b24b0189815, 0x563b08000000083d3af70199816, 0x57ebe00000000866ff4d01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1423 := certifiedBatch13 [
  0x5b4d9000000008ba87f901b1818, 0x5cfe6800000008e44c4f01b9819, 0x6060180000000937d4fb01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1421 := certifiedUsing13 0xd86c0000000014e22b00da00c (g1422 ++ g1423) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1425 := certifiedBatch13 [
  0x3a3d10000000058a1b1100f980e, 0x3fdfe00000000615976f011180f, 0x43a1c0000000067295030121810, 0x4582b000000006a113cd0129811,
  0x4b2580000000072c902b0141812, 0x4ee76000000007898dbf0151813, 0x548a3000000008150a1d0169814, 0x5c0df000000008cf05450189815,
  0x5fcfd0000000092c02d90199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1426 := certifiedBatch13 [
  0x61b0c0000000095a81a301a1817, 0x6572a000000009b77f3701b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1424 := certifiedUsing13 0xf07800000000173f6500f200d (g1425 ++ g1426) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1427 := certifiedBatch13 [
  0x984c000000000e943b009a008, 0xa854000000001027b700aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1428 := certifiedBatch13 [
  0xb0580000000010f17500b200a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1429 := certifiedBatch13 [
  0xc060000000001284f100c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1430 := certifiedBatch13 [
  0xf87c0000000018092300fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1431 := certifiedBatch13 [
  0x11088000000001a665d011200f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1432 := certifiedBatch13 [
  0x12090000000001bf9d90122010, 0x12894000000001cc397012a011, 0x140a0000000001f20d10142012, 0x150a80000000020b44d0152013] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1420 := certifiedUsing13 0x402000000000064df0082807 ([g1421, g1424] ++ g1427 ++ g1428 ++ g1429 ++ g1430 ++ g1431 ++ g1432) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1435 := certifiedBatch13 [
  0x2ed9610000000471a25f00f180d, 0x306928800000049832b900f980e, 0x35187f000000050be3c7011180f, 0x38380e0000000559047b0121810,
  0x39c7d5800000057f94d50129811, 0x3e772c00000005f345e30141812, 0x4196bb000000064066970151813, 0x46461180000006b417a50169814,
  0x4c852f800000074e590d0189815, 0x4fa4be800000079b79c10199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1436 := certifiedBatch13 [
  0x51348600000007c20a1b01a1817, 0x545415000000080f2acf01b1818, 0x55e3dc8000000835bb2901b9819, 0x59036b8000000882dbdd01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1434 := certifiedUsing13 0xc7e3c000000013482d00aa009 (g1435 ++ g1436) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1438 := certifiedBatch13 [
  0x2c2c0b000000042fcb2300d980c, 0x31147e00000004a920ed00f180d, 0x32b74f00000004d192db00f980e, 0x379fc2000000054ae8a5011180f,
  0x3ae564000000059bcc810121810, 0x3c883500000005c43e6f0129811, 0x4170a8000000063d94390141812, 0x44b64a000000068e78150151813,
  0x499ebd0000000707cddf0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1439 := certifiedBatch13 [
  0x502a0100000007a995970189815, 0x536fa300000007fa79730199816, 0x5512740000000822eb6101a1817, 0x5858160000000873cf3d01b1818,
  0x59fae7000000089c412b01b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1437 := certifiedUsing13 0xd168800000001438f700b200a (g1438 ++ g1439) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1441 := certifiedBatch13 [
  0x30300c00000004937ec700d980c, 0x358ab800000005181e0900f180d, 0x37539c0000000544531f00f980e, 0x3cae4800000005c8f261011180f,
  0x40401000000006215c8d0121810, 0x4208f4000000064d91a30129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1442 := certifiedBatch13 [
  0x4763a000000006d230e50141812, 0x4af568000000072a9b110151813, 0x50501400000007af3a530169814, 0x5773a400000008600eab0189815,
  0x5b056c00000008b878d70199816, 0x5cce5000000008e4aded01a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1440 := certifiedUsing13 0xe47200000000161a8b00c200b (g1441 ++ g1442) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1444 := certifiedBatch13 [
  0x3c3c0f00000005be99b300f180d, 0x3e3e0f80000005f0738500f980e, 0x444411000000068600fb011180f, 0x48481200000006e9b49f0121810,
  0x4a4a12800000071b8e710129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1445 := certifiedBatch13 [
  0x50501400000007b11be70141812, 0x5454150000000814cf8b0151813, 0x5a5a1680000008aa5d010169814, 0x6262188000000971c4490189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1443 := certifiedUsing13 0x101004000000018ece900da00c (g1444 ++ g1445) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1446 := certifiedBatch13 [
  0x11d8e800000001bbf4700f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1447 := certifiedBatch13 [
  0x12713400000001cb01100fa00e, 0x143a1800000001f826f011200f, 0x156ab000000002164030122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1448 := certifiedBatch13 [
  0x1602fc00000002254cd012a011, 0x17cbe0000000025272b0142012] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1433 := certifiedUsing13 0x4c260000000007865009a808 ([g1434, g1437, g1440, g1443] ++ g1446 ++ g1447 ++ g1448) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1451 := certifiedBatch13 [
  0x2b65a8000000041d35ed00c180b, 0x30d25d00000004a3a9bf00d980c, 0x363f12000000052a1d9100f180d, 0x380df90000000556eed700f980e,
  0x3d7aae00000005dd62a9011180f, 0x41187c000000063705350121810, 0x42e7630000000663d67b0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1452 := certifiedBatch13 [
  0x48541800000006ea4a4d0141812, 0x4bf1e60000000743ecd90151813, 0x515e9b00000007ca60ab0169814, 0x589a37000000087da5c30189815,
  0x5c380500000008d7484f0199816, 0x5e06ec0000000904199501a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1450 := certifiedUsing13 0xe773800000001668a300b200a (g1451 ++ g1452) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1454 := certifiedBatch13 [
  0x354294000000051224b300d980c, 0x3b2d8800000005a51a5d00f180d, 0x3d268400000005d616eb00f980e, 0x43117800000006690c95011180f,
  0x47037000000006cb05b10121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1455 := certifiedBatch13 [
  0x48fc6c00000006fc023f0129811, 0x4ee760000000078ef7e90141812, 0x52d95800000007f0f1050151813, 0x58c44c0000000883e6af0169814,
  0x60a83c0000000947d8e70189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1453 := certifiedUsing13 0xfc7e00000000187e4700c200b (g1454 ++ g1455) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1456 := certifiedBatch13 [
  0x11c0dc00000001b9ebd00da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1457 := certifiedBatch13 [
  0x13b9d800000001ebf3300f200d, 0x14622c00000001fca0500fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1458 := certifiedBatch13 [
  0x165b28000000022ea7b011200f, 0x17abd0000000025001f0122010, 0x1854240000000260af1012a011] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1449 := certifiedUsing13 0x542a000000000856900aa809 ([g1450, g1453] ++ g1456 ++ g1457 ++ g1458) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1461 := certifiedBatch13 [
  0x37cbd8000000055177a900d980c, 0x3dfef000000005eb988700f180d, 0x400ff8000000061ef8d100f980e, 0x46431000000006b919af011180f,
  0x4a6520000000071fda430121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1462 := certifiedBatch13 [
  0x4c762800000007533a8d0129811, 0x52a94000000007ed5b6b0141812, 0x56cb5000000008541bff0151813, 0x5cfe6800000008ee3cdd0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1460 := certifiedUsing13 0x108840000000019b02500c200b (g1461 ++ g1462) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1463 := certifiedBatch13 [
  0x12994800000001cf7a700da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1464 := certifiedBatch13 [
  0x14aa500000000203f2900f200d, 0x155aa800000002156ff00fa00e, 0x176bb00000000249e81011200f, 0x18cc60000000026ce2d0122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1459 := certifiedUsing13 0x582c0000000008beb00b280a ([g1460] ++ g1463 ++ g1464) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1466 := certifiedBatch13 [
  0x144a2000000001fa97b00da00c, 0x168b400000000233f1500f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1467 := certifiedBatch13 [
  0x174ba000000002470f300fa00e, 0x198cc0000000028068d011200f, 0x1b0d8000000002a6a490122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1465 := certifiedUsing13 0x603000000000098ef00c280b (g1466 ++ g1467) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1468 := certifiedBatch13 [
  0x28140000000003dd30052804, 0x6c36000000000ac7500da80c, 0x783c000000000bffb00f280d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1407 := certifiedUsing13 0x2010000000000341004b003 ([g1408, g1411, g1420, g1433, g1449, g1459, g1465] ++ g1468) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1471 := certifiedBatch13 [
  0x7eea000000000c16d9009a008, 0x8c46000000000d656d00aa009, 0x92f4000000000e0cb700b200a, 0xa050000000000f5b4b00c200b,
  0xb45a0000000011512900da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1472 := certifiedBatch13 [
  0xc8640000000013470700f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1473 := certifiedBatch13 [
  0xcf120000000013ee5100fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1474 := certifiedBatch13 [
  0xe31c0000000015e42f011200f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1475 := certifiedBatch13 [
  0xf078000000001732c30122010] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1476 := certifiedBatch13 [
  0xf7260000000017da0d012a011, 0x10b300000000019cfeb0142012] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1477 := certifiedBatch13 [
  0x1188c000000001b1e7f0152013, 0x12c96000000001d145d016a014, 0x1474e000000001fb185018a015, 0x154aa00000000210019019a016] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1470 := certifiedUsing13 0x357000000000053a50062805 (g1471 ++ g1472 ++ g1473 ++ g1474 ++ g1475 ++ g1476 ++ g1477) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1480 := certifiedBatch13 [
  0x29188200000003e48f7500f180d, 0x2a77310000000406579300f980e, 0x2e933e000000046bafed011180f, 0x31509c00000004af40290121810,
  0x32af4b00000004d108470129811, 0x36cb58000000053660a10141812, 0x3988b60000000579f0dd0151813, 0x3da4c300000005df49370169814,
  0x431f7f000000066669af0189815, 0x45dcdd00000006a9f9eb0199816, 0x473b8c00000006cbc20901a1817] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1481 := certifiedBatch13 [
  0x49f8ea000000070f524501b1818, 0x4b579900000007311a6301b9819, 0x4e14f70000000774aa9f01c981a, 0x57abc000000008612371020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1479 := certifiedUsing13 0xaf578000000010e40f00aa009 (g1480 ++ g1481) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1483 := certifiedBatch13 [
  0x2b0d7c00000004152c4f00f180d, 0x2c7cde00000004389a4900f980e, 0x30cb0400000004a2e437011180f, 0x33a9c800000004e9c02b0121810,
  0x35192a000000050d2e250129811, 0x396750000000057778130141812, 0x3c461400000005be54070151813, 0x40943a00000006289df50169814,
  0x4651c200000006b655dd0189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1484 := certifiedBatch13 [
  0x49308600000006fd31d10199816, 0x4a9fe800000007209fcb01a1817, 0x4d7eac00000007677bbf01b1818, 0x4eee0e000000078ae9b901b9819,
  0x51ccd200000007d1c5ad01c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1482 := certifiedUsing13 0xb7b10000000011b6fd00b200a (g1483 ++ g1484) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1486 := certifiedBatch13 [
  0x2a4518000000040238ed00d980c, 0x2ef7700000000476660300f180d, 0x308838000000049d1fb500f980e, 0x353a9000000005114ccb011180f,
  0x385c20000000055ec02f0121810, 0x39ece8000000058579e10129811, 0x3e9f4000000005f9a6f70141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1487 := certifiedBatch13 [
  0x41c0d000000006471a5b0151813, 0x46732800000006bb47710169814, 0x4cb64800000007562e390189815, 0x4fd7d800000007a3a19d0199816,
  0x5168a000000007ca5b4f01a1817, 0x548a300000000817ceb301b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1485 := certifiedUsing13 0xc86400000000135cd900c200b (g1486 ++ g1487) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1489 := certifiedBatch13 [
  0x34d65e00000005083c9100f180d, 0x36993f0000000533e7d700f980e, 0x3be1e200000005b6e9a9011180f, 0x3f67a4000000060e40350121810,
  0x412a850000000639eb7b0129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1490 := certifiedBatch13 [
  0x46732800000006bced4d0141812, 0x49f8ea000000071443d90151813, 0x4f418d000000079745ab0169814, 0x564d110000000845f2c30189815,
  0x59d2d3000000089d494f0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1488 := certifiedUsing13 0xe1708000000015d5a300da00c (g1489 ++ g1490) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1491 := certifiedBatch13 [
  0x8598000000000cc5690082007, 0x9ea4800000000f3e33009a008] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1492 := certifiedBatch13 [
  0xfa7d00000000184e6d00f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1493 := certifiedBatch13 [
  0x102d68000000019215b00fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1494 := certifiedBatch13 [
  0x11be3000000001b9a25011200f, 0x12c96000000001d40010122010, 0x134ef800000001e12ef012a011, 0x14dfc00000000208bb90142012] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1478 := certifiedUsing13 0x42cc0000000006977007a806 ([g1479, g1482, g1485, g1488] ++ g1491 ++ g1492 ++ g1493 ++ g1494) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1497 := certifiedBatch13 [
  0x28fb9000000003e1f24d00f980e, 0x2cf2e00000000443b633011180f, 0x2f97c00000000484e3770121810, 0x30ea3000000004a57a190129811,
  0x34e18000000005073dff0141812, 0x37866000000005486b430151813, 0x3b7db000000005aa2f290169814, 0x40c770000000062c89b10189815,
  0x436c50000000066db6f50199816, 0x44bec0000000068e4d9701a1817, 0x4763a000000006cf7adb01b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1498 := certifiedBatch13 [
  0x48b61000000006f0117d01b9819, 0x4b5af000000007313ec101c981a, 0x549c0000000008155d2f020181b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1496 := certifiedUsing13 0xa93800000000104b51009a008 (g1497 ++ g1498) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1500 := certifiedBatch13 [
  0x2773b000000003bcf44900d980c, 0x2bd5e0000000042949e700f180d, 0x2d4bf0000000044d667100f980e, 0x31ae2000000004b9bc0f011180f,
  0x349a400000000501f5230121810, 0x361050000000052611ad0129811, 0x3a72800000000592674b0141812, 0x3d5ea000000005daa05f0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1501 := certifiedBatch13 [
  0x41c0d00000000646f5fd0169814, 0x47991000000006d768250189815, 0x4a8530000000071fa1390199816, 0x4bfb400000000743bdc301a1817,
  0x4ee760000000078bf6d701b1818, 0x505d7000000007b0136101b9819] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1499 := certifiedUsing13 0xbb0800000000120e4500aa009 (g1500 ++ g1501) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1503 := certifiedBatch13 [
  0x2954a000000003eba28b00d980c, 0x2dec40000000045d410500f180d, 0x2f74200000000483208300f980e, 0x340bc000000004f4befd011180f,
  0x371b8000000005407df90121810, 0x38a36000000005665d770129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1504 := certifiedBatch13 [
  0x3d3b0000000005d7fbf10141812, 0x404ac00000000623baed0151813, 0x44e260000000069559670169814, 0x4b01e0000000072cd75f0189815,
  0x4e11a00000000778965b0199816, 0x4f9980000000079e75d901a1817, 0x52a94000000007ea34d501b1818] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1502 := certifiedUsing13 0xc3f00000000012efbf00b200a (g1503 ++ g1504) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1506 := certifiedBatch13 [
  0x2d16800000000448ff0f00d980c, 0x32190000000004c52f4100f180d, 0x33c48000000004ee94a700f980e, 0x38c700000000056ac4d9011180f,
  0x3c1e0000000005bd8fa50121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1507 := certifiedBatch13 [
  0x3dc98000000005e6f50b0129811, 0x42cc000000000663253d0141812, 0x46230000000006b5f0090151813, 0x4b25800000000732203b0169814,
  0x51d38000000007d7b5d30189815, 0x552a80000000082a809f0199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1505 := certifiedUsing13 0xd5c00000000014b2b300c200b (g1506 ++ g1507) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1509 := certifiedBatch13 [
  0x385c200000000561149b00f180d, 0x3a3d10000000058fc2dd00f980e, 0x3fdfe0000000061bcda3011180f, 0x43a1c000000006792a270121810,
  0x4582b000000006a7d8690129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1510 := certifiedBatch13 [
  0x4b25800000000733e32f0141812, 0x4ee76000000007913fb30151813, 0x548a30000000081d4a790169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1508 := certifiedUsing13 0xf0780000000017572100da00c (g1509 ++ g1510) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1511 := certifiedBatch13 [
  0x10b300000000019fb8f00f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1512 := certifiedBatch13 [
  0x11418000000001add0900fa00e, 0x12ed0000000001d8177011200f, 0x140a0000000001f446b0122010, 0x14988000000002025e5012a011] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1495 := certifiedUsing13 0x474000000000070bd0082807 ([g1496, g1499, g1502, g1505, g1508] ++ g1511 ++ g1512) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1515 := certifiedBatch13 [
  0x262c62000000039eaacd00b180a, 0x29a4c800000003f4de6900c180b, 0x2ed96100000004762bd300d980c, 0x340dfa00000004f7793d00f180d,
  0x35ca2d0000000522930b00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1516 := certifiedBatch13 [
  0x3afec600000005a3e075011180f, 0x3e772c00000005fa14110121810, 0x40335f00000006252ddf0129811, 0x4567f800000006a67b490141812,
  0x48e05e00000006fcaee50151813, 0x4e14f7000000077dfc4f0169814, 0x5505c3000000082a63870189815] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1514 := certifiedUsing13 0xde1980000000158ce700aa009 (g1515 ++ g1516) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1518 := certifiedBatch13 [
  0x2ba070000000042646eb00c180b, 0x31147e00000004ade30900d980c, 0x36888c00000005357f2700f180d, 0x3859e60000000562b33100f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1519 := certifiedBatch13 [
  0x3dcdf400000005ea4f4f011180f, 0x4170a80000000644b7630121810, 0x4342020000000671eb6d0129811, 0x48b61000000006f9878b0141812,
  0x4c58c40000000753ef9f0151813, 0x51ccd200000007db8bbd0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1517 := certifiedUsing13 0xe8ad00000000169a0500b200a (g1518 ++ g1519) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1521 := certifiedBatch13 [
  0x358ab8000000051d517500d980c, 0x3b7db000000005b18afb00f180d, 0x3d795800000005e2f37d00f980e, 0x436c5000000006772d03011180f,
  0x4763a000000006d9fe070121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1522 := certifiedBatch13 [
  0x495f48000000070b66890129811, 0x4f5240000000079fa00f0141812, 0x534990000000080271130151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1520 := certifiedUsing13 0xfdd40000000018b44100c200b (g1521 ++ g1522) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1523 := certifiedBatch13 [
  0x11d8e800000001bdb9b00da00c, 0x13d49000000001f02f500f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1524 := certifiedBatch13 [
  0x147dc8000000020101300fa00e, 0x167970000000023376d011200f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1513 := certifiedUsing13 0x549c000000000868f009a808 ([g1514, g1517, g1520] ++ g1523 ++ g1524) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1527 := certifiedBatch13 [
  0x30381000000004991e2700c180b, 0x363f12000000052f635d00d980c, 0x3c461400000005c5a89300f180d, 0x3e486a00000005f7bfa500f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1528 := certifiedBatch13 [
  0x444f6c000000068e04db011180f, 0x48541800000006f232ff0121810, 0x4a566e00000007244a110129811, 0x505d7000000007ba8f470141812,
  0x54621c000000081ebd6b0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1526 := certifiedUsing13 0x1012b00000000190b8900b200a (g1527 ++ g1528) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1529 := certifiedBatch13 [
  0x1188c000000001b5ff500c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1530 := certifiedBatch13 [
  0x13b9d800000001ede9700da00c, 0x15eaf00000000225d3900f200d, 0x16a5f8000000023876f00fa00e, 0x18d7100000000270611011200f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1525 := certifiedUsing13 0x5d84000000000951b00aa809 ([g1526] ++ g1529 ++ g1530) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1532 := certifiedBatch13 [
  0x125e8000000001cb5cf00c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1533 := certifiedBatch13 [
  0x14aa50000000020601500da00c, 0x16f6200000000240a5b00f200d, 0x17ba10000000025431d00fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1531 := certifiedUsing13 0x61f80000000009c6100b280a (g1532 ++ g1533) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1534 := certifiedBatch13 [
  0x6ae0000000000aaed00c280b, 0x783c000000000c0bf00da80c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1469 := certifiedUsing13 0x23a00000000003a30053004 ([g1470, g1478, g1495, g1513, g1525, g1531] ++ g1534) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1538 := certifiedBatch13 [
  0x21d0e000000003335e7900d980c, 0x2592c0000000039020b700f180d, 0x26d36000000003af0c2100f980e, 0x2a9540000000040bce5f011180f,
  0x2d16800000000449a5330121810, 0x2e57200000000468909d0129811, 0x32190000000004c552db0141812] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1539 := certifiedBatch13 [
  0x349a40000000050329af0151813, 0x385c20000000055febed0169814, 0x3d5ea000000005db99950189815, 0x3fdfe0000000061970690199816,
  0x41208000000006385bd301a1817, 0x43a1c0000000067632a701b1818, 0x44e26000000006951e1101b9819, 0x4763a000000006d2f4e501c981a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1537 := certifiedUsing13 0xa050000000000f75b50082007 (g1538 ++ g1539) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1541 := certifiedBatch13 [
  0x20b85400000003196fbd00b180a, 0x23b1d000000003633e9900c180b, 0x28280a00000003d1f4e300d980c, 0x2c9e440000000440ab2d00f180d,
  0x2e1b020000000465929b00f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1542 := certifiedBatch13 [
  0x32913c00000004d448e5011180f, 0x358ab8000000051e17c10121810, 0x3707760000000542ff2f0129811, 0x3b7db000000005b1b5790141812,
  0x3e772c00000005fb84550151813, 0x42ed66000000066a3a9f0169814, 0x48e05e00000006fdd8570189815, 0x4bd9da0000000747a7330199816] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1540 := certifiedUsing13 0xbe5f000000001273b7009a008 (g1541 ++ g1542) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1544 := certifiedBatch13 [
  0x242a0c000000036f36a100b180a, 0x2773b000000003c1002d00c180b, 0x2c6226000000043bae7f00d980c, 0x31509c00000004b65cd100f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1545 := certifiedBatch13 [
  0x32f56e00000004df419700f980e, 0x37e3e40000000559efe9011180f, 0x3b2d8800000005abb9750121810, 0x3cd25a00000005d49e3b0129811,
  0x41c0d0000000064f4c8d0141812, 0x450a7400000006a116190151813, 0x49f8ea000000071bc46b0169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1543 := certifiedUsing13 0xd2690000000014726300aa009 (g1544 ++ g1545) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1547 := certifiedBatch13 [
  0x2954a000000003efe0f700c180b, 0x2e7f3400000004708b4d00d980c, 0x33a9c800000004f135a300f180d, 0x3562a4000000051c191500f980e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1548 := certifiedBatch13 [
  0x3a8d38000000059cc36b011180f, 0x3dfef000000005f28a4f0121810, 0x3fb7cc000000061d6dc10129811, 0x44e260000000069e18170141812,
  0x48541800000006f3defb0151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1546 := certifiedUsing13 0xdc6e000000001571b900b200a (g1547 ++ g1548) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1549 := certifiedBatch13 [
  0xf0780000000017706500c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1550 := certifiedBatch13 [
  0x10e87000000001a6e6700da00c, 0x12c96000000001d6c6900f200d, 0x1369b000000001e6bbf00fa00e, 0x154aa000000002169c1011200f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1536 := certifiedUsing13 0x50280000000007fab007a806 ([g1537, g1540, g1543, g1546] ++ g1549 ++ g1550) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1553 := certifiedBatch13 [
  0x2150a00000000328b50500a9809, 0x22e6c0000000035027ff00b180a, 0x261300000000039f0df300c180b, 0x2ad560000000041566e100d980c,
  0x2f97c0000000048bbfcf00f180d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1554 := certifiedBatch13 [
  0x312de000000004b332c900f980e, 0x35f04000000005298bb7011180f, 0x391c80000000057871ab0121810, 0x3ab2a0000000059fe4a50129811,
  0x3f750000000006163d930141812, 0x42a140000000066523870151813, 0x4763a000000006db7c750169814] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1552 := certifiedUsing13 0xcb100000000013b97d009a008 (g1553 ++ g1554) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1556 := certifiedBatch13 [
  0x26934000000003abd94b00b180a, 0x2a1500000000040346cf00c180b, 0x2f57a000000004866b1500d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1557 := certifiedBatch13 [
  0x349a4000000005098f5b00f180d, 0x365b200000000535461d00f980e, 0x3b9dc000000005b86a63011180f, 0x3f1f80000000060fd7e70121810,
  0x40e060000000063b8ea90129811, 0x46230000000006beb2ef0141812, 0x49a4c0000000071620730151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1555 := certifiedUsing13 0xe0700000000015db6100aa009 (g1556 ++ g1557) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1559 := certifiedBatch13 [
  0x2c16000000000435633d00c180b, 0x3198c000000004beed2f00d980c, 0x371b800000000548772100f180d, 0x38f1c000000005764fc700f980e,
  0x3e748000000005ffd9b9011180f] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1560 := certifiedBatch13 [
  0x422100000000065b8b050121810, 0x43f740000000068963ab0129811, 0x497a000000000712ed9d0141812, 0x4d2680000000076e9ee90151813] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1558 := certifiedUsing13 0xeb200000000016ec5300b200a (g1559 ++ g1560) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1561 := certifiedBatch13 [
  0x1008000000000190e3700c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1562 := certifiedBatch13 [
  0x12090000000001c410d00da00c, 0x140a0000000001f73e300f200d, 0x14b50000000002084d500fa00e] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1551 := certifiedUsing13 0x558000000000088790082807 ([g1552, g1555, g1558] ++ g1561 ++ g1562) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1565 := certifiedBatch13 [
  0x2dcedc0000000461c14900b180a, 0x31f8f000000004ca1ab500c180b, 0x38380e0000000566a0d700d980c, 0x3e772c000000060326f900f180d,
  0x408c36000000063753af00f980e, 0x46cb5400000006d3d9d1011180f, 0x4af568000000073c333d0121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1566 := certifiedBatch13 [
  0x4d0a7200000007705ff30129811] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1564 := certifiedUsing13 0x10a85000000001a165b00aa009 (g1565 ++ g1566) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1567 := certifiedBatch13 [
  0x11736000000001b5c2100b200a, 0x13098000000001de7ad00c200b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1568 := certifiedBatch13 [
  0x156ab0000000021b8ff00da00c, 0x17cbe00000000258a5100f200d] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1563 := certifiedUsing13 0x6588000000000a2e3009a808 ([g1564] ++ g1567 ++ g1568) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1569 := certifiedBatch13 [
  0x7038000000000b47f00aa809, 0x7590000000000bd4d00b280a, 0x8040000000000cee900c280b] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1535 := certifiedUsing13 0x2ac00000000004670063005 ([g1536, g1551, g1563] ++ g1569) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1573 := certifiedBatch13 [
  0x29a4c800000003fbac9700a9809, 0x2ba070000000042d6a1500b180a, 0x2f97c00000000490e51100c180b, 0x358ab800000005261d8b00d980c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1574 := certifiedBatch13 [
  0x3b7db000000005bb560500f180d, 0x3d795800000005ed138300f980e, 0x436c5000000006824bfd011180f, 0x4763a000000006e5c6f90121810] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1572 := certifiedUsing13 0xfdd40000000018debf009a008 (g1573 ++ g1574) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1575 := certifiedBatch13 [
  0x1188c000000001b8f0b00aa009] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1576 := certifiedBatch13 [
  0x125e8000000001ce73100b200a, 0x140a0000000001f977d00c200b, 0x168b400000000239fef00da00c] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1571 := certifiedUsing13 0x6ae0000000000ac130082807 ([g1572] ++ g1575 ++ g1576) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1577 := certifiedBatch13 [
  0x7eea000000000cd61009a808, 0x8c46000000000e39500aa809, 0x92f4000000000eeaf00b280a] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1570 := certifiedUsing13 0x357000000000058d007b006 ([g1571] ++ g1577) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1578 := certifiedBatch13 [
  0x156000000000021b0033001, 0x145f8000000002059003b002, 0x222d8000000003751004b003, 0x2a6a80000000045190053004] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1579 := certifiedBatch13 [
  0x3d9080000000065410063005, 0x60f7800000000a0f9007b006, 0x39000000000005ef0083007, 0x43b0000000000715009b008] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_2 := certifiedUsing13 0x1c8000000000031002f800 ([g1392, g1407, g1469, g1535, g1570] ++ g1578 ++ g1579) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1580 := certifiedBatch13 [
  0x9600000000000ebd0033001, 0xaf0000000000116b003b002, 0xe1000000000016c7004b003, 0xfa000000000019750053004] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1581 := certifiedBatch13 [
  0x12c00000000001ed10063005] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1582 := certifiedBatch13 [
  0x177000000000026db007b006] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def g1583 := certifiedBatch13 [
  0x190000000000029890083007, 0x1db00000000003193009b008] (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_3 := certifiedUsing13 0xc80000000000157002f800 (g1580 ++ g1581 ++ g1582 ++ g1583) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_4 := certifiedBlock13 0x5788000000000961002f800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_5 := certifiedBlock13 0x264c00000000041a7002f800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_6 := certifiedBlock13 0x10c14800000001cb91002f800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_7 := certifiedBlock13 0x7549000000000c90f7002f800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_8 := certifiedBlock13 0x334ff0800000057f6c1002f800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_9 := certifiedBlock13 0x1672f94000000267bf47002f800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_10 := certifiedBlock13 0x9d24d0c8000010d63af1002f800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_11 := certifiedBlock13 0x44c01b580000075db9c97002f800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_12 := certifiedBlock13 0x1e140bf688000339014821002f800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_13 := certifiedBlock13 0xd28c53bdc000168f08f8e7002f800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_14 := certifiedBlock13 0x5c1d64a3048009de93ece51002f800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_15 := certifiedBlock13 0x284cdc075200045160b7a437002f800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_16 := certifiedBlock13 0x11a1a04333e081e39a5057d81002f800 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def check13_17 := certifiedBlock13 0x7b6b61d66b240d39383266e87002f800 (by decide +kernel)

private theorem checkExponent13 (j : ℕ) (hj : j < 17) :
    scan coveredCofactor13 OddWeirdPrimeWheel13.primes
      7 11 (7 ^ (j + 1)) (geometric 7 (j + 1)) = true := by
  rw [← OddWeirdPrimeWheel13.literalPrimes_eq]
  interval_cases j
  · exact check13_1.checked
  · exact check13_2.checked
  · exact check13_3.checked
  · exact check13_4.checked
  · exact check13_5.checked
  · exact check13_6.checked
  · exact check13_7.checked
  · exact check13_8.checked
  · exact check13_9.checked
  · exact check13_10.checked
  · exact check13_11.checked
  · exact check13_12.checked
  · exact check13_13.checked
  · exact check13_14.checked
  · exact check13_15.checked
  · exact check13_16.checked
  · exact check13_17.checked

end OddWeirdCoverage13


open Finset

namespace OddWeirdInterval13

def Covers (s : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ x : ℕ, lo ≤ x → x ≤ hi → ∃ t ⊆ s, ∑ d ∈ t, d = x

private theorem interval_summands {lo hi prev factor x : ℕ}
    (hlo : lo ≤ prev) (hf : 0 < factor)
    (hstart : lo + factor * lo ≤ hi + 1) (hgap : lo + factor ≤ hi + 1)
    (hx : hi < x) (hhigh : x ≤ hi + factor * prev) :
    ∃ a b : ℕ, lo ≤ a ∧ a ≤ hi ∧ lo ≤ b ∧ b ≤ prev ∧ x = a + factor * b := by
  let base := x - lo
  let d := base / factor
  have hlo_x : lo ≤ x := by omega
  have hbase : base + lo = x := Nat.sub_add_cancel hlo_x
  have hlow : lo ≤ d := by
    apply (Nat.le_div_iff_mul_le hf).mpr
    rw [Nat.mul_comm lo factor]
    omega
  let b := min prev d
  have hblow : lo ≤ b := le_min hlo hlow
  have hbhigh : b ≤ prev := min_le_left _ _
  have hbdiv : b ≤ d := min_le_right _ _
  have hmulD : factor * d ≤ base := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hmul : factor * b ≤ base := (Nat.mul_le_mul_left _ hbdiv).trans hmulD
  let a := x - factor * b
  have hsum : a + factor * b = x := Nat.sub_add_cancel (by omega)
  have halow : lo ≤ a := by omega
  have hahigh : a ≤ hi := by
    rcases le_total prev d with h | h
    · have hself : b = prev := min_eq_left h
      rw [hself] at hsum
      omega
    · have hself : b = d := min_eq_right h
      rw [hself] at hsum
      have hmod : factor * d + base % factor = base := by
        exact Nat.div_add_mod base factor
      have hres := Nat.mod_lt base hf
      omega
  exact ⟨a, b, halow, hahigh, hblow, hbhigh, hsum.symm⟩

/-- Enlarging a dense subset-sum interval by a disjoint, dilated interval.
The lower endpoint need not grow when the first two intervals overlap. -/
theorem covers_union_scaled {s t : Finset ℕ} {lo hi prev factor : ℕ}
    (hcover : Covers s lo hi)
    (hscaled : ∀ x : ℕ, lo ≤ x → x ≤ prev → ∃ u ⊆ t, ∑ d ∈ u, d = factor * x)
    (hdisj : Disjoint s t)
    (hlo : lo ≤ prev) (hf : 0 < factor)
    (hstart : lo + factor * lo ≤ hi + 1) (hgap : lo + factor ≤ hi + 1) :
    Covers (s ∪ t) lo (hi + factor * prev) := by
  intro x hx hhigh
  by_cases hxhi : x ≤ hi
  · obtain ⟨u, hsub, hsum⟩ := hcover x hx hxhi
    exact ⟨u, hsub.trans subset_union_left, hsum⟩
  · obtain ⟨a, b, ha, ha', hb, hb', heq⟩ :=
      interval_summands hlo hf hstart hgap (lt_of_not_ge hxhi) hhigh
    obtain ⟨u, hu, husum⟩ := hcover a ha ha'
    obtain ⟨v, hv, hvsum⟩ := hscaled b hb hb'
    refine ⟨u ∪ v, union_subset_union hu hv, ?_⟩
    rw [sum_union (hdisj.mono hu hv), husum, hvsum, ← heq]

/-- The scaled collection supplies a scaled copy of every covered sum. -/
theorem covers_image_mul {s : Finset ℕ} {lo hi factor : ℕ}
    (hs : Covers s lo hi) (hf : 0 < factor) {x : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    ∃ u ⊆ s.image (factor * ·), ∑ d ∈ u, d = factor * x := by
  obtain ⟨u, hu, hsum⟩ := hs x hlo hhi
  refine ⟨u.image (factor * ·), image_subset_image hu, ?_⟩
  rw [sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hf hab), ← mul_sum, hsum]

private def reachBits : List ℕ → ℕ
  | [] => 1
  | d :: ds => reachBits ds ||| (reachBits ds <<< d)

private theorem reachBits_sound {ds : List ℕ} (hn : ds.Nodup) {x : ℕ}
    (h : (reachBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    subst x
    exact ⟨∅, empty_subset _, by simp⟩
  | cons d ds ih =>
    simp only [reachBits, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp hn
    rcases h with h | ⟨hx, h⟩
    · obtain ⟨t, hsub, hsum⟩ := ih hnodup h
      exact ⟨t, hsub.trans (by simp), hsum⟩
    · obtain ⟨t, hsub, hsum⟩ := ih hnodup h
      have hnt : d ∉ t := fun ht => hnot (List.mem_toFinset.mp (hsub ht))
      refine ⟨insert d t, ?_, ?_⟩
      · simpa only [List.toFinset_cons] using insert_subset_insert d hsub
      · rw [sum_insert hnt, hsum]
        omega

private def mask (lo hi : ℕ) : ℕ := 2 ^ (hi + 1 - lo) - 1

def checkSeed (ds : List ℕ) (lo hi : ℕ) : Bool :=
  ((reachBits ds >>> lo) &&& mask lo hi) == mask lo hi

/-- The set bits of the mask certify a dense interval of subset sums. -/
theorem checkSeed_sound {ds : List ℕ} (hn : ds.Nodup) {lo hi : ℕ}
    (h : checkSeed ds lo hi = true) : Covers ds.toFinset lo hi := by
  intro x hlo hhi
  let j := x - lo
  have hj : lo + j = x := by omega
  have hjhi : j < hi + 1 - lo := by omega
  have heq : (reachBits ds >>> lo) &&& mask lo hi = mask lo hi := beq_iff_eq.mp h
  have hbit := congrArg (fun y : ℕ => y.testBit j) heq
  simp only [Nat.testBit_land, Nat.testBit_shiftRight, mask, Nat.testBit_two_pow_sub_one,
    hj, decide_eq_true hjhi, Bool.and_true] at hbit
  exact reachBits_sound hn hbit

private theorem covers_insert {s : Finset ℕ} {lo hi d : ℕ} (h : Covers s lo hi)
    (hlo : lo ≤ hi) (hd : d ≤ hi + 1 - lo) (hnot : d ∉ s) : Covers (insert d s) lo (hi + d) := by
  intro x hx hbound
  by_cases hxhi : x ≤ hi
  · obtain ⟨t, hsub, hsum⟩ := h x hx hxhi
    exact ⟨t, hsub.trans (subset_insert _ _), hsum⟩
  · obtain ⟨t, hsub, hsum⟩ := h (x - d) (by omega) (by omega)
    refine ⟨insert d t, insert_subset_insert _ hsub, ?_⟩
    rw [sum_insert (fun hp => hnot (hsub hp)), hsum]
    omega

def extend (lo : ℕ) : ℕ → List ℕ → ℕ
  | hi, [] => hi
  | hi, d :: ds =>
    if d ≤ hi + 1 - lo then extend lo (hi + d) ds else hi

/-- A certificate can extend a small seed through a list of larger divisors. -/
theorem extend_sound {lo hi : ℕ} {s : Finset ℕ} {ds : List ℕ} (hs : Covers s lo hi)
    (hlo : lo ≤ hi) (hn : ds.Nodup) (hd : Disjoint s ds.toFinset) :
    Covers (s ∪ ds.toFinset) lo (extend lo hi ds) := by
  induction ds generalizing hi s with
  | nil => simpa [extend] using hs
  | cons d ds ih =>
    unfold extend
    split
    · rename_i hsize
      obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp hn
      have hds := Finset.disjoint_left.mp hd
      have hds' : Disjoint (insert d s) ds.toFinset := by
        rw [Finset.disjoint_left]
        intro v hv hvm
        rcases mem_insert.mp hv with rfl | hv
        · exact hnot (List.mem_toFinset.mp hvm)
        · exact hds hv (by simp [List.mem_toFinset.mp hvm])
      have hnot' : d ∉ s := fun hp => hds hp (by simp)
      have heq : s ∪ (d :: ds).toFinset = insert d s ∪ ds.toFinset := by
        ext v
        simp only [mem_union, List.toFinset_cons, mem_insert]
        tauto
      rw [heq]
      exact ih (covers_insert hs hlo hsize hnot') (hlo.trans (Nat.le_add_right _ _)) hnodup hds'
    · intro x hx hbound
      obtain ⟨t, hsub, ht⟩ := hs x hx hbound
      exact ⟨t, hsub.trans subset_union_left, ht⟩

/-- In the exponent-13 case, an excess below 243 puts the cofactor in
a narrow terminal interval of residue classes. -/
theorem small_excess_residue {b sigma excess : ℕ} (hpos : 0 < excess) (hsmall : excess ≤ 242)
    (hbalance : 2391484 * sigma = 3188646 * b + excess) :
    1195379 ≤ b % 1195742 := by
  have hhalf : excess = 2 * (excess / 2) := by omega
  have hb := Nat.mod_add_div b 1195742
  have hr := Nat.mod_lt b (by decide : 0 < 1195742)
  have hp : 0 < b % 1195742 + 3 * (excess / 2) := by omega
  have hlt : b % 1195742 + 3 * (excess / 2) < 2 * 1195742 := by omega
  have hlin : (1195742 : ℤ) * (3 * (sigma : ℤ) - 4 * (b : ℤ) - (b / 1195742 : ℕ)) =
      (b % 1195742 : ℕ) + 3 * (excess / 2 : ℕ) := by omega
  omega

def powerLayers (p : ℕ) (s : Finset ℕ) : ℕ → Finset ℕ
  | 0 => s
  | e + 1 => powerLayers p s e ∪ s.image ((p ^ (e + 1)) * ·)

def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geometric p e + p ^ (e + 1)

theorem mem_powerLayers {s : Finset ℕ} {p e d : ℕ} :
    d ∈ powerLayers p s e ↔ ∃ k ≤ e, ∃ t ∈ s, d = p ^ k * t := by
  induction e with
  | zero =>
    constructor
    · intro hd
      exact ⟨0, le_rfl, d, hd, by simp⟩
    · rintro ⟨k, hk, t, ht, rfl⟩
      have h : k = 0 := by omega
      simpa [h, powerLayers] using ht
  | succ e ih =>
    simp only [powerLayers, mem_union, mem_image, ih]
    constructor
    · rintro (⟨k, hk, t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨k, hk.trans (Nat.le_succ e), t, ht, rfl⟩
      · exact ⟨e + 1, le_rfl, t, ht, rfl⟩
    · rintro ⟨k, hk, t, ht, rfl⟩
      by_cases h : k ≤ e
      · exact Or.inl ⟨k, h, t, ht, rfl⟩
      · have hk' : k = e + 1 := by omega
        exact Or.inr ⟨t, ht, by rw [hk']⟩

private theorem new_layer_disjoint {s : Finset ℕ} {p e : ℕ} (hp : p.Prime)
    (hs : ∀ d ∈ s, d ≠ 0 ∧ ¬ p ∣ d) :
    Disjoint (powerLayers p s e) (s.image ((p ^ (e + 1)) * ·)) := by
  rw [Finset.disjoint_left]
  intro d h1 h2
  obtain ⟨k, hk, t, ht, rfl⟩ := mem_powerLayers.mp h1
  obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h2
  have hfac (j x : ℕ) (hx : x ∈ s) : (p ^ j * x).factorization p = j := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (hs x hx).1,
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (hs x hx).2, Nat.add_zero]
  have h := congrArg (fun z : ℕ => z.factorization p) heq
  rw [hfac _ _ hu, hfac _ _ ht] at h
  omega

private theorem pow_le_geometric (p e : ℕ) : p ^ e ≤ geometric p e := by
  cases e with
  | zero => simp [geometric]
  | succ e => simp only [geometric]; omega

/-- Adding all layers at a new prime preserves the lower endpoint. -/
theorem covers_powerLayers {s : Finset ℕ} {p lo hi : ℕ} (hp : p.Prime)
    (hs : ∀ d ∈ s, d ≠ 0 ∧ ¬ p ∣ d) (hc : Covers s lo hi) (hlo : lo ≤ hi)
    (hpos : 0 < lo) (hfit : lo + p * lo ≤ hi + 1) (e : ℕ) :
    Covers (powerLayers p s e) lo (hi * geometric p e) := by
  induction e with
  | zero => simpa [powerLayers, geometric] using hc
  | succ e ih =>
    have hpowPos := Nat.pow_pos (n := e + 1) hp.pos
    have hbase : 1 ≤ p ^ e := Nat.pow_pos hp.pos
    have hgain : p ^ e + lo ≤ p ^ e * lo + 1 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have h := Nat.mul_le_mul_right j hbase
      rw [Nat.mul_succ]
      simp only [Nat.one_mul] at h
      omega
    have hmul := Nat.mul_le_mul_right (p ^ e) hfit
    have hmul' : p ^ e * lo + p ^ (e + 1) * lo ≤ hi * p ^ e + p ^ e := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hmul
      rw [pow_succ']
      convert hmul using 1
      ring
    have hbound := Nat.mul_le_mul_left hi (pow_le_geometric p e)
    have hfit' : lo + p ^ (e + 1) * lo ≤ hi * geometric p e + 1 := by omega
    have hgap : lo + p ^ (e + 1) ≤ hi * geometric p e + 1 := by
      have h := Nat.mul_le_mul_left (p ^ (e + 1)) hpos
      simp only [Nat.mul_one] at h
      omega
    rw [powerLayers, geometric, Nat.mul_add, Nat.mul_comm hi (p ^ (e + 1))]
    exact covers_union_scaled ih (fun x hx1 hx2 => covers_image_mul hc hpowPos hx1 hx2)
      (new_layer_disjoint hp hs) hlo hpowPos hfit' hgap

private def mergeAscending : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeAscending fuel xs (y :: ys)
    else y :: mergeAscending fuel (x :: xs) ys

private def divisorsThrough (bound : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let tail := divisorsThrough bound rest
    (List.range (e + 1)).foldl (fun ds k =>
      let power := p ^ k
      let multiples := (tail.map (power * ·)).takeWhile (· ≤ bound)
      mergeAscending (ds.length + multiples.length) ds multiples) []

private def distinct : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

private theorem nodup_of_distinct {w : List ℕ} (h : distinct w = true) : w.Nodup := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

private def seed (p : ℕ) : List ℕ := divisorsThrough 1024 [(3, 13), (7, 1), (p, 1)]

private def baseNumber (p u v : ℕ) : ℕ := 3 ^ 13 * 7 ^ u * p ^ v

private def rest (p u v : ℕ) : List ℕ :=
  let ds := seed p
  (divisorsThrough (baseNumber p u v) [(3, 13), (7, u), (p, v)]).filter
    (fun d => !ds.contains d)

private def checkBase (p u v : ℕ) : Bool :=
  let n := baseNumber p u v
  let more := rest p u v
  distinct (seed p) && distinct more &&
    ((seed p ++ more).all fun d => decide (0 < d) && (n % d == 0)) &&
    decide (n ≤ 2 * extend 243 2949 more)

set_option maxHeartbeats 600000 in
private theorem base_sound {p u v : ℕ} (hp : p ≠ 0) (hseed : checkSeed (seed p) 243 2949 = true)
    (hbase : checkBase p u v = true) :
    ∃ hi, baseNumber p u v ≤ 2 * hi ∧ Covers (baseNumber p u v).divisors 243 hi := by
  let n := baseNumber p u v
  let more := rest p u v
  have hg : ((distinct (seed p) && distinct more) &&
      ((seed p ++ more).all fun d => decide (0 < d) && (n % d == 0))) = true :=
    ((Bool.and_eq_true _ _).mp hbase).1
  obtain ⟨hnds, hall⟩ := (Bool.and_eq_true _ _).mp hg
  obtain ⟨hnd1, hnd2⟩ := (Bool.and_eq_true _ _).mp hnds
  have hdisj : Disjoint (seed p).toFinset more.toFinset := by
    rw [Finset.disjoint_left]
    intro d dh dm
    have h : (!(seed p).contains d) = true := (List.mem_filter.mp (List.mem_toFinset.mp dm)).2
    have hmem : (seed p).contains d = true := by
      simpa [List.contains_eq_mem] using List.mem_toFinset.mp dh
    rw [hmem] at h
    exact Bool.false_ne_true h
  have hcovered := extend_sound (checkSeed_sound (nodup_of_distinct hnd1) hseed)
    (by decide : (243 : ℕ) ≤ 2949) (nodup_of_distinct hnd2) hdisj
  refine ⟨extend 243 2949 more, of_decide_eq_true ((Bool.and_eq_true _ _).mp hbase).2, ?_⟩
  have hsub : (seed p).toFinset ∪ more.toFinset ⊆ n.divisors := by
    intro d hd
    have hd' : d ∈ seed p ++ more := by simpa [Finset.mem_union, List.mem_toFinset] using hd
    have hg := List.all_eq_true.mp hall d hd'
    have hzero : n ≠ 0 := by
      unfold n baseNumber
      exact Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (pow_ne_zero _ (by decide))) (pow_ne_zero _ hp)
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hg).2), hzero⟩
  intro x hx hh
  obtain ⟨t, ht, hsum⟩ := hcovered x hx hh
  exact ⟨t, ht.trans hsub, hsum⟩

theorem powerLayers_divisors_subset {m p e : ℕ} {s : Finset ℕ}
    (hm : m ≠ 0) (hp : p ≠ 0) (hs : s ⊆ m.divisors) :
    powerLayers p s e ⊆ (m * p ^ e).divisors := by
  intro d hd
  obtain ⟨j, hj, t, ht, rfl⟩ := mem_powerLayers.mp hd
  have hdiv := (Nat.mem_divisors.mp (hs ht)).1
  exact Nat.mem_divisors.mpr
    ⟨by rw [Nat.mul_comm m]; exact Nat.mul_dvd_mul (pow_dvd_pow p hj) hdiv,
      Nat.mul_ne_zero hm (pow_ne_zero _ hp)⟩

/-- A small covered excess uses only proper divisors. Its complement gives a
subset of proper divisors with sum n. -/
theorem pseudoperfect_of_covered_excess {n excess lo hi : ℕ} (hn : 0 < n)
    (hexcess : excess < n) (hbalance : (∑ d ∈ n.properDivisors, d) = n + excess)
    (hcover : Covers n.divisors lo hi) (hlo : lo ≤ excess) (hhi : excess ≤ hi) :
    n.Pseudoperfect := by
  obtain ⟨u, hu, hsum⟩ := hcover excess hlo hhi
  have hup : u ⊆ n.properDivisors := by
    intro d hd
    have hdiv := (Nat.mem_divisors.mp (hu hd)).1
    have hsmall : d ≤ ∑ j ∈ u, j := single_le_sum (f := id) (fun j _ => Nat.zero_le j) hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv, (hsmall.trans_eq hsum).trans_lt hexcess⟩
  refine ⟨hn, n.properDivisors \ u, sdiff_subset, ?_⟩
  have hsumAll := sum_sdiff (f := id) hup
  change (∑ j ∈ n.properDivisors \ u, j) + (∑ j ∈ u, j) = ∑ j ∈ n.properDivisors, j at hsumAll
  omega

def primePowerProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun (p, e) => p ^ e).prod

def widthMultiplier (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun (p, e) => geometric p e).prod

theorem product_le_multiplier {factors : List (ℕ × ℕ)} :
    primePowerProduct factors ≤ widthMultiplier factors := by
  induction factors with
  | nil => simp [primePowerProduct, widthMultiplier]
  | cons pair fs ih =>
    exact Nat.mul_le_mul (pow_le_geometric pair.1 pair.2) ih

/-- Once the interval is wide enough for all remaining primes, adding
their full prime-power layers preserves density. -/
theorem grow_remaining {m lo hi : ℕ} {s : Finset ℕ} {factors : List (ℕ × ℕ)}
    (hm : m ≠ 0) (hsub : s ⊆ m.divisors) (hc : Covers s lo hi)
    (hlo : lo ≤ hi) (hpos : 0 < lo)
    (hnd : (factors.map Prod.fst).Nodup)
    (hfactors : ∀ q ∈ factors, q.1.Prime ∧ (¬ q.1 ∣ m) ∧ lo + q.1 * lo ≤ hi + 1) :
    Covers (m * primePowerProduct factors).divisors lo (hi * widthMultiplier factors) := by
  induction factors generalizing m hi s with
  | nil =>
    simp only [primePowerProduct, widthMultiplier, List.map_nil, List.prod_nil, Nat.mul_one]
    intro x h1 h2
    obtain ⟨t, ht, hsum⟩ := hc x h1 h2
    exact ⟨t, ht.trans hsub, hsum⟩
  | cons pair fs ih =>
    obtain ⟨p, e⟩ := pair
    obtain ⟨hp, hpm, hfit⟩ := hfactors (p, e) List.mem_cons_self
    let m' := m * p ^ e
    let hi' := hi * geometric p e
    let s' := powerLayers p s e
    have hnodvd : ∀ d ∈ s, d ≠ 0 ∧ ¬ p ∣ d := by
      intro d hd
      have hdd := Nat.mem_divisors.mp (hsub hd)
      refine ⟨?_, fun h => hpm (h.trans hdd.1)⟩
      intro hzero
      exact hm (Nat.zero_dvd.mp (hzero ▸ hdd.1))
    have hhi : hi ≤ hi' := by
      have hpow : 1 ≤ p ^ e := Nat.pow_pos hp.pos
      simpa only [hi', Nat.mul_one] using Nat.mul_le_mul_left hi (hpow.trans (pow_le_geometric p e))
    have htail : ∀ q ∈ fs, q.1.Prime ∧ (¬ q.1 ∣ m') ∧ lo + q.1 * lo ≤ hi' + 1 := by
      intro q hq
      obtain ⟨hprime, hnot, hfit'⟩ := hfactors q (List.mem_cons_of_mem _ hq)
      refine ⟨hprime, ?_, hfit'.trans (Nat.add_le_add_right hhi 1)⟩
      intro hdvd
      rcases hprime.dvd_mul.mp hdvd with hd | hd
      · exact hnot hd
      · have heq := (Nat.prime_dvd_prime_iff_eq hprime hp).mp (hprime.dvd_of_dvd_pow hd)
        have hnotin : p ∉ fs.map Prod.fst := (List.nodup_cons.mp hnd).1
        have hmem : q.1 ∈ fs.map Prod.fst := List.mem_map.mpr ⟨q, hq, rfl⟩
        have heqp : q.1 = p := heq
        rw [heqp] at hmem
        exact hnotin hmem
    have hg := ih (m := m') (hi := hi') (s := s') (Nat.mul_ne_zero hm (pow_ne_zero _ hp.ne_zero))
      (powerLayers_divisors_subset hm hp.ne_zero hsub)
      (covers_powerLayers hp hnodvd hc hlo hpos hfit e)
      (hlo.trans hhi) (List.nodup_cons.mp hnd).2 htail
    simpa only [m', hi', primePowerProduct, widthMultiplier, List.map_cons, List.prod_cons,
      Nat.mul_assoc] using hg

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed11 : checkSeed (seed 11) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base11 : checkBase 11 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed13 : checkSeed (seed 13) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base13 : checkBase 13 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed17 : checkSeed (seed 17) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base17 : checkBase 17 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed19 : checkSeed (seed 19) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base19 : checkBase 19 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed23 : checkSeed (seed 23) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base23 : checkBase 23 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed29 : checkSeed (seed 29) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base29 : checkBase 29 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed31 : checkSeed (seed 31) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base31 : checkBase 31 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed37 : checkSeed (seed 37) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base37 : checkBase 37 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed41 : checkSeed (seed 41) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base41 : checkBase 41 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed43 : checkSeed (seed 43) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base43 : checkBase 43 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed47 : checkSeed (seed 47) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base47 : checkBase 47 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed53 : checkSeed (seed 53) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base53 : checkBase 53 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed59 : checkSeed (seed 59) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base59 : checkBase 59 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed61 : checkSeed (seed 61) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base61 : checkBase 61 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed67 : checkSeed (seed 67) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base67 : checkBase 67 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed71 : checkSeed (seed 71) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base71 : checkBase 71 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed73 : checkSeed (seed 73) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base73 : checkBase 73 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed79 : checkSeed (seed 79) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base79 : checkBase 79 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed83 : checkSeed (seed 83) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base83 : checkBase 83 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed89 : checkSeed (seed 89) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base89 : checkBase 89 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed97 : checkSeed (seed 97) 243 2949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem base97 : checkBase 97 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 500000 in
theorem uniform_base (p : ℕ) (hlo : 11 ≤ p) (hhi : p ≤ 97) (hp : p.Prime) :
    ∃ hi, (3 ^ 13 * 7 * p : ℕ) ≤ 2 * hi ∧
      Covers (3 ^ 13 * 7 * p : ℕ).divisors 243 hi := by
  have hm : p ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) := by
    interval_cases p <;> first | decide | norm_num at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 11 ≠ 0) seed11 base11
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 13 ≠ 0) seed13 base13
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 17 ≠ 0) seed17 base17
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 19 ≠ 0) seed19 base19
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 23 ≠ 0) seed23 base23
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 29 ≠ 0) seed29 base29
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 31 ≠ 0) seed31 base31
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 37 ≠ 0) seed37 base37
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 41 ≠ 0) seed41 base41
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 43 ≠ 0) seed43 base43
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 47 ≠ 0) seed47 base47
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 53 ≠ 0) seed53 base53
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 59 ≠ 0) seed59 base59
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 61 ≠ 0) seed61 base61
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 67 ≠ 0) seed67 base67
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 71 ≠ 0) seed71 base71
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 73 ≠ 0) seed73 base73
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 79 ≠ 0) seed79 base79
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 83 ≠ 0) seed83 base83
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 89 ≠ 0) seed89 base89
  · simpa only [baseNumber, pow_one] using base_sound (by decide : 97 ≠ 0) seed97 base97

end OddWeirdInterval13

namespace OddWeirdExcessBounds13

/-- Deficiency after removing one factor of 3 bounds the excess by twice the
cofactor, an interval much shorter than the full number. -/
theorem excess_lt_twice_cofactor {b sigma excess : ℕ}
    (hdeficient : 797161 * sigma < 1062882 * b)
    (hbalance : 2391484 * sigma = 3188646 * b + excess) :
    excess < 2 * b := by
  have hexcess : excess < sigma := by omega
  have hsigma : sigma < 2 * b := by omega
  exact hexcess.trans hsigma

/-- Dropping the extra powers of the two seed primes still leaves a
wide enough interval. -/
theorem reduced_base_suffices {b extra hi : ℕ} (hpos : 0 < extra)
    (hextra : 4 * extra ≤ 1594323)
    (hwidth : 1594323 * b ≤ 2 * hi * extra) :
    2 * b ≤ hi := by
  have h : (2 * b) * (2 * extra) ≤ hi * (2 * extra) := calc
    _ = (4 * extra) * b := by ring
    _ ≤ 1594323 * b := Nat.mul_le_mul_right _ hextra
    _ ≤ 2 * hi * extra := hwidth
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos (by decide) hpos)

theorem first_augmentation_fits {p hi : ℕ} (hp : p ≤ 141)
    (hhi : 122762871 ≤ 2 * hi) : 243 + p * 243 ≤ hi + 1 := by omega

theorem first_augmentation_prime_bound {p b : ℕ}
    (hproduct : 77 * p ^ 6 ≤ b) (hlimit : b ≤ 627225474386306) : p ≤ 141 := by
  by_contra! h
  have hpow : (142 : ℕ) ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left (by omega) _
  exact (by decide +kernel : ¬ (77 : ℕ) * 142 ^ 6 ≤ 627225474386306)
    ((Nat.mul_le_mul_left _ hpow).trans (hproduct.trans hlimit))

theorem small_seed_exponents {b extra : ℕ} (hproduct : 6685346471 * extra ≤ b)
    (hlimit : b ≤ 627225474386306) : 4 * extra ≤ 1594323 := by omega

theorem width_after_first_augmentation {hi out : ℕ}
    (hhi : 122762871 ≤ 2 * hi) (hout : 14 * hi ≤ out) : 859340097 ≤ out := by omega

theorem later_augmentation_fits {p hi : ℕ} (hp : p ≤ 2908447)
    (hhi : 859340097 ≤ hi) : 243 + p * 243 ≤ hi + 1 := by omega

end OddWeirdExcessBounds13

namespace OddWeirdDensity13

open OddWeirdInterval13 OddWeirdExcessBounds13

private theorem prime_not_dvd_seed {p q : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hpmin : 11 ≤ p) (hpq : p < q) :
    ¬ q ∣ 3 ^ 13 * 7 * p := by
  intro h
  rcases hq.dvd_mul.mp h with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · have hsmall := Nat.le_of_dvd (by decide : 0 < 3) (hq.dvd_of_dvd_pow h)
      omega
    · have hsmall := Nat.le_of_dvd (by decide : 0 < 7) h
      omega
  · exact hpq.ne (Nat.prime_dvd_prime_iff_eq hq hp |>.mp h).symm

private theorem enlarge_cover {s t : Finset ℕ} {lo hi : ℕ}
    (hsub : s ⊆ t) (h : Covers s lo hi) : Covers t lo hi := by
  intro x hlo hhi
  obtain ⟨u, hu, he⟩ := h x hlo hhi
  exact ⟨u, hu.trans hsub, he⟩

set_option maxHeartbeats 600000 in
private theorem large_excess_from_factors (e : ℕ → ℕ)
    {n b excess p q₁ q₂ q₃ q₄ q₅ q₆ : ℕ}
    (hn : n = 3 ^ 13 * b) (hlimit : b ≤ 627225474386306)
    (hs : ([7, p, q₁, q₂, q₃, q₄, q₅, q₆] : List ℕ).Pairwise (· < ·))
    (hpr : ∀ q ∈ ([7, p, q₁, q₂, q₃, q₄, q₅, q₆] : List ℕ), q.Prime)
    (he : ∀ q ∈ ([7, p, q₁, q₂, q₃, q₄, q₅, q₆] : List ℕ), 0 < e q)
    (hprod : OddWeirdCoverage13.weightedProd e [7, p, q₁, q₂, q₃, q₄, q₅, q₆] = b)
    (hexcess : 243 ≤ excess) (hsmall : excess < 2 * b)
    (hbalance : (∑ d ∈ n.properDivisors, d) = n + excess) : n.Pseudoperfect := by
  let base : ℕ := 3 ^ 13 * 7 * p
  let fs : List (ℕ × ℕ) := [(q₂, e q₂), (q₃, e q₃), (q₄, e q₄), (q₅, e q₅), (q₆, e q₆)]
  let extra : ℕ := 7 ^ (e 7 - 1) * p ^ (e p - 1)
  let smaller : ℕ := base * q₁ ^ e q₁ * primePowerProduct fs
  have ho : ([p, q₁, q₂, q₃, q₄, q₅, q₆] : List ℕ).Pairwise (· < ·) := hs.tail
  have ht : ([q₁, q₂, q₃, q₄, q₅, q₆] : List ℕ).Pairwise (· < ·) := ho.tail
  obtain ⟨hfloor, hpmin, hq1min, _, _, _, hq5min, hq6min⟩ :=
    OddWeirdCoverage13.first_six_lower hs hpr
  have hp := hpr p (by simp)
  have hq₁ := hpr q₁ (by simp)
  have h7pos := he 7 (by simp)
  have hppos := he p (by simp)
  have hqpos := he q₁ (by simp)
  have hsmallProd := OddWeirdCoverage13.product_le_weighted e
    (fun q hq => (hpr q hq).two_le) he
  have hsmallB : ([7, p, q₁, q₂, q₃, q₄, q₅, q₆] : List ℕ).prod ≤ b :=
    hsmallProd.trans hprod.le
  have hpmax : p ≤ 97 := by
    have hProd : 7 * p ^ 7 ≤ b := by
      apply le_trans _ hsmallB
      simp only [List.prod_cons, List.prod_nil, Nat.mul_one]
      have hLower : ∀ q ∈ ([q₁, q₂, q₃, q₄, q₅, q₆] : List ℕ), p ≤ q :=
        fun q hq => ((List.pairwise_cons.mp ho).1 q hq).le
      calc
        _ = 7 * (p * (p * (p * (p * (p * (p * p)))))) := by ring
        _ ≤ _ := by gcongr <;> apply hLower <;> simp
    by_contra! h
    have h98 : p ≠ 98 := by intro hp98; rw [hp98] at hp; norm_num at hp
    have h99 : 99 ≤ p := by omega
    have hpow : 99 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left h99 7
    exact (by decide +kernel : ¬ (7 : ℕ) * 99 ^ 7 ≤ 627225474386306)
      ((Nat.mul_le_mul_left 7 hpow).trans (hProd.trans hlimit))
  have hq₁max : q₁ ≤ 141 := by
    apply first_augmentation_prime_bound _ hlimit
    apply le_trans _ hsmallB
    simp only [List.prod_cons, List.prod_nil, Nat.mul_one]
    have hLower : ∀ q ∈ ([q₂, q₃, q₄, q₅, q₆] : List ℕ), q₁ ≤ q :=
      fun q hq => ((List.pairwise_cons.mp ht).1 q hq).le
    calc
      _ = 7 * (11 * (q₁ * (q₁ * (q₁ * (q₁ * (q₁ * q₁)))))) := by ring
      _ ≤ _ := by gcongr <;> first | exact hpmin | (apply hLower; simp)
  have hq6max : q₆ ≤ 2908447 := by
    have hbound := ((Nat.mul_le_mul_right q₆ (Nat.mul_le_mul_left 7436429 hq5min)).trans hfloor).trans
      (hsmallB.trans hlimit)
    omega
  have hfs : ∀ r ∈ fs, r.1.Prime ∧ q₁ < r.1 ∧ r.1 ≤ q₆ := by
    intro r hr
    have hm : r.1 ∈ ([q₂, q₃, q₄, q₅, q₆] : List ℕ) := by
      have hmap := List.mem_map_of_mem (f := Prod.fst) hr
      exact hmap
    refine ⟨hpr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))),
      (List.pairwise_cons.mp ht).1 _ hm, ?_⟩
    have htail : ([q₂, q₃, q₄, q₅] ++ [q₆] : List ℕ).Pairwise (· < ·) := ht.tail
    change r.1 ∈ [q₂, q₃, q₄, q₅] ++ [q₆] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ((List.pairwise_append.mp htail).2.2 _ hm _ (by simp)).le
    · exact (List.mem_singleton.mp hm).le
  have hfsNodup : (fs.map Prod.fst).Nodup := ht.tail.nodup
  have hrw : 7 ^ e 7 = 7 * 7 ^ (e 7 - 1) := by
    conv_lhs => rw [show e 7 = e 7 - 1 + 1 by omega, pow_succ']
  have hpw : p ^ e p = p * p ^ (e p - 1) := by
    conv_lhs => rw [show e p = e p - 1 + 1 by omega, pow_succ']
  let restProduct := q₁ ^ e q₁ * primePowerProduct fs
  have hb : b = (7 ^ e 7) * (p ^ e p) * restProduct := by
    have h := hprod.symm
    simp only [OddWeirdCoverage13.weightedProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Nat.mul_one] at h
    simpa [restProduct, fs, primePowerProduct, Nat.mul_assoc] using h
  have hred : smaller * extra = n := by
    rw [hn, hb, hrw, hpw]
    change (base * q₁ ^ e q₁ * primePowerProduct fs) * (7 ^ (e 7 - 1) * p ^ (e p - 1)) = _
    unfold base
    unfold restProduct
    ring
  have hbasePrime : ∀ r ∈ ([q₁, q₂, q₃, q₄, q₅, q₆] : List ℕ),
      ¬ r ∣ base := by
    intro r hr
    exact prime_not_dvd_seed (hpr r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
      hp hpmin ((List.pairwise_cons.mp ho).1 _ hr)
  have hbase0 : base ≠ 0 := by
    exact Nat.mul_ne_zero (by decide) hp.ne_zero
  obtain ⟨hi, hhi, hseed⟩ := uniform_base p hpmin hpmax hp
  have hminHi : 122762871 ≤ 2 * hi := by
    exact (Nat.mul_le_mul_left (3 ^ 13 * 7) hpmin).trans hhi
  let m₁ := base * q₁ ^ e q₁
  let hi₁ := hi * geometric q₁ (e q₁)
  have hlo : 243 ≤ hi := by omega
  have hbaseNo : ∀ d ∈ base.divisors, d ≠ 0 ∧ ¬ q₁ ∣ d := by
    intro d hd
    have hdiv := (Nat.mem_divisors.mp hd).1
    exact ⟨fun hz => hbase0 (Nat.zero_dvd.mp (hz ▸ hdiv)),
      fun h => hbasePrime q₁ (by simp) (h.trans hdiv)⟩
  have hlayers := covers_powerLayers hq₁ hbaseNo hseed hlo (by decide : (0 : ℕ) < 243)
    (first_augmentation_fits hq₁max hminHi) (e q₁)
  have hsub₁ : powerLayers q₁ base.divisors (e q₁) ⊆ m₁.divisors :=
    powerLayers_divisors_subset hbase0 hq₁.ne_zero (by rfl)
  have hgeoPositive (a : ℕ) : 1 ≤ geometric q₁ a := by
    exact (Nat.pow_pos hq₁.pos).trans_le (OddWeirdInterval13.pow_le_geometric q₁ a)
  have hgeo₁ : 14 ≤ geometric q₁ (e q₁) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
    rw [hj, geometric]
    have hqPow : q₁ ≤ q₁ ^ (j + 1) := by
      simpa using Nat.pow_le_pow_right hq₁.pos (show 1 ≤ j + 1 by omega)
    have hjp := hgeoPositive j
    omega
  have hlargeHi₁ : 859340097 ≤ hi₁ :=
    width_after_first_augmentation hminHi
      (by rw [Nat.mul_comm 14]; exact Nat.mul_le_mul_left hi hgeo₁)
  have hremaining : ∀ r ∈ fs, r.1.Prime ∧ (¬ r.1 ∣ m₁) ∧
      243 + r.1 * 243 ≤ hi₁ + 1 := by
    intro r hr
    obtain ⟨hprime, hgt, hle⟩ := hfs r hr
    have hpq₁ : p < q₁ := (List.pairwise_cons.mp ho).1 _ (by simp)
    refine ⟨hprime, ?_, later_augmentation_fits (hle.trans hq6max) hlargeHi₁⟩
    intro hdvd
    rcases hprime.dvd_mul.mp hdvd with hd | hd
    · exact prime_not_dvd_seed hprime hp hpmin (hpq₁.trans hgt) hd
    · exact hgt.ne (Nat.prime_dvd_prime_iff_eq hprime hq₁ |>.mp (hprime.dvd_of_dvd_pow hd)).symm
  have hm₁ : m₁ ≠ 0 := Nat.mul_ne_zero hbase0 (pow_ne_zero _ hq₁.ne_zero)
  have hcov := grow_remaining hm₁ hsub₁ hlayers (show 243 ≤ hi₁ by omega)
    (by decide : (0 : ℕ) < 243) hfsNodup hremaining
  let endHi := hi₁ * widthMultiplier fs
  have hwidth : smaller ≤ 2 * endHi := by
    calc
      _ ≤ (2 * hi) * geometric q₁ (e q₁) * widthMultiplier fs :=
        Nat.mul_le_mul (Nat.mul_le_mul hhi (OddWeirdInterval13.pow_le_geometric q₁ _))
          product_le_multiplier
      _ = _ := by unfold endHi hi₁; ring
  have htailFloor : 6685346471 ≤ 7 * p * restProduct := by
    have hsupportFloor : 6685346471 ≤ ([7, p, q₁, q₂, q₃, q₄, q₅, q₆] : List ℕ).prod :=
      ((by decide : 6685346471 ≤ (7436429 : ℕ) * 29 * 31).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq5min) hq6min)).trans hfloor
    have htailProd := OddWeirdCoverage13.product_le_weighted e (ps := [q₁, q₂, q₃, q₄, q₅, q₆])
      (fun r hr => (hpr r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).two_le)
      (fun r hr => he r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
    have htail' : ([q₁, q₂, q₃, q₄, q₅, q₆] : List ℕ).prod ≤ restProduct := by
      simpa [OddWeirdCoverage13.weightedProd, fs, restProduct, primePowerProduct] using htailProd
    apply hsupportFloor.trans
    simpa only [List.prod_cons, Nat.mul_assoc] using Nat.mul_le_mul_left (7 * p) htail'
  have hExtraPos : 0 < extra := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hp.pos)
  have hExtraProd : 6685346471 * extra ≤ b := by
    apply (Nat.mul_le_mul_right extra htailFloor).trans
    rw [hb, hrw, hpw]
    unfold extra
    ring_nf
    exact le_rfl
  have hExtra := small_seed_exponents hExtraProd hlimit
  have hNwidth : 1594323 * b ≤ 2 * endHi * extra := by
    have h := Nat.mul_le_mul_right extra hwidth
    rw [hred, hn] at h
    exact h
  have hEHi := hsmall.le.trans (reduced_base_suffices hExtraPos hExtra hNwidth)
  have hEn : excess < n := hsmall.trans_le (by rw [hn]; exact Nat.mul_le_mul_right b (by decide))
  have hnPos := Nat.zero_le excess |>.trans_lt hEn
  have hdiv : smaller ∣ n := ⟨extra, hred.symm⟩
  have hsub : smaller.divisors ⊆ n.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hdiv, hnPos.ne'⟩
  exact pseudoperfect_of_covered_excess hnPos hEn hbalance (enlarge_cover hsub hcov) hexcess hEHi

end OddWeirdDensity13

namespace OddWeirdExponent13

open ArithmeticFunction
open scoped sigma

/-- In the linear last-prime case, the two divisor-sum tests give opposite bounds
for the same prime. The caller supplies the products for the already chosen factors. -/
theorem last_prime_interval {a s aPrev sPrev p : ℕ}
    (ha : s < a) (hp : sPrev < aPrev)
    (hab : a * p < s * (p + 1))
    (hdef : sPrev * (p + 1) < aPrev * p) :
    sPrev / (aPrev - sPrev) + 1 ≤ p ∧ p ≤ (s - 1) / (a - s) := by
  have hlower : sPrev < p * (aPrev - sPrev) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm p aPrev, Nat.mul_comm p sPrev]
    rw [Nat.mul_succ] at hdef
    omega
  have hupper : p * (a - s) ≤ s - 1 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm p a, Nat.mul_comm p s]
    rw [Nat.mul_succ] at hab
    omega
  exact ⟨Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).2 hlower),
    (Nat.le_div_iff_mul_le (by omega)).2 hupper⟩

/-- Bounding the geometric sum of any prime power also bounds the prime itself. -/
theorem last_prime_upper {a s p e : ℕ} (ha : s < a) (hp : 2 ≤ p)
    (hab : a * p ^ e < s * ∑ i ∈ Finset.range (e + 1), p ^ i) :
    p ≤ (a - 1) / (a - s) := by
  let g := ∑ i ∈ Finset.range (e + 1), p ^ i
  have hg : g * (p - 1) + 1 = p ^ (e + 1) := by
    dsimp [g]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using geom_sum_mul_add (p - 1) (e + 1)
  have hmul := Nat.mul_lt_mul_of_pos_right hab (show 0 < p - 1 by omega)
  change a * p ^ e * (p - 1) < s * g * (p - 1) at hmul
  have hbound : (a - s) * p < a := by
    have hlt : a * (p - 1) * p ^ e < s * p * p ^ e := calc
      a * (p - 1) * p ^ e < s * (g * (p - 1)) := by
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul
      _ ≤ s * p * p ^ e := by
        rw [Nat.mul_assoc, ← Nat.pow_succ']
        have hgeom : g * (p - 1) ≤ p ^ (e + 1) := by omega
        exact Nat.mul_le_mul_left _ hgeom
    have hcmp := Nat.lt_of_mul_lt_mul_right hlt
    rw [Nat.mul_sub_left_distrib, Nat.mul_one] at hcmp
    rw [Nat.sub_mul]
    omega
  exact (Nat.le_div_iff_mul_le (by omega)).2
    (show p * (a - s) ≤ a - 1 by rw [Nat.mul_comm]; omega)

/-- Without the largest prime, every prime is at most 9183. The other six
cofactor primes already contribute at least 7 * 11 * 13 * 17 * 19 * 23. -/
theorem nonfinal_factor_bound {cofactor rest p q : ℕ}
    (hrest : 7436429 ≤ rest) (hpq : p ≤ q) (hdiv : rest * p * q ≤ cofactor)
    (hlimit : cofactor ≤ 627225474386306) : p ≤ 9183 := by
  by_contra! h
  have hp : 9184 ≤ p := by omega
  have hq := hp.trans hpq
  have hlower : 7436429 * 9184 * 9184 ≤ rest * p * q :=
    Nat.mul_le_mul (Nat.mul_le_mul hrest hp) hq
  have hbad : ¬ (7436429 : ℕ) * 9184 * 9184 ≤ 627225474386306 := by decide +kernel
  exact hbad (hlower.trans (hdiv.trans hlimit))

/-- The supremum q/(q-1) for the abundancy of a prime power decreases with q,
expressed using integer cross multiplication. -/
theorem prime_ratio_decreases {p q : ℕ} (hpq : p ≤ q) :
    q * (p - 1) ≤ p * (q - 1) := by
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_one, Nat.mul_comm q p]
  omega

/-- Removing proper divisors whose sum is the abundance leaves a sum equal to n. -/
theorem pseudoperfect_of_abundance_certificate {n : ℕ} (hn : 0 < n) (w : List ℕ)
    (hno : w.Nodup) (hdiv : ∀ d ∈ w, d ∣ n ∧ d < n)
    (hs : 2 * n + w.sum = σ 1 n) : n.Pseudoperfect := by
  have hsub : w.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdiv d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ w.toFinset, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff (f := id) hsub
  have hw : w.toFinset.sum id = w.sum := by simpa using List.sum_toFinset id hno
  rw [hw] at hadd
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  change (∑ i ∈ n.properDivisors \ w.toFinset, i) + w.sum = ∑ i ∈ n.properDivisors, i at hadd
  omega

private def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun (p, e) => p ^ e).prod

private def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geometric p e + p ^ (e + 1)

private theorem geometric_eq_sum (p e : ℕ) :
    geometric p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geometric]
  | succ e ih => rw [Finset.sum_range_succ, geometric, ih]

private def sigmaProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun (p, e) => geometric p e).prod

private def checkFactors : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, e) :: rest =>
    (decide (2 ≤ p) && (p.minFac == p) && ((p ^ e).gcd (factorProduct rest) == 1)) && checkFactors rest

private theorem sigma_of_factors (factors : List (ℕ × ℕ)) (hf : checkFactors factors = true) :
    σ 1 (factorProduct factors) = sigmaProduct factors := by
  induction factors with
  | nil => simp [factorProduct, sigmaProduct]
  | cons pair rest ih =>
    obtain ⟨p, e⟩ := pair
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨⟨⟨hp2, hpmin⟩, hg⟩, hr⟩ := hf
    have hp := Nat.prime_def_minFac.mpr ⟨hp2, hpmin⟩
    have hc : (p ^ e).Coprime (factorProduct rest) := hg
    change σ 1 (p ^ e * factorProduct rest) =
      geometric p e * sigmaProduct rest
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply_prime_pow hp, ih hr,
      geometric_eq_sum]

private theorem factors_certificate (factors : List (ℕ × ℕ)) (w : List ℕ)
    (hf : checkFactors factors = true) (hn : 0 < factorProduct factors)
    (hno : w.Nodup) (hdiv : ∀ d ∈ w, d ∣ factorProduct factors ∧ d < factorProduct factors)
    (hs : 2 * factorProduct factors + w.sum = sigmaProduct factors) :
    (factorProduct factors).Pseudoperfect :=
  pseudoperfect_of_abundance_certificate hn w hno hdiv (hs.trans (sigma_of_factors factors hf).symm)

private def firstFactors : List (ℕ × ℕ) :=
  [(3, 13), (7, 1), (19, 1), (43, 1), (47, 1), (53, 1), (61, 1), (73, 1), (97, 1)]

private def firstWitness : List ℕ :=
  [2723655546423, 3921436557, 49030353, 38703, 47, 43, 21, 19, 9, 7, 3, 1]

private def mergeAscending : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeAscending fuel xs (y :: ys)
    else y :: mergeAscending fuel (x :: xs) ys

private def divisorsThrough (bound : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let tail := divisorsThrough bound rest
    (List.range (e + 1)).foldl (fun ds k =>
      let power := p ^ k
      let multiples := (tail.map (power * ·)).takeWhile (· ≤ bound)
      mergeAscending (ds.length + multiples.length) ds multiples) []

private def greedyPrefix (omitted : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: ds, target =>
    if target ≤ 8192 then []
    else if d ≤ target ∧ d ≠ omitted then d :: greedyPrefix omitted ds (target - d)
    else greedyPrefix omitted ds target

private def tailChoices : List ℕ → ℕ → List ℕ
  | [], _ => []
  | d :: ds, code =>
    if code = 0 then []
    else if code % 2 = 1 then d :: tailChoices ds (code / 2)
    else tailChoices ds (code / 2)

private def replay (factors : List (ℕ × ℕ)) (code : ℕ) : List ℕ :=
  let abundance := sigmaProduct factors - 2 * factorProduct factors
  let ds := divisorsThrough abundance factors
  let choices := code / 2 ^ 50
  let omission := choices % 2 ^ 12
  let omitted := if omission = 0 then 0 else ds[omission - 1]?.getD 0
  greedyPrefix omitted ds.reverse abundance ++ tailChoices ds (choices / 2 ^ 12)

private def largestProduct (bound : ℕ) : ℕ → List ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, best => best
  | _ + 1, [], _, best => best
  | _ + 1, _, [], best => best
  | fuel + 1, x :: xs, y :: ys, best =>
    let d := x * y
    if d ≤ bound then largestProduct bound fuel xs (y :: ys) (max best d)
    else largestProduct bound fuel (x :: xs) ys best

private def greedySplit (left right : List ℕ) (fuel omitted : ℕ) :
    ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | steps + 1, target, bound =>
    if target ≤ 8192 then []
    else
      let d := largestProduct bound fuel left right 0
      if d = 0 then []
      else if d = omitted then greedySplit left right fuel omitted steps target (d - 1)
      else d :: greedySplit left right fuel omitted steps (target - d) (min (d - 1) (target - d))

private def replaySplit (factors : List (ℕ × ℕ)) (omitted mask : ℕ) : List ℕ :=
  let abundance := sigmaProduct factors - 2 * factorProduct factors
  let left := divisorsThrough abundance (factors.take 3)
  let right := (divisorsThrough abundance (factors.drop 3)).reverse
  let ds := divisorsThrough (min 8192 abundance) factors
  greedySplit left right (left.length + right.length) omitted 64 abundance abundance ++
    tailChoices ds mask

private def divisorAt : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | (p, e) :: rest, rank => p ^ (rank % (e + 1)) * divisorAt rest (rank / (e + 1))

private def largeChoices (factors : List (ℕ × ℕ)) (radix : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, code =>
    if code = 0 then []
    else divisorAt factors (code % radix) :: largeChoices factors radix fuel (code / radix)

private def directWitness (factors : List (ℕ × ℕ)) (code : ℕ) : List ℕ :=
  let modulus := 2 ^ (code % 128)
  let combined := code / 128
  let divisorCount := (factors.map fun (_, e) => e + 1).prod
  tailChoices (divisorsThrough 1024 factors) (combined % modulus) ++
    largeChoices factors divisorCount 40 (combined / modulus)

private def rankedFactors : List (Array ℕ) → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | primes :: rest, code, exponentBits =>
    let p := primes[code % primes.size]?.getD 0
    (p, 1 + exponentBits % 2) :: rankedFactors rest (code / primes.size) (exponentBits / 2)

private def decodeFactors (options : List (Array ℕ)) (code : ℕ) : List (ℕ × ℕ) :=
  let exponentBits := code % 64
  (3, 13) :: (7, 1 + exponentBits % 2) ::
    rankedFactors options (code / 64) (exponentBits / 2)

private def distinct : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

private theorem nodup_of_distinct {w : List ℕ} (h : distinct w = true) : w.Nodup := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

private def checkWitness (factors : List (ℕ × ℕ)) (w : List ℕ) : Bool :=
  let n := factorProduct factors
  (decide (0 < n) && distinct w && (2 * n + w.sum == sigmaProduct factors)) &&
    w.all (fun d => (n % d == 0) && decide (d < n))

private def checkReplay (factors : List (ℕ × ℕ)) (code : ℕ) : Bool :=
  checkWitness factors (replay factors code)

private theorem pseudoperfect_of_check (factors : List (ℕ × ℕ)) (w : List ℕ)
    (hf : checkFactors factors = true) (h : checkWitness factors w = true) :
    (factorProduct factors).Pseudoperfect := by
  obtain ⟨hl, hr⟩ := (Bool.and_eq_true _ _).mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
  obtain ⟨⟨hn, hu⟩, hs⟩ := hl
  apply factors_certificate factors w hf hn (nodup_of_distinct hu) _ hs
  intro d hd
  have hd' := List.all_eq_true.mp hr d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd'
  exact ⟨Nat.dvd_of_mod_eq_zero hd'.1, hd'.2⟩

private theorem pseudoperfect_of_replay (factors : List (ℕ × ℕ)) (code : ℕ)
    (hf : checkFactors factors = true) (h : checkReplay factors code = true) :
    (factorProduct factors).Pseudoperfect :=
  pseudoperfect_of_check factors (replay factors code) hf h

private def factorRadix : ℕ := 54213371874816

private def checkRankedRow (options : List (Array ℕ)) (row : ℕ) : Bool :=
  let factors := decodeFactors options (row % factorRadix)
  checkFactors factors && checkWitness factors (directWitness factors (row / factorRadix))

private theorem pseudoperfect_of_ranked_row {options : List (Array ℕ)} {rows : List ℕ}
    {row : ℕ} (hm : row ∈ rows) (hcheck : rows.all (checkRankedRow options) = true) :
    (factorProduct (decodeFactors options (row % factorRadix))).Pseudoperfect := by
  have hr := List.all_eq_true.mp hcheck row hm
  obtain ⟨hf, hw⟩ := (Bool.and_eq_true _ _).mp hr
  exact pseudoperfect_of_check _ _ hf hw

private def ranks : List (Array ℕ) := [
#[11, 13, 17, 19, 23, 29, 31],
#[19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
#[29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137],
#[37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 269],
#[43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449],
#[53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 911, 919, 929, 937, 941, 947, 967, 971, 977, 983, 991, 997, 1009, 1019, 1021, 1039, 1087, 1093, 1097, 1117, 1151, 1193],
#[61, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4519, 4523, 4547, 4549, 4567, 4583, 4603, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4723, 4729, 4751, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4877, 4889, 4903, 4909, 4931, 4933, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5413, 5417, 5419, 5443, 5449, 5471, 5477, 5479, 5501, 5503, 5507, 5557, 5563, 5569, 5573, 5581, 5623, 5639, 5641, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5779, 5783, 5791, 5807, 5813, 5821, 5861, 5867, 5869, 5879, 5881, 5897, 5923, 5927, 5987, 6007, 6011, 6101, 6143, 6151, 6163, 6173, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6323, 6329, 6337, 6343, 6359, 6361, 6367, 6373, 6379, 6449, 6451, 6469, 6473, 6491, 6577, 6581, 6637, 6653, 6673, 6679, 6689, 6691, 6703, 6709, 6719, 6803, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 7103, 7151, 7159, 7229, 7237, 7243, 7247, 7253, 7297, 7307, 7309, 7321, 7331, 7333, 7433, 7451, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7589, 7591, 7603, 7607, 7639, 7643, 7649, 7669, 7673, 7789, 7793, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7933, 7937, 7949, 7951, 8329, 8353, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8513, 8521, 8527, 8537, 8539, 8573, 8581, 8597, 8599, 8887, 8893, 8929, 8933, 8941, 8951, 9173, 9181, 9187, 9199, 9337, 9341, 9343, 9349, 9467, 9473, 9479, 9491, 9497, 9587, 9719, 9721, 9733, 9739, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9887, 9901, 9907, 9923, 10099, 10103, 10111, 10133, 10139, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12197, 12203, 12211, 12227, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959]
]

private structure CheckedWitnessBlock where
  rows : List ℕ
  verified : rows.all (checkRankedRow ranks) = true

private def wb0 : CheckedWitnessBlock := ⟨[
0x62342ee46e435898254b8727562c40,0x4cb780a6aa762503c2761655a034f0bdb2c0,0x17026ae05b12968ae88ec3662b2e05080,0x4d40c800403a3ffd0a1514d285bd92f640], by decide +kernel⟩

private def witnessBlocks : List CheckedWitnessBlock := [
wb0
]

def rows : Array ℕ := (witnessBlocks.flatMap CheckedWitnessBlock.rows).toArray

def cofactor (row : ℕ) : ℕ :=
  factorProduct (decodeFactors ranks (row % factorRadix)).tail

theorem row_sound {row : ℕ} (hm : row ∈ rows.toList) : (3 ^ 13 * cofactor row).Pseudoperfect := by
  rw [rows, List.toList_toArray] at hm
  obtain ⟨block, _, hm⟩ := List.mem_flatMap.mp hm
  exact pseudoperfect_of_ranked_row hm block.verified

end OddWeirdExponent13

private def Exponent13Claim : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    3 ∣ n → n.primeFactors.card = 9 → ¬ 5 ∣ n → 7 ∣ n → n.factorization 3 = 13 → n.Pseudoperfect

private theorem exponent13_of_closed_search
    (hcheck : ∀ j : ℕ, j < 17 →
      OddWeirdCoverage13.scan coveredCofactor13 OddWeirdPrimeWheel13.primes
        7 11 (7 ^ (j + 1)) (OddWeirdCoverage13.geometric 7 (j + 1)) = true) :
    Exponent13Claim := by
  intro n hn ho ha hd _h3 hc h5 h7 he
  apply OddWeirdCoverage13.exponent13_covered coveredCofactor13 OddWeirdPrimeWheel13.primes
    OddWeirdPrimeWheel13.sorted OddWeirdPrimeWheel13.safe OddWeirdPrimeWheel13.complete
    hcheck n hn ho ha hd hc h5 h7 he
  intro e b sigma p q₁ q₂ q₃ q₄ q₅ q₆ hb hlimit haccepted hsorted hpr hexponents hprod hab hdef hsum
  simp only [coveredCofactor13, Bool.or_eq_true_iff] at haccepted
  rcases haccepted with hresidue | hrow
  · have hresidue := of_decide_eq_true hresidue
    let excess := 2391484 * sigma - 3188646 * b
    have hexpos : 0 < excess := Nat.sub_pos_of_lt hab
    have hbalance : 2391484 * sigma = 3188646 * b + excess := by
      exact (Nat.add_sub_of_le hab.le).symm
    have hlarge : 243 ≤ excess := by
      by_contra! hsmall
      exact (not_le_of_gt hresidue)
        (OddWeirdInterval13.small_excess_residue hexpos (by omega) hbalance)
    have hsmall := OddWeirdExcessBounds13.excess_lt_twice_cofactor hdef hbalance
    have hproper : (∑ d ∈ n.properDivisors, d) = n + excess := by
      have hcoef : n + n = 3188646 * b := by
        rw [← two_mul, hb, ← Nat.mul_assoc]
        rfl
      refine Nat.add_right_cancel (m := n) ?_
      calc
        _ = 2391484 * sigma := by rwa [← Nat.sum_divisors_eq_sum_properDivisors_add_self]
        _ = (n + n) + excess := by rw [hcoef]; exact hbalance
        _ = _ := by ac_rfl
    exact OddWeirdDensity13.large_excess_from_factors e hb hlimit hsorted hpr hexponents hprod
      hlarge hsmall hproper
  · have hchecked : exceptions13 = OddWeirdExponent13.rows.toList.map OddWeirdExponent13.cofactor := by
      decide +kernel
    rw [hchecked] at hrow
    simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hrow
    obtain ⟨row, hm, hrow⟩ := hrow
    rw [hb, ← hrow]
    exact OddWeirdExponent13.row_sound hm

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1.H2 :=
  exponent13_of_closed_search OddWeirdCoverage13.checkExponent13


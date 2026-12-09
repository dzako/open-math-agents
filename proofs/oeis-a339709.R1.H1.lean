import OMAReductions.R_oeis_a339709_R1

open OMA.S_oeis_a339709
open scoped BigOperators

private def scanFactor (n i : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 => if n % i = 0 then i else scanFactor n (i + 1) fuel

private theorem scanFactor_eq (n i fuel : ℕ) (hi : 2 ≤ i) (hlo : i ≤ n.minFac)
    (hhi : n.minFac < i + fuel ∨ n.minFac = n) :
    scanFactor n i fuel = n.minFac := by
  induction fuel generalizing i with
  | zero =>
    rw [scanFactor]
    omega
  | succ fuel ih =>
    rw [scanFactor]
    split
    · rename_i h
      exact Nat.le_antisymm hlo (Nat.minFac_le_of_dvd hi (Nat.dvd_of_mod_eq_zero h))
    · rename_i h
      have hs : i < n.minFac := by
        by_contra! hle
        have he : i = n.minFac := by omega
        exact h (Nat.mod_eq_zero_of_dvd (he ▸ Nat.minFac_dvd n))
      exact ih (i + 1) (by omega) (by omega) (by omega)

private theorem scanFactor100 (n : ℕ) (hn : 2 ≤ n) (hb : n ≤ 10000) :
    scanFactor n 2 99 = n.minFac := by
  have h2 := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  apply scanFactor_eq n 2 99 (by decide) h2
  by_cases hp : n.Prime
  · exact Or.inr hp.minFac_eq
  · left
    by_contra! hc
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hp
    have hh := Nat.mul_le_mul hc hc
    rw [pow_two] at hsq
    omega

private def quickPrime (n : ℕ) : Prop := 2 ≤ n ∧ scanFactor n 2 99 = n
private instance (n : ℕ) : Decidable (quickPrime n) :=
  inferInstanceAs (Decidable (2 ≤ n ∧ scanFactor n 2 99 = n))

private theorem quickPrime_iff (n : ℕ) (hn : n ≤ 10000) : quickPrime n ↔ n.Prime := by
  rw [Nat.prime_def_minFac]
  change (2 ≤ n ∧ scanFactor n 2 99 = n) ↔ _
  exact and_congr_right (fun h => by rw [scanFactor100 n h hn])

private def quickSemi (n : ℕ) : Prop := 2 ≤ n ∧ quickPrime (n / scanFactor n 2 99)
private instance (n : ℕ) : Decidable (quickSemi n) :=
  inferInstanceAs (Decidable (2 ≤ n ∧ quickPrime (n / scanFactor n 2 99)))

private theorem quickSemi_iff (n : ℕ) (hn : n ≤ 10000) :
    quickSemi n ↔ ArithmeticFunction.cardFactors n = 2 := by
  rcases n with _ | _ | n
  · simp [quickSemi]
  · simp [quickSemi]
  · have h2 : 2 ≤ n + 2 := by omega
    change (2 ≤ n + 2 ∧ quickPrime ((n + 2) / scanFactor (n + 2) 2 99)) ↔ _
    rw [and_iff_right h2, scanFactor100 _ h2 hn,
      quickPrime_iff _ ((Nat.div_le_self _ _).trans hn),
      ← ArithmeticFunction.cardFactors_eq_one_iff_prime]
    simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_add_two]


/- The sparse masks store odd primes in ascending order and semiprimes in descending order. -/
private def primeMask : ℕ := 0x20800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28a8
private def semiMask : ℕ := 0x14c60cc0e604a2c488484e2e004226e08c0ec0268480c2a040ec8ee84028028c24a04402a26e8842a686284024c8208c42e4222a8420080e2c404a84c8888c826a068ac682c24c082a4a0800240648e00082042a428a86e2608ca02480c8a42620688ac2620ac00224e0a004ca06048a6880c8e40c220a26880c2488a42620402008e602a0208ac004280262840aeca84a0a84804a266a24206044a20a8e22804c0c2040ac4088a2ea6824a026aa88e822c0000c800488c88c04008c28c84282c84020a884808a402000460282e4a64802868aa00262cc0622208248ec842800aa2204ac082ea0a8c08040602e824822a284ae804aa6808e82400800684284caa024428c00024e800a660040282a0a2c8e4a628482e02a400c88c20202282004e02aa682040082e08400422042082068e0248a4e0a42a2a2c828ae0008808046a6a8cc28426c26022a04e0ac0808008000088000e00e02600ac02820a00402aa4222028c06626804880c2c4284a0aa0c2a024c0cca62a40a08842a2226088682880c2aea608c022c262aa484080208ca4a064260a6c2040a88ca822a0088480604c80a800880a2e04ca08268220a640a204080c28c82c084a000028240a484602822e02004082286a80ca802220e0022a0c0048668642000c8a20248a4806a0a888024e88020286e0800800288488ea00caac24c04800402ca28064a080422008ac82a84024a820064a44a28ac0208066008028044a842ce222268aac0280a02860280a8a0820c2e8068226088082a460680ac020000aec840a240aca048e08288642a800a0028600cca042c8ac80202ac28486ca0c8420420202c286aa68aa220c0e824802224020420406020202888088600802880c808868a0604aac4824022a08a0824a88886422282086a0040c8a2a26808020c20826c86a02488caa624c24804a0240448a402026c88804888c048a0000c2a8840820066a04ae4aaa02a8c080002624804002620c0e0a02020a68a2c8008c224824000c8020e000084002820ca4a840acc2202a8a0a20a8ec888a6028484a0208248ca0042282a420420802e868068aa800280402086e880282040a082800082042c682800402486a0a0a622420aca6802e220002a08a6ca64220aac000a00000228a448ac8a4a268480462208240480220c40a0264a88028844200a8a84a84022220008c00282a84880c0462cca0080000824082620808602c8882c4a6284c22ca002ec202a0ea8884ea02a402a80048242e084a20c8aca04a202028622002e4068a208a42248e8826a22268a0c02c204200a080882402442002420200040c8848aa02a88462a0a42020004844a208480a0a24068a86a2022822c24226c04a26e02000426a208a0800428000882a0e88a0a6c0c0a62a44aa48aa20a2002c4804280aaaa488e000804e88ca20806200002a4e860060800284864822a28a24a0228020202e2a88400448008e482826ca2a26a0640a004ca8886206220c0282288008a002ca880442020408a480602024a020a088c02688088c000006420a00282c8a42628e8860220a08044008a48082804a242cc060a800a8a2084c822a2e02402282006802600c884208208a8428822224406806ca0c006820060ac280026882006a00020004ca040480082880ca80c2282020088acacc0488642a0806048822226a28022200a208042200480eaa028c0008a0488402004820806c840840aa600c88006e2408a8884a2eaac

private def maskSpec (n : ℕ) : Prop :=
  primeMask.testBit n = decide (quickPrime n ∧ n ≠ 2) ∧
  semiMask.testBit (10000 - n) = decide (quickSemi n)
private instance (n : ℕ) : Decidable (maskSpec n) :=
  inferInstanceAs (Decidable (primeMask.testBit n = decide (quickPrime n ∧ n ≠ 2) ∧ semiMask.testBit (10000 - n) = decide (quickSemi n)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock0 : ∀ i : Fin 128, maskSpec (i.val + 0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock128 : ∀ i : Fin 128, maskSpec (i.val + 128) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock256 : ∀ i : Fin 128, maskSpec (i.val + 256) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock384 : ∀ i : Fin 128, maskSpec (i.val + 384) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock512 : ∀ i : Fin 128, maskSpec (i.val + 512) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock640 : ∀ i : Fin 128, maskSpec (i.val + 640) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock768 : ∀ i : Fin 128, maskSpec (i.val + 768) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock896 : ∀ i : Fin 128, maskSpec (i.val + 896) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock1024 : ∀ i : Fin 128, maskSpec (i.val + 1024) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock1152 : ∀ i : Fin 128, maskSpec (i.val + 1152) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock1280 : ∀ i : Fin 128, maskSpec (i.val + 1280) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock1408 : ∀ i : Fin 128, maskSpec (i.val + 1408) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock1536 : ∀ i : Fin 128, maskSpec (i.val + 1536) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock1664 : ∀ i : Fin 128, maskSpec (i.val + 1664) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock1792 : ∀ i : Fin 128, maskSpec (i.val + 1792) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock1920 : ∀ i : Fin 128, maskSpec (i.val + 1920) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock2048 : ∀ i : Fin 128, maskSpec (i.val + 2048) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock2176 : ∀ i : Fin 128, maskSpec (i.val + 2176) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock2304 : ∀ i : Fin 128, maskSpec (i.val + 2304) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock2432 : ∀ i : Fin 128, maskSpec (i.val + 2432) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock2560 : ∀ i : Fin 128, maskSpec (i.val + 2560) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock2688 : ∀ i : Fin 128, maskSpec (i.val + 2688) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock2816 : ∀ i : Fin 128, maskSpec (i.val + 2816) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock2944 : ∀ i : Fin 128, maskSpec (i.val + 2944) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock3072 : ∀ i : Fin 128, maskSpec (i.val + 3072) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock3200 : ∀ i : Fin 128, maskSpec (i.val + 3200) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock3328 : ∀ i : Fin 128, maskSpec (i.val + 3328) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock3456 : ∀ i : Fin 128, maskSpec (i.val + 3456) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock3584 : ∀ i : Fin 128, maskSpec (i.val + 3584) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock3712 : ∀ i : Fin 128, maskSpec (i.val + 3712) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock3840 : ∀ i : Fin 128, maskSpec (i.val + 3840) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock3968 : ∀ i : Fin 128, maskSpec (i.val + 3968) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock4096 : ∀ i : Fin 128, maskSpec (i.val + 4096) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock4224 : ∀ i : Fin 128, maskSpec (i.val + 4224) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock4352 : ∀ i : Fin 128, maskSpec (i.val + 4352) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock4480 : ∀ i : Fin 128, maskSpec (i.val + 4480) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock4608 : ∀ i : Fin 128, maskSpec (i.val + 4608) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock4736 : ∀ i : Fin 128, maskSpec (i.val + 4736) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock4864 : ∀ i : Fin 128, maskSpec (i.val + 4864) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock4992 : ∀ i : Fin 128, maskSpec (i.val + 4992) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock5120 : ∀ i : Fin 128, maskSpec (i.val + 5120) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock5248 : ∀ i : Fin 128, maskSpec (i.val + 5248) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock5376 : ∀ i : Fin 128, maskSpec (i.val + 5376) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock5504 : ∀ i : Fin 128, maskSpec (i.val + 5504) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock5632 : ∀ i : Fin 128, maskSpec (i.val + 5632) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock5760 : ∀ i : Fin 128, maskSpec (i.val + 5760) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock5888 : ∀ i : Fin 128, maskSpec (i.val + 5888) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock6016 : ∀ i : Fin 128, maskSpec (i.val + 6016) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock6144 : ∀ i : Fin 128, maskSpec (i.val + 6144) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock6272 : ∀ i : Fin 128, maskSpec (i.val + 6272) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock6400 : ∀ i : Fin 128, maskSpec (i.val + 6400) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock6528 : ∀ i : Fin 128, maskSpec (i.val + 6528) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock6656 : ∀ i : Fin 128, maskSpec (i.val + 6656) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock6784 : ∀ i : Fin 128, maskSpec (i.val + 6784) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock6912 : ∀ i : Fin 128, maskSpec (i.val + 6912) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock7040 : ∀ i : Fin 128, maskSpec (i.val + 7040) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock7168 : ∀ i : Fin 128, maskSpec (i.val + 7168) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock7296 : ∀ i : Fin 128, maskSpec (i.val + 7296) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock7424 : ∀ i : Fin 128, maskSpec (i.val + 7424) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock7552 : ∀ i : Fin 128, maskSpec (i.val + 7552) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock7680 : ∀ i : Fin 128, maskSpec (i.val + 7680) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock7808 : ∀ i : Fin 128, maskSpec (i.val + 7808) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock7936 : ∀ i : Fin 128, maskSpec (i.val + 7936) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock8064 : ∀ i : Fin 128, maskSpec (i.val + 8064) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock8192 : ∀ i : Fin 128, maskSpec (i.val + 8192) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock8320 : ∀ i : Fin 128, maskSpec (i.val + 8320) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock8448 : ∀ i : Fin 128, maskSpec (i.val + 8448) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock8576 : ∀ i : Fin 128, maskSpec (i.val + 8576) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock8704 : ∀ i : Fin 128, maskSpec (i.val + 8704) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock8832 : ∀ i : Fin 128, maskSpec (i.val + 8832) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock8960 : ∀ i : Fin 128, maskSpec (i.val + 8960) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock9088 : ∀ i : Fin 128, maskSpec (i.val + 9088) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock9216 : ∀ i : Fin 128, maskSpec (i.val + 9216) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock9344 : ∀ i : Fin 128, maskSpec (i.val + 9344) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock9472 : ∀ i : Fin 128, maskSpec (i.val + 9472) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock9600 : ∀ i : Fin 128, maskSpec (i.val + 9600) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock9728 : ∀ i : Fin 128, maskSpec (i.val + 9728) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock9856 : ∀ i : Fin 128, maskSpec (i.val + 9856) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem maskBlock9984 : ∀ i : Fin 17, maskSpec (i.val + 9984) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem masks_correct (x : ℕ) (hx : x ≤ 10000) : maskSpec x := by
  by_cases hlt4992 : x < 4992
  ·
    by_cases hlt2432 : x < 2432
    ·
      by_cases hlt1152 : x < 1152
      ·
        by_cases hlt512 : x < 512
        ·
          by_cases hlt256 : x < 256
          ·
            by_cases hlt128 : x < 128
            ·
              have h := maskBlock0 ⟨x - 0, by omega⟩
              have he : x - 0 + 0 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock128 ⟨x - 128, by omega⟩
              have he : x - 128 + 128 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt384 : x < 384
            ·
              have h := maskBlock256 ⟨x - 256, by omega⟩
              have he : x - 256 + 256 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock384 ⟨x - 384, by omega⟩
              have he : x - 384 + 384 = x := by omega
              rw [he] at h
              exact h
        ·
          by_cases hlt768 : x < 768
          ·
            by_cases hlt640 : x < 640
            ·
              have h := maskBlock512 ⟨x - 512, by omega⟩
              have he : x - 512 + 512 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock640 ⟨x - 640, by omega⟩
              have he : x - 640 + 640 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt896 : x < 896
            ·
              have h := maskBlock768 ⟨x - 768, by omega⟩
              have he : x - 768 + 768 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt1024 : x < 1024
              ·
                have h := maskBlock896 ⟨x - 896, by omega⟩
                have he : x - 896 + 896 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock1024 ⟨x - 1024, by omega⟩
                have he : x - 1024 + 1024 = x := by omega
                rw [he] at h
                exact h
      ·
        by_cases hlt1792 : x < 1792
        ·
          by_cases hlt1408 : x < 1408
          ·
            by_cases hlt1280 : x < 1280
            ·
              have h := maskBlock1152 ⟨x - 1152, by omega⟩
              have he : x - 1152 + 1152 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock1280 ⟨x - 1280, by omega⟩
              have he : x - 1280 + 1280 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt1536 : x < 1536
            ·
              have h := maskBlock1408 ⟨x - 1408, by omega⟩
              have he : x - 1408 + 1408 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt1664 : x < 1664
              ·
                have h := maskBlock1536 ⟨x - 1536, by omega⟩
                have he : x - 1536 + 1536 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock1664 ⟨x - 1664, by omega⟩
                have he : x - 1664 + 1664 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt2048 : x < 2048
          ·
            by_cases hlt1920 : x < 1920
            ·
              have h := maskBlock1792 ⟨x - 1792, by omega⟩
              have he : x - 1792 + 1792 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock1920 ⟨x - 1920, by omega⟩
              have he : x - 1920 + 1920 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt2176 : x < 2176
            ·
              have h := maskBlock2048 ⟨x - 2048, by omega⟩
              have he : x - 2048 + 2048 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt2304 : x < 2304
              ·
                have h := maskBlock2176 ⟨x - 2176, by omega⟩
                have he : x - 2176 + 2176 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock2304 ⟨x - 2304, by omega⟩
                have he : x - 2304 + 2304 = x := by omega
                rw [he] at h
                exact h
    ·
      by_cases hlt3712 : x < 3712
      ·
        by_cases hlt3072 : x < 3072
        ·
          by_cases hlt2688 : x < 2688
          ·
            by_cases hlt2560 : x < 2560
            ·
              have h := maskBlock2432 ⟨x - 2432, by omega⟩
              have he : x - 2432 + 2432 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock2560 ⟨x - 2560, by omega⟩
              have he : x - 2560 + 2560 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt2816 : x < 2816
            ·
              have h := maskBlock2688 ⟨x - 2688, by omega⟩
              have he : x - 2688 + 2688 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt2944 : x < 2944
              ·
                have h := maskBlock2816 ⟨x - 2816, by omega⟩
                have he : x - 2816 + 2816 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock2944 ⟨x - 2944, by omega⟩
                have he : x - 2944 + 2944 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt3328 : x < 3328
          ·
            by_cases hlt3200 : x < 3200
            ·
              have h := maskBlock3072 ⟨x - 3072, by omega⟩
              have he : x - 3072 + 3072 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock3200 ⟨x - 3200, by omega⟩
              have he : x - 3200 + 3200 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt3456 : x < 3456
            ·
              have h := maskBlock3328 ⟨x - 3328, by omega⟩
              have he : x - 3328 + 3328 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt3584 : x < 3584
              ·
                have h := maskBlock3456 ⟨x - 3456, by omega⟩
                have he : x - 3456 + 3456 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock3584 ⟨x - 3584, by omega⟩
                have he : x - 3584 + 3584 = x := by omega
                rw [he] at h
                exact h
      ·
        by_cases hlt4352 : x < 4352
        ·
          by_cases hlt3968 : x < 3968
          ·
            by_cases hlt3840 : x < 3840
            ·
              have h := maskBlock3712 ⟨x - 3712, by omega⟩
              have he : x - 3712 + 3712 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock3840 ⟨x - 3840, by omega⟩
              have he : x - 3840 + 3840 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt4096 : x < 4096
            ·
              have h := maskBlock3968 ⟨x - 3968, by omega⟩
              have he : x - 3968 + 3968 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt4224 : x < 4224
              ·
                have h := maskBlock4096 ⟨x - 4096, by omega⟩
                have he : x - 4096 + 4096 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock4224 ⟨x - 4224, by omega⟩
                have he : x - 4224 + 4224 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt4608 : x < 4608
          ·
            by_cases hlt4480 : x < 4480
            ·
              have h := maskBlock4352 ⟨x - 4352, by omega⟩
              have he : x - 4352 + 4352 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock4480 ⟨x - 4480, by omega⟩
              have he : x - 4480 + 4480 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt4736 : x < 4736
            ·
              have h := maskBlock4608 ⟨x - 4608, by omega⟩
              have he : x - 4608 + 4608 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt4864 : x < 4864
              ·
                have h := maskBlock4736 ⟨x - 4736, by omega⟩
                have he : x - 4736 + 4736 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock4864 ⟨x - 4864, by omega⟩
                have he : x - 4864 + 4864 = x := by omega
                rw [he] at h
                exact h
  ·
    by_cases hlt7552 : x < 7552
    ·
      by_cases hlt6272 : x < 6272
      ·
        by_cases hlt5632 : x < 5632
        ·
          by_cases hlt5248 : x < 5248
          ·
            by_cases hlt5120 : x < 5120
            ·
              have h := maskBlock4992 ⟨x - 4992, by omega⟩
              have he : x - 4992 + 4992 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock5120 ⟨x - 5120, by omega⟩
              have he : x - 5120 + 5120 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt5376 : x < 5376
            ·
              have h := maskBlock5248 ⟨x - 5248, by omega⟩
              have he : x - 5248 + 5248 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt5504 : x < 5504
              ·
                have h := maskBlock5376 ⟨x - 5376, by omega⟩
                have he : x - 5376 + 5376 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock5504 ⟨x - 5504, by omega⟩
                have he : x - 5504 + 5504 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt5888 : x < 5888
          ·
            by_cases hlt5760 : x < 5760
            ·
              have h := maskBlock5632 ⟨x - 5632, by omega⟩
              have he : x - 5632 + 5632 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock5760 ⟨x - 5760, by omega⟩
              have he : x - 5760 + 5760 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt6016 : x < 6016
            ·
              have h := maskBlock5888 ⟨x - 5888, by omega⟩
              have he : x - 5888 + 5888 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt6144 : x < 6144
              ·
                have h := maskBlock6016 ⟨x - 6016, by omega⟩
                have he : x - 6016 + 6016 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock6144 ⟨x - 6144, by omega⟩
                have he : x - 6144 + 6144 = x := by omega
                rw [he] at h
                exact h
      ·
        by_cases hlt6912 : x < 6912
        ·
          by_cases hlt6528 : x < 6528
          ·
            by_cases hlt6400 : x < 6400
            ·
              have h := maskBlock6272 ⟨x - 6272, by omega⟩
              have he : x - 6272 + 6272 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock6400 ⟨x - 6400, by omega⟩
              have he : x - 6400 + 6400 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt6656 : x < 6656
            ·
              have h := maskBlock6528 ⟨x - 6528, by omega⟩
              have he : x - 6528 + 6528 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt6784 : x < 6784
              ·
                have h := maskBlock6656 ⟨x - 6656, by omega⟩
                have he : x - 6656 + 6656 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock6784 ⟨x - 6784, by omega⟩
                have he : x - 6784 + 6784 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt7168 : x < 7168
          ·
            by_cases hlt7040 : x < 7040
            ·
              have h := maskBlock6912 ⟨x - 6912, by omega⟩
              have he : x - 6912 + 6912 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock7040 ⟨x - 7040, by omega⟩
              have he : x - 7040 + 7040 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt7296 : x < 7296
            ·
              have h := maskBlock7168 ⟨x - 7168, by omega⟩
              have he : x - 7168 + 7168 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt7424 : x < 7424
              ·
                have h := maskBlock7296 ⟨x - 7296, by omega⟩
                have he : x - 7296 + 7296 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock7424 ⟨x - 7424, by omega⟩
                have he : x - 7424 + 7424 = x := by omega
                rw [he] at h
                exact h
    ·
      by_cases hlt8832 : x < 8832
      ·
        by_cases hlt8192 : x < 8192
        ·
          by_cases hlt7808 : x < 7808
          ·
            by_cases hlt7680 : x < 7680
            ·
              have h := maskBlock7552 ⟨x - 7552, by omega⟩
              have he : x - 7552 + 7552 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock7680 ⟨x - 7680, by omega⟩
              have he : x - 7680 + 7680 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt7936 : x < 7936
            ·
              have h := maskBlock7808 ⟨x - 7808, by omega⟩
              have he : x - 7808 + 7808 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt8064 : x < 8064
              ·
                have h := maskBlock7936 ⟨x - 7936, by omega⟩
                have he : x - 7936 + 7936 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock8064 ⟨x - 8064, by omega⟩
                have he : x - 8064 + 8064 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt8448 : x < 8448
          ·
            by_cases hlt8320 : x < 8320
            ·
              have h := maskBlock8192 ⟨x - 8192, by omega⟩
              have he : x - 8192 + 8192 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock8320 ⟨x - 8320, by omega⟩
              have he : x - 8320 + 8320 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt8576 : x < 8576
            ·
              have h := maskBlock8448 ⟨x - 8448, by omega⟩
              have he : x - 8448 + 8448 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt8704 : x < 8704
              ·
                have h := maskBlock8576 ⟨x - 8576, by omega⟩
                have he : x - 8576 + 8576 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock8704 ⟨x - 8704, by omega⟩
                have he : x - 8704 + 8704 = x := by omega
                rw [he] at h
                exact h
      ·
        by_cases hlt9472 : x < 9472
        ·
          by_cases hlt9088 : x < 9088
          ·
            by_cases hlt8960 : x < 8960
            ·
              have h := maskBlock8832 ⟨x - 8832, by omega⟩
              have he : x - 8832 + 8832 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock8960 ⟨x - 8960, by omega⟩
              have he : x - 8960 + 8960 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt9216 : x < 9216
            ·
              have h := maskBlock9088 ⟨x - 9088, by omega⟩
              have he : x - 9088 + 9088 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt9344 : x < 9344
              ·
                have h := maskBlock9216 ⟨x - 9216, by omega⟩
                have he : x - 9216 + 9216 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock9344 ⟨x - 9344, by omega⟩
                have he : x - 9344 + 9344 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt9728 : x < 9728
          ·
            by_cases hlt9600 : x < 9600
            ·
              have h := maskBlock9472 ⟨x - 9472, by omega⟩
              have he : x - 9472 + 9472 = x := by omega
              rw [he] at h
              exact h
            ·
              have h := maskBlock9600 ⟨x - 9600, by omega⟩
              have he : x - 9600 + 9600 = x := by omega
              rw [he] at h
              exact h
          ·
            by_cases hlt9856 : x < 9856
            ·
              have h := maskBlock9728 ⟨x - 9728, by omega⟩
              have he : x - 9728 + 9728 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt9984 : x < 9984
              ·
                have h := maskBlock9856 ⟨x - 9856, by omega⟩
                have he : x - 9856 + 9856 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := maskBlock9984 ⟨x - 9984, by omega⟩
                have he : x - 9984 + 9984 = x := by omega
                rw [he] at h
                exact h

private def overlap (n : ℕ) : ℕ :=
  (primeMask &&& (semiMask >>> (10000 - n))) % 2^n

private theorem overlap_at (n i : ℕ) (hn : n ≤ 10000) (hi : i < n) :
    (overlap n).testBit i = decide (i.Prime ∧ i ≠ 2 ∧
      ArithmeticFunction.cardFactors (n - i) = 2) := by
  have ha : 10000 - n + i = 10000 - (n - i) := by omega
  simp only [overlap, Nat.testBit_mod_two_pow, Nat.testBit_and,
    Nat.testBit_shiftRight, hi, decide_true, Bool.true_and, ha]
  have hp := (masks_correct i (by omega)).1
  have hs := (masks_correct (n - i) (by omega)).2
  rw [hp, hs, ← Bool.decide_and (quickPrime i ∧ i ≠ 2) (quickSemi (n - i))]
  apply decide_eq_decide.mpr
  exact (and_congr (and_congr (quickPrime_iff i (by omega)) Iff.rfl)
    (quickSemi_iff (n - i) (by omega))).trans and_assoc

private theorem overlap_above (n i : ℕ) (hi : n ≤ i) :
    (overlap n).testBit i = false := by
  simp [overlap, Nat.testBit_mod_two_pow, Nat.not_lt_of_ge hi]

private def pop : ℕ → ℕ → ℕ
  | 0, x => x.testBit 0 |>.toNat
  | d + 1, x => if x = 0 then 0 else
    pop d (x % 2^(2^d)) + pop d (x >>> (2^d))

private theorem sum_split (f : ℕ → ℕ) (a b : ℕ) :
    (∑ i ∈ Finset.range (a + b), f i) =
      (∑ i ∈ Finset.range a, f i) + (∑ i ∈ Finset.range b, f (a + i)) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]

private theorem pop_spec (d x : ℕ) :
    pop d x = ∑ i ∈ Finset.range (2^d), (x.testBit i).toNat := by
  induction d generalizing x with
  | zero => simp [pop]
  | succ d ih =>
    by_cases h : x = 0
    · simp [pop, h]
    rw [pop, if_neg h, ih, ih, pow_succ, Nat.mul_two, sum_split]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp [Nat.testBit_mod_two_pow, hi]
    · simp only [Nat.testBit_shiftRight]

private theorem overlap_full (n : ℕ) (hn : n ≤ 10000) : pop 14 (overlap n) = dec n := by
  rw [pop_spec, dec]
  calc
    _ = ∑ i ∈ Finset.range n, ((overlap n).testBit i).toNat := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi
      simp only [Finset.mem_range, Nat.not_lt] at hi
      rw [overlap_above n i hi]
      rfl
    _ = _ := by
      trans (∑ i ∈ Finset.range n, if i.Prime ∧ i ≠ 2 ∧
          ArithmeticFunction.cardFactors (n - i) = 2 then (1 : ℕ) else 0)
      · apply Finset.sum_congr rfl
        intro i hi
        rw [overlap_at n i hn (Finset.mem_range.1 hi)]
        split <;> simp_all
      · simp

private theorem overlap_lower (n : ℕ) : pop 9 (overlap n) ≤ pop 14 (overlap n) := by
  rw [pop_spec, pop_spec]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by decide))
    (fun _ _ _ => Nat.zero_le _)

private def screen (k : ℕ) : Prop :=
  if 12 < pop 9 (overlap (2 * k)) then True else pop 14 (overlap (2 * k)) ≠ 12
private instance (k : ℕ) : Decidable (screen k) :=
  inferInstanceAs (Decidable (if 12 < pop 9 (overlap (2 * k)) then True
    else pop 14 (overlap (2 * k)) ≠ 12))

private theorem screen_sound (k : ℕ) (hk : k ≤ 5000) (hs : screen k) : dec (2 * k) ≠ 12 := by
  rw [← overlap_full _ (by omega)]
  unfold screen at hs
  split at hs
  · have := overlap_lower (2 * k)
    omega
  · exact hs


set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1 : ∀ i : Fin 48, screen (i.val + 1) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock49 : ∀ i : Fin 48, screen (i.val + 49) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock97 : ∀ i : Fin 48, screen (i.val + 97) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock145 : ∀ i : Fin 48, screen (i.val + 145) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock193 : ∀ i : Fin 48, screen (i.val + 193) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock241 : ∀ i : Fin 48, screen (i.val + 241) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock289 : ∀ i : Fin 48, screen (i.val + 289) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock337 : ∀ i : Fin 48, screen (i.val + 337) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock385 : ∀ i : Fin 48, screen (i.val + 385) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock433 : ∀ i : Fin 48, screen (i.val + 433) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock481 : ∀ i : Fin 48, screen (i.val + 481) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock529 : ∀ i : Fin 48, screen (i.val + 529) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock577 : ∀ i : Fin 48, screen (i.val + 577) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock625 : ∀ i : Fin 48, screen (i.val + 625) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock673 : ∀ i : Fin 48, screen (i.val + 673) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock721 : ∀ i : Fin 48, screen (i.val + 721) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock769 : ∀ i : Fin 48, screen (i.val + 769) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock817 : ∀ i : Fin 48, screen (i.val + 817) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock865 : ∀ i : Fin 48, screen (i.val + 865) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock913 : ∀ i : Fin 48, screen (i.val + 913) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock961 : ∀ i : Fin 48, screen (i.val + 961) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1009 : ∀ i : Fin 48, screen (i.val + 1009) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1057 : ∀ i : Fin 48, screen (i.val + 1057) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1105 : ∀ i : Fin 48, screen (i.val + 1105) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1153 : ∀ i : Fin 48, screen (i.val + 1153) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1201 : ∀ i : Fin 48, screen (i.val + 1201) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1249 : ∀ i : Fin 48, screen (i.val + 1249) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1297 : ∀ i : Fin 48, screen (i.val + 1297) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1345 : ∀ i : Fin 48, screen (i.val + 1345) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1393 : ∀ i : Fin 48, screen (i.val + 1393) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1441 : ∀ i : Fin 48, screen (i.val + 1441) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1489 : ∀ i : Fin 48, screen (i.val + 1489) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1537 : ∀ i : Fin 48, screen (i.val + 1537) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1585 : ∀ i : Fin 48, screen (i.val + 1585) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1633 : ∀ i : Fin 48, screen (i.val + 1633) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1681 : ∀ i : Fin 48, screen (i.val + 1681) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1729 : ∀ i : Fin 48, screen (i.val + 1729) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1777 : ∀ i : Fin 48, screen (i.val + 1777) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1825 : ∀ i : Fin 48, screen (i.val + 1825) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1873 : ∀ i : Fin 48, screen (i.val + 1873) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1921 : ∀ i : Fin 48, screen (i.val + 1921) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock1969 : ∀ i : Fin 48, screen (i.val + 1969) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2017 : ∀ i : Fin 48, screen (i.val + 2017) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2065 : ∀ i : Fin 48, screen (i.val + 2065) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2113 : ∀ i : Fin 48, screen (i.val + 2113) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2161 : ∀ i : Fin 48, screen (i.val + 2161) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2209 : ∀ i : Fin 48, screen (i.val + 2209) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2257 : ∀ i : Fin 48, screen (i.val + 2257) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2305 : ∀ i : Fin 48, screen (i.val + 2305) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2353 : ∀ i : Fin 48, screen (i.val + 2353) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2401 : ∀ i : Fin 48, screen (i.val + 2401) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2449 : ∀ i : Fin 48, screen (i.val + 2449) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2497 : ∀ i : Fin 48, screen (i.val + 2497) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2545 : ∀ i : Fin 48, screen (i.val + 2545) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2593 : ∀ i : Fin 48, screen (i.val + 2593) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2641 : ∀ i : Fin 48, screen (i.val + 2641) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2689 : ∀ i : Fin 48, screen (i.val + 2689) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2737 : ∀ i : Fin 48, screen (i.val + 2737) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2785 : ∀ i : Fin 48, screen (i.val + 2785) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2833 : ∀ i : Fin 48, screen (i.val + 2833) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2881 : ∀ i : Fin 48, screen (i.val + 2881) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2929 : ∀ i : Fin 48, screen (i.val + 2929) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock2977 : ∀ i : Fin 48, screen (i.val + 2977) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3025 : ∀ i : Fin 48, screen (i.val + 3025) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3073 : ∀ i : Fin 48, screen (i.val + 3073) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3121 : ∀ i : Fin 48, screen (i.val + 3121) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3169 : ∀ i : Fin 48, screen (i.val + 3169) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3217 : ∀ i : Fin 48, screen (i.val + 3217) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3265 : ∀ i : Fin 48, screen (i.val + 3265) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3313 : ∀ i : Fin 48, screen (i.val + 3313) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3361 : ∀ i : Fin 48, screen (i.val + 3361) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3409 : ∀ i : Fin 48, screen (i.val + 3409) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3457 : ∀ i : Fin 48, screen (i.val + 3457) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3505 : ∀ i : Fin 48, screen (i.val + 3505) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3553 : ∀ i : Fin 48, screen (i.val + 3553) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3601 : ∀ i : Fin 48, screen (i.val + 3601) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3649 : ∀ i : Fin 48, screen (i.val + 3649) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3697 : ∀ i : Fin 48, screen (i.val + 3697) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3745 : ∀ i : Fin 48, screen (i.val + 3745) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3793 : ∀ i : Fin 48, screen (i.val + 3793) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3841 : ∀ i : Fin 48, screen (i.val + 3841) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3889 : ∀ i : Fin 48, screen (i.val + 3889) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3937 : ∀ i : Fin 48, screen (i.val + 3937) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock3985 : ∀ i : Fin 48, screen (i.val + 3985) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4033 : ∀ i : Fin 48, screen (i.val + 4033) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4081 : ∀ i : Fin 48, screen (i.val + 4081) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4129 : ∀ i : Fin 48, screen (i.val + 4129) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4177 : ∀ i : Fin 48, screen (i.val + 4177) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4225 : ∀ i : Fin 48, screen (i.val + 4225) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4273 : ∀ i : Fin 48, screen (i.val + 4273) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4321 : ∀ i : Fin 48, screen (i.val + 4321) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4369 : ∀ i : Fin 48, screen (i.val + 4369) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4417 : ∀ i : Fin 48, screen (i.val + 4417) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4465 : ∀ i : Fin 48, screen (i.val + 4465) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4513 : ∀ i : Fin 48, screen (i.val + 4513) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4561 : ∀ i : Fin 48, screen (i.val + 4561) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4609 : ∀ i : Fin 48, screen (i.val + 4609) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4657 : ∀ i : Fin 48, screen (i.val + 4657) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4705 : ∀ i : Fin 48, screen (i.val + 4705) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4753 : ∀ i : Fin 48, screen (i.val + 4753) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4801 : ∀ i : Fin 48, screen (i.val + 4801) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4849 : ∀ i : Fin 48, screen (i.val + 4849) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4897 : ∀ i : Fin 48, screen (i.val + 4897) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4945 : ∀ i : Fin 48, screen (i.val + 4945) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem screenBlock4993 : ∀ i : Fin 8, screen (i.val + 4993) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem screen_all (x : ℕ) (hpos : 0 < x) (hx : x ≤ 5000) : screen x := by
  by_cases hlt2497 : x < 2497
  ·
    by_cases hlt1249 : x < 1249
    ·
      by_cases hlt625 : x < 625
      ·
        by_cases hlt289 : x < 289
        ·
          by_cases hlt145 : x < 145
          ·
            by_cases hlt49 : x < 49
            ·
              have h := screenBlock1 ⟨x - 1, by omega⟩
              have he : x - 1 + 1 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt97 : x < 97
              ·
                have h := screenBlock49 ⟨x - 49, by omega⟩
                have he : x - 49 + 49 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock97 ⟨x - 97, by omega⟩
                have he : x - 97 + 97 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt193 : x < 193
            ·
              have h := screenBlock145 ⟨x - 145, by omega⟩
              have he : x - 145 + 145 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt241 : x < 241
              ·
                have h := screenBlock193 ⟨x - 193, by omega⟩
                have he : x - 193 + 193 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock241 ⟨x - 241, by omega⟩
                have he : x - 241 + 241 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt433 : x < 433
          ·
            by_cases hlt337 : x < 337
            ·
              have h := screenBlock289 ⟨x - 289, by omega⟩
              have he : x - 289 + 289 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt385 : x < 385
              ·
                have h := screenBlock337 ⟨x - 337, by omega⟩
                have he : x - 337 + 337 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock385 ⟨x - 385, by omega⟩
                have he : x - 385 + 385 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt529 : x < 529
            ·
              by_cases hlt481 : x < 481
              ·
                have h := screenBlock433 ⟨x - 433, by omega⟩
                have he : x - 433 + 433 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock481 ⟨x - 481, by omega⟩
                have he : x - 481 + 481 = x := by omega
                rw [he] at h
                exact h
            ·
              by_cases hlt577 : x < 577
              ·
                have h := screenBlock529 ⟨x - 529, by omega⟩
                have he : x - 529 + 529 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock577 ⟨x - 577, by omega⟩
                have he : x - 577 + 577 = x := by omega
                rw [he] at h
                exact h
      ·
        by_cases hlt913 : x < 913
        ·
          by_cases hlt769 : x < 769
          ·
            by_cases hlt673 : x < 673
            ·
              have h := screenBlock625 ⟨x - 625, by omega⟩
              have he : x - 625 + 625 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt721 : x < 721
              ·
                have h := screenBlock673 ⟨x - 673, by omega⟩
                have he : x - 673 + 673 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock721 ⟨x - 721, by omega⟩
                have he : x - 721 + 721 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt817 : x < 817
            ·
              have h := screenBlock769 ⟨x - 769, by omega⟩
              have he : x - 769 + 769 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt865 : x < 865
              ·
                have h := screenBlock817 ⟨x - 817, by omega⟩
                have he : x - 817 + 817 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock865 ⟨x - 865, by omega⟩
                have he : x - 865 + 865 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt1057 : x < 1057
          ·
            by_cases hlt961 : x < 961
            ·
              have h := screenBlock913 ⟨x - 913, by omega⟩
              have he : x - 913 + 913 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt1009 : x < 1009
              ·
                have h := screenBlock961 ⟨x - 961, by omega⟩
                have he : x - 961 + 961 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock1009 ⟨x - 1009, by omega⟩
                have he : x - 1009 + 1009 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt1153 : x < 1153
            ·
              by_cases hlt1105 : x < 1105
              ·
                have h := screenBlock1057 ⟨x - 1057, by omega⟩
                have he : x - 1057 + 1057 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock1105 ⟨x - 1105, by omega⟩
                have he : x - 1105 + 1105 = x := by omega
                rw [he] at h
                exact h
            ·
              by_cases hlt1201 : x < 1201
              ·
                have h := screenBlock1153 ⟨x - 1153, by omega⟩
                have he : x - 1153 + 1153 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock1201 ⟨x - 1201, by omega⟩
                have he : x - 1201 + 1201 = x := by omega
                rw [he] at h
                exact h
    ·
      by_cases hlt1873 : x < 1873
      ·
        by_cases hlt1537 : x < 1537
        ·
          by_cases hlt1393 : x < 1393
          ·
            by_cases hlt1297 : x < 1297
            ·
              have h := screenBlock1249 ⟨x - 1249, by omega⟩
              have he : x - 1249 + 1249 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt1345 : x < 1345
              ·
                have h := screenBlock1297 ⟨x - 1297, by omega⟩
                have he : x - 1297 + 1297 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock1345 ⟨x - 1345, by omega⟩
                have he : x - 1345 + 1345 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt1441 : x < 1441
            ·
              have h := screenBlock1393 ⟨x - 1393, by omega⟩
              have he : x - 1393 + 1393 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt1489 : x < 1489
              ·
                have h := screenBlock1441 ⟨x - 1441, by omega⟩
                have he : x - 1441 + 1441 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock1489 ⟨x - 1489, by omega⟩
                have he : x - 1489 + 1489 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt1681 : x < 1681
          ·
            by_cases hlt1585 : x < 1585
            ·
              have h := screenBlock1537 ⟨x - 1537, by omega⟩
              have he : x - 1537 + 1537 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt1633 : x < 1633
              ·
                have h := screenBlock1585 ⟨x - 1585, by omega⟩
                have he : x - 1585 + 1585 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock1633 ⟨x - 1633, by omega⟩
                have he : x - 1633 + 1633 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt1777 : x < 1777
            ·
              by_cases hlt1729 : x < 1729
              ·
                have h := screenBlock1681 ⟨x - 1681, by omega⟩
                have he : x - 1681 + 1681 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock1729 ⟨x - 1729, by omega⟩
                have he : x - 1729 + 1729 = x := by omega
                rw [he] at h
                exact h
            ·
              by_cases hlt1825 : x < 1825
              ·
                have h := screenBlock1777 ⟨x - 1777, by omega⟩
                have he : x - 1777 + 1777 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock1825 ⟨x - 1825, by omega⟩
                have he : x - 1825 + 1825 = x := by omega
                rw [he] at h
                exact h
      ·
        by_cases hlt2161 : x < 2161
        ·
          by_cases hlt2017 : x < 2017
          ·
            by_cases hlt1921 : x < 1921
            ·
              have h := screenBlock1873 ⟨x - 1873, by omega⟩
              have he : x - 1873 + 1873 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt1969 : x < 1969
              ·
                have h := screenBlock1921 ⟨x - 1921, by omega⟩
                have he : x - 1921 + 1921 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock1969 ⟨x - 1969, by omega⟩
                have he : x - 1969 + 1969 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt2065 : x < 2065
            ·
              have h := screenBlock2017 ⟨x - 2017, by omega⟩
              have he : x - 2017 + 2017 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt2113 : x < 2113
              ·
                have h := screenBlock2065 ⟨x - 2065, by omega⟩
                have he : x - 2065 + 2065 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock2113 ⟨x - 2113, by omega⟩
                have he : x - 2113 + 2113 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt2305 : x < 2305
          ·
            by_cases hlt2209 : x < 2209
            ·
              have h := screenBlock2161 ⟨x - 2161, by omega⟩
              have he : x - 2161 + 2161 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt2257 : x < 2257
              ·
                have h := screenBlock2209 ⟨x - 2209, by omega⟩
                have he : x - 2209 + 2209 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock2257 ⟨x - 2257, by omega⟩
                have he : x - 2257 + 2257 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt2401 : x < 2401
            ·
              by_cases hlt2353 : x < 2353
              ·
                have h := screenBlock2305 ⟨x - 2305, by omega⟩
                have he : x - 2305 + 2305 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock2353 ⟨x - 2353, by omega⟩
                have he : x - 2353 + 2353 = x := by omega
                rw [he] at h
                exact h
            ·
              by_cases hlt2449 : x < 2449
              ·
                have h := screenBlock2401 ⟨x - 2401, by omega⟩
                have he : x - 2401 + 2401 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock2449 ⟨x - 2449, by omega⟩
                have he : x - 2449 + 2449 = x := by omega
                rw [he] at h
                exact h
  ·
    by_cases hlt3745 : x < 3745
    ·
      by_cases hlt3121 : x < 3121
      ·
        by_cases hlt2785 : x < 2785
        ·
          by_cases hlt2641 : x < 2641
          ·
            by_cases hlt2545 : x < 2545
            ·
              have h := screenBlock2497 ⟨x - 2497, by omega⟩
              have he : x - 2497 + 2497 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt2593 : x < 2593
              ·
                have h := screenBlock2545 ⟨x - 2545, by omega⟩
                have he : x - 2545 + 2545 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock2593 ⟨x - 2593, by omega⟩
                have he : x - 2593 + 2593 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt2689 : x < 2689
            ·
              have h := screenBlock2641 ⟨x - 2641, by omega⟩
              have he : x - 2641 + 2641 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt2737 : x < 2737
              ·
                have h := screenBlock2689 ⟨x - 2689, by omega⟩
                have he : x - 2689 + 2689 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock2737 ⟨x - 2737, by omega⟩
                have he : x - 2737 + 2737 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt2929 : x < 2929
          ·
            by_cases hlt2833 : x < 2833
            ·
              have h := screenBlock2785 ⟨x - 2785, by omega⟩
              have he : x - 2785 + 2785 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt2881 : x < 2881
              ·
                have h := screenBlock2833 ⟨x - 2833, by omega⟩
                have he : x - 2833 + 2833 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock2881 ⟨x - 2881, by omega⟩
                have he : x - 2881 + 2881 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt3025 : x < 3025
            ·
              by_cases hlt2977 : x < 2977
              ·
                have h := screenBlock2929 ⟨x - 2929, by omega⟩
                have he : x - 2929 + 2929 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock2977 ⟨x - 2977, by omega⟩
                have he : x - 2977 + 2977 = x := by omega
                rw [he] at h
                exact h
            ·
              by_cases hlt3073 : x < 3073
              ·
                have h := screenBlock3025 ⟨x - 3025, by omega⟩
                have he : x - 3025 + 3025 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock3073 ⟨x - 3073, by omega⟩
                have he : x - 3073 + 3073 = x := by omega
                rw [he] at h
                exact h
      ·
        by_cases hlt3409 : x < 3409
        ·
          by_cases hlt3265 : x < 3265
          ·
            by_cases hlt3169 : x < 3169
            ·
              have h := screenBlock3121 ⟨x - 3121, by omega⟩
              have he : x - 3121 + 3121 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt3217 : x < 3217
              ·
                have h := screenBlock3169 ⟨x - 3169, by omega⟩
                have he : x - 3169 + 3169 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock3217 ⟨x - 3217, by omega⟩
                have he : x - 3217 + 3217 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt3313 : x < 3313
            ·
              have h := screenBlock3265 ⟨x - 3265, by omega⟩
              have he : x - 3265 + 3265 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt3361 : x < 3361
              ·
                have h := screenBlock3313 ⟨x - 3313, by omega⟩
                have he : x - 3313 + 3313 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock3361 ⟨x - 3361, by omega⟩
                have he : x - 3361 + 3361 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt3553 : x < 3553
          ·
            by_cases hlt3457 : x < 3457
            ·
              have h := screenBlock3409 ⟨x - 3409, by omega⟩
              have he : x - 3409 + 3409 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt3505 : x < 3505
              ·
                have h := screenBlock3457 ⟨x - 3457, by omega⟩
                have he : x - 3457 + 3457 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock3505 ⟨x - 3505, by omega⟩
                have he : x - 3505 + 3505 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt3649 : x < 3649
            ·
              by_cases hlt3601 : x < 3601
              ·
                have h := screenBlock3553 ⟨x - 3553, by omega⟩
                have he : x - 3553 + 3553 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock3601 ⟨x - 3601, by omega⟩
                have he : x - 3601 + 3601 = x := by omega
                rw [he] at h
                exact h
            ·
              by_cases hlt3697 : x < 3697
              ·
                have h := screenBlock3649 ⟨x - 3649, by omega⟩
                have he : x - 3649 + 3649 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock3697 ⟨x - 3697, by omega⟩
                have he : x - 3697 + 3697 = x := by omega
                rw [he] at h
                exact h
    ·
      by_cases hlt4369 : x < 4369
      ·
        by_cases hlt4033 : x < 4033
        ·
          by_cases hlt3889 : x < 3889
          ·
            by_cases hlt3793 : x < 3793
            ·
              have h := screenBlock3745 ⟨x - 3745, by omega⟩
              have he : x - 3745 + 3745 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt3841 : x < 3841
              ·
                have h := screenBlock3793 ⟨x - 3793, by omega⟩
                have he : x - 3793 + 3793 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock3841 ⟨x - 3841, by omega⟩
                have he : x - 3841 + 3841 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt3937 : x < 3937
            ·
              have h := screenBlock3889 ⟨x - 3889, by omega⟩
              have he : x - 3889 + 3889 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt3985 : x < 3985
              ·
                have h := screenBlock3937 ⟨x - 3937, by omega⟩
                have he : x - 3937 + 3937 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock3985 ⟨x - 3985, by omega⟩
                have he : x - 3985 + 3985 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt4177 : x < 4177
          ·
            by_cases hlt4081 : x < 4081
            ·
              have h := screenBlock4033 ⟨x - 4033, by omega⟩
              have he : x - 4033 + 4033 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt4129 : x < 4129
              ·
                have h := screenBlock4081 ⟨x - 4081, by omega⟩
                have he : x - 4081 + 4081 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock4129 ⟨x - 4129, by omega⟩
                have he : x - 4129 + 4129 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt4273 : x < 4273
            ·
              by_cases hlt4225 : x < 4225
              ·
                have h := screenBlock4177 ⟨x - 4177, by omega⟩
                have he : x - 4177 + 4177 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock4225 ⟨x - 4225, by omega⟩
                have he : x - 4225 + 4225 = x := by omega
                rw [he] at h
                exact h
            ·
              by_cases hlt4321 : x < 4321
              ·
                have h := screenBlock4273 ⟨x - 4273, by omega⟩
                have he : x - 4273 + 4273 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock4321 ⟨x - 4321, by omega⟩
                have he : x - 4321 + 4321 = x := by omega
                rw [he] at h
                exact h
      ·
        by_cases hlt4705 : x < 4705
        ·
          by_cases hlt4513 : x < 4513
          ·
            by_cases hlt4417 : x < 4417
            ·
              have h := screenBlock4369 ⟨x - 4369, by omega⟩
              have he : x - 4369 + 4369 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt4465 : x < 4465
              ·
                have h := screenBlock4417 ⟨x - 4417, by omega⟩
                have he : x - 4417 + 4417 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock4465 ⟨x - 4465, by omega⟩
                have he : x - 4465 + 4465 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt4609 : x < 4609
            ·
              by_cases hlt4561 : x < 4561
              ·
                have h := screenBlock4513 ⟨x - 4513, by omega⟩
                have he : x - 4513 + 4513 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock4561 ⟨x - 4561, by omega⟩
                have he : x - 4561 + 4561 = x := by omega
                rw [he] at h
                exact h
            ·
              by_cases hlt4657 : x < 4657
              ·
                have h := screenBlock4609 ⟨x - 4609, by omega⟩
                have he : x - 4609 + 4609 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock4657 ⟨x - 4657, by omega⟩
                have he : x - 4657 + 4657 = x := by omega
                rw [he] at h
                exact h
        ·
          by_cases hlt4849 : x < 4849
          ·
            by_cases hlt4753 : x < 4753
            ·
              have h := screenBlock4705 ⟨x - 4705, by omega⟩
              have he : x - 4705 + 4705 = x := by omega
              rw [he] at h
              exact h
            ·
              by_cases hlt4801 : x < 4801
              ·
                have h := screenBlock4753 ⟨x - 4753, by omega⟩
                have he : x - 4753 + 4753 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock4801 ⟨x - 4801, by omega⟩
                have he : x - 4801 + 4801 = x := by omega
                rw [he] at h
                exact h
          ·
            by_cases hlt4945 : x < 4945
            ·
              by_cases hlt4897 : x < 4897
              ·
                have h := screenBlock4849 ⟨x - 4849, by omega⟩
                have he : x - 4849 + 4849 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock4897 ⟨x - 4897, by omega⟩
                have he : x - 4897 + 4897 = x := by omega
                rw [he] at h
                exact h
            ·
              by_cases hlt4993 : x < 4993
              ·
                have h := screenBlock4945 ⟨x - 4945, by omega⟩
                have he : x - 4945 + 4945 = x := by omega
                rw [he] at h
                exact h
              ·
                have h := screenBlock4993 ⟨x - 4993, by omega⟩
                have he : x - 4993 + 4993 = x := by omega
                rw [he] at h
                exact h

theorem OMA.solution : OMA.R_oeis_a339709_R1.H1 := by
  intro k hk hbound
  exact screen_sound k hbound (screen_all k hk hbound)

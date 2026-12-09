import OMAReductions.R_oeis_a237612_R1


private def fastFactorial : ℕ := 1718416206065652067076935516028757015578050363242258250108498808062029984590968912810635577616431264640765110174719468067875959399161535685232624254411483819753388056262209356853883573896798429287304672707021245336475663325505739542167331239909623981693799690073039785047249838400246603604586960598570921486151139193363199485906389464342910880987407828470655367577414565098910974416546518716501088312360454485834313418321066961647707659460238725336958728216735316526173227123374007918271220215441268963266727869435903740556121924010315136929159078387712765193951267919469104927006865415541174963007443224747264193301330909336973892063062794441152572208584263058221982577320318872644096441224960870368448939305673663858445079288717458036357164300420081438852573886959678807543063001429069632098156941772669143860905077422460946282827007328726816055861353291244989976102011533744788916494020042610693948520089664696454742550043804965375937967970794832392397858389337588672172798404333234973016356637842892051504792516782742409826957595510989018644921719450917927670974445171355797493218525898687322188199867485144940972607226412692023676514664588985396386207180557300822739542097964899121604744677813016759105049788649241242164061114268526380425415216090532828062535176281499231541528539812230405047356002189810418810661717678465166862189811564503482823608795587605902277607126192473114076675558869908245169974438711755965987678401390867145490882833566090514195875181302797393366240357608737884975726407061440713957725255433188873086155117647914305379269506755787257972591730190116872134113205531788787983886032919895970043949776304395280883341130518117221175565694535861983632588713287552255503300879970302243415154296880787045026993870459495676090394168112882481979228282968311923567753843132650875082319542122967248025204256535118064283088842288561999983757473764321984831587233102695330969882179549419879176853191833007495991612538848836967670810392159906577059678396726815609471123116875042891392145516519397869515360024007354941443930265230081239515266030145596423887351874052894094593454116151000599966462668163024780697483353396904617725050667075779360138288012073847957335705887563354284137834140144904663230957786628951431634782396646177748659649103766567529267971415358897384173335078838086090317877186326525886990283224026561951680713137305417336462459195808767520340805151268527118617529110724896290599546474505648800437278947438615221943095088850757065191811432455433017217672301239908371721597630502994111381769188637216175894676415230817938217084112962341141091204788566543919419318049221003224607319301772737229433713097064862229097722727176634227347313421060859135748329781285272889706672255187830116229909911781251855779497698196404537131600780856416932009832937508180011456384733275557244497092991921690386695313535274386802856167561197474727220383759334517855661212930760088413557949176082919360966623452394472419473664272254300313411576010250880934372420928869056768103984819966833736568884059695758897155774352738489808482582610181436803787285810592409896711771614568154658743511500726266969859620733029362220244119539630381338959435093540049241322985571700145087649386780308442223203100194271497206617465000823144336087072985860330762680236167775049318361279875559127577301797060002561513308893824837889369604643343093944075930380704405799521855860518887160061190664793624166762327182846756096234423513502426223740909158801443858866417293104764473714420564895586490615478467869191469157127254231794906387798113328824338469038015560944897499768465081260734036769293225378385332631192899336784742274794097101528203881877445959021474395899335826736240566104569363070800943478812813082447893181974405237392002291561794221120061006047394639895633118518623469173407032458051537532141291189003539076714452982561772125842867743439071278345109852416219458803617722984357582468720352565082441354097259423736471243688372827887245696743097631285366223045592697965157614334980884160941316147047997478158703288644680208094158083876633263380172550857335932732573377088063960038346946890436572315648717801626100039278620100666897332885245205320076699437555227109884132784250384268050387959273254799376399823110235092630186898691015761195420652861775204651332310646525583985135123368168533268527024201219305688930110637865622981461778278972193524365015123994125208690397977966043439811136199400368330504831593016888339891171209919325769202131423359679062829624392932568963792650373526556484895702465337475170674625789048868367535087645048846549706572583478436556343002966975059238571635299068490802094171207570131589928427548170564532353714839599330169535044328449460572681701928193955362601205900709862351909399680494825526819056982740057513439903589918669871095772421709523315436664961764509937583430845059505618967354085195582778969199440980212312080966843509032602106005577426932452979137063428443334173196166493663107281306252067034185193969083601771274215025618986775289454103527051639729552063010954129617545442553804949684781486527166740604560914691268086480467313646320809529162727845900016085012862533527142400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def smallPrimorial : ℕ := 6469693230

private def smallFactorial : ℕ := 2658271574788448768043625811014615890319638528000000000

private def lowPrime (x : ℕ) : Bool :=
  if x < 45 then decide x.Prime else Nat.gcd x smallFactorial == 1

private theorem smallFactorial_eq : smallFactorial = Nat.factorial 44 := by decide

private theorem gcd_factorial_prime {x f : ℕ}
    (hf : 1 ≤ f) (hlarge : f < x) (hbound : x < (f + 1) ^ 2) :
    (Nat.gcd x (Nat.factorial f) == 1) = decide x.Prime := by
  by_cases hp : x.Prime
  · have hd : ¬ x ∣ Nat.factorial f := fun h => (Nat.not_le_of_lt hlarge) (hp.dvd_factorial.mp h)
    have hc : Nat.gcd x (Nat.factorial f) = 1 := hp.coprime_iff_not_dvd.mpr hd
    simp [hc, hp]
  · have hxpos : 0 < x := by omega
    have hmin := Nat.minFac_sq_le_self hxpos hp
    have hle : x.minFac ≤ f := by
      by_contra! h
      have hsq : (f + 1) ^ 2 ≤ x.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hprime := Nat.minFac_prime (show x ≠ 1 by omega)
    have hdvd := Nat.dvd_factorial hprime.pos hle
    have hne : Nat.gcd x (Nat.factorial f) ≠ 1 := by
      intro he
      have hd := Nat.dvd_gcd (Nat.minFac_dvd x) hdvd
      rw [he] at hd
      exact hprime.ne_one (Nat.dvd_one.mp hd)
    simp [hp, hne]

private theorem lowPrime_eq (x : ℕ) (hx : x < 1963) :
    lowPrime x = decide x.Prime := by
  unfold lowPrime
  split
  · rfl
  next hlarge =>
    rw [smallFactorial_eq]
    exact gcd_factorial_prime (f := 44) (by decide) (by omega) (by omega)

private def quickPrime (x : ℕ) : Bool :=
  if x < 1963 then lowPrime x else (Nat.gcd x smallPrimorial == 1) && (Nat.gcd x fastFactorial == 1)

private def countLoop (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => countLoop lo n (acc + (quickPrime (lo + n)).toNat)

private def countBlock (lo len : ℕ) : ℕ := countLoop lo len 0

private theorem countLoop_add (lo len acc : ℕ) :
    countLoop lo len acc = acc + countLoop lo len 0 := by
  induction len generalizing acc with
  | zero => simp [countLoop]
  | succ len ih =>
    simp only [countLoop, Nat.zero_add]
    rw [ih (acc + _), ih ((quickPrime (lo + len)).toNat), Nat.add_assoc]

private theorem countBlock_succ (lo len : ℕ) :
    countBlock lo (len + 1) = countBlock lo len + (quickPrime (lo + len)).toNat := by
  simp only [countBlock, countLoop, Nat.zero_add]
  rw [countLoop_add]
  exact Nat.add_comm _ _

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 32768 in
section
private theorem fastFactorial_eq : fastFactorial = Nat.factorial 1962 := by decide

private theorem smallPrimorial_dvd : smallPrimorial ∣ fastFactorial := by decide

private theorem quickPrime_eq (x : ℕ) (hx : x ≤ 3853304) :
    quickPrime x = decide x.Prime := by
  unfold quickPrime
  split
  · exact lowPrime_eq x (by omega)
  next hlarge =>
    have hdvdGcd : Nat.gcd x smallPrimorial ∣ Nat.gcd x fastFactorial :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans smallPrimorial_dvd)
    rw [fastFactorial_eq] at hdvdGcd ⊢
    by_cases hp : x.Prime
    · have hnot : ¬ x ∣ Nat.factorial 1962 :=
        fun hd => hlarge (by have := hp.dvd_factorial.mp hd; omega)
      have hc := hp.coprime_iff_not_dvd.mpr hnot
      have he : Nat.gcd x (Nat.factorial 1962) = 1 := hc
      rw [he] at hdvdGcd
      have hs := Nat.dvd_one.mp hdvdGcd
      simp [hp, hs, show Nat.gcd x (Nat.factorial 1962) = 1 from hc]
    · have hxpos : 0 < x := by omega
      have hmin := Nat.minFac_sq_le_self hxpos hp
      have hle : x.minFac ≤ 1962 := by
        by_contra! h
        have hsq : 1963 ^ 2 ≤ x.minFac ^ 2 := Nat.pow_le_pow_left h 2
        omega
      have hprime := Nat.minFac_prime (show x ≠ 1 by omega)
      have hdvd := Nat.dvd_factorial hprime.pos hle
      have hne : Nat.gcd x (Nat.factorial 1962) ≠ 1 := by
        intro he
        have hd := Nat.dvd_gcd (Nat.minFac_dvd x) hdvd
        rw [he] at hd
        have h1 := Nat.dvd_one.mp hd
        exact hprime.ne_one h1
      simp [hp, hne]

private theorem countBlock_eq (lo len : ℕ) (h : lo + len ≤ 3853305) :
    Nat.primeCounting' (lo + len) = Nat.primeCounting' lo + countBlock lo len := by
  induction len with
  | zero => simp [countBlock, countLoop]
  | succ len ih =>
    have hbound : lo + len ≤ 3853304 := by omega
    rw [Nat.add_succ, Nat.primeCounting', Nat.count_succ]
    change Nat.primeCounting' (lo + len) + (if Nat.Prime (lo + len) then 1 else 0) = _
    rw [ih (by omega), countBlock_succ, quickPrime_eq _ hbound, Nat.add_assoc]
    by_cases hp : Nat.Prime (lo + len) <;> simp [hp, Nat.primeCounting']

private theorem step {lo hi a b : ℕ}
    (prev : Nat.primeCounting' lo = a)
    (check : lo ≤ hi ∧ hi ≤ 3853305 ∧ a + countBlock lo (hi - lo) = b) :
    Nat.primeCounting' hi = b := by
  obtain ⟨hle, hhi, hv⟩ := check
  have he : lo + (hi - lo) = hi := by omega
  have h := countBlock_eq lo (hi - lo) (by omega)
  rw [he, prev, hv] at h
  exact h

private def pairValue (x : ℕ) : ℕ :=
  if x % 2 = 0 then (x == 2).toNat + (quickPrime (x + 1)).toNat
  else (quickPrime x).toNat + (x + 1 == 2).toNat

private theorem quickPrime_even {x : ℕ} (h : x ≤ 3853304) (he : x % 2 = 0) :
    quickPrime x = (x == 2) := by
  rw [quickPrime_eq x h]
  have hiff : x.Prime ↔ x = 2 := by
    constructor
    · intro hp
      exact hp.eq_two_or_odd.resolve_right (by omega)
    · rintro rfl
      exact Nat.prime_two
  by_cases hx : x = 2 <;> simp [hiff, hx, Nat.prime_two]

private theorem pairValue_eq (x : ℕ) (h : x + 1 ≤ 3853304) :
    pairValue x = (quickPrime x).toNat + (quickPrime (x + 1)).toNat := by
  unfold pairValue
  split
  · next he => rw [quickPrime_even (by omega) he]
  · next ho => rw [quickPrime_even h (by omega)]

private def pairLoop (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => pairLoop lo n (acc + pairValue (lo + 2 * n))

private theorem pairLoop_eq (lo len acc : ℕ) (h : lo + 2 * len ≤ 3853305) :
    pairLoop lo len acc = countLoop lo (2 * len) acc := by
  induction len generalizing acc with
  | zero => rfl
  | succ len ih =>
    rw [pairLoop, ih _ (by omega), pairValue_eq _ (by omega)]
    have he : 2 * (len + 1) = 2 * len + 1 + 1 := by omega
    rw [he]
    simp only [countLoop, Nat.add_assoc]
    congr 1
    omega

private def pairedBlock (lo len : ℕ) : ℕ :=
  pairLoop lo (len / 2)
    (if len % 2 = 0 then 0 else (quickPrime (lo + 2 * (len / 2))).toNat)

private theorem pairedBlock_eq (lo len : ℕ) (h : lo + len ≤ 3853305) :
    pairedBlock lo len = countBlock lo len := by
  unfold pairedBlock countBlock
  rw [pairLoop_eq _ _ _ (by omega)]
  by_cases he : len % 2 = 0
  · simp only [he, if_true]
    rw [show 2 * (len / 2) = len by omega]
  · simp only [he, if_false]
    conv_rhs => rw [show len = 2 * (len / 2) + 1 by omega, countLoop, Nat.zero_add]

private theorem pairedStep {lo hi a b : ℕ}
    (prev : Nat.primeCounting' lo = a)
    (check : lo ≤ hi ∧ hi ≤ 3853305 ∧ a + pairedBlock lo (hi - lo) = b) :
    Nat.primeCounting' hi = b := by
  obtain ⟨hl, hh, hv⟩ := check
  rw [pairedBlock_eq _ _ (by omega)] at hv
  exact step prev ⟨hl, hh, hv⟩

private def wheelValue (x : ℕ) : ℕ :=
  (if x = 0 then 3 else 0) +
    (quickPrime (x + 1)).toNat + (quickPrime (x + 7)).toNat +
    (quickPrime (x + 11)).toNat + (quickPrime (x + 13)).toNat +
    (quickPrime (x + 17)).toNat + (quickPrime (x + 19)).toNat +
    (quickPrime (x + 23)).toNat + (quickPrime (x + 29)).toNat

private theorem quickPrime_composite {x d : ℕ} (h : x ≤ 3853304)
    (hd : d ∣ x) (hlo : 1 < d) (hhi : d < x) : quickPrime x = false := by
  rw [quickPrime_eq x h]
  have hn : ¬ x.Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  simp [hn]

private theorem wheelValue_eq (x : ℕ) (hm : x % 30 = 0) (h : x + 30 ≤ 3853305) :
    wheelValue x = countLoop x 30 0 := by
  by_cases hz : x = 0
  · subst x
    decide
  have h0 : quickPrime x = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h2 : quickPrime (x + 2) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h3 : quickPrime (x + 3) = false :=
    quickPrime_composite (d := 3) (by omega) (by omega) (by decide) (by omega)
  have h4 : quickPrime (x + 4) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h5 : quickPrime (x + 5) = false :=
    quickPrime_composite (d := 5) (by omega) (by omega) (by decide) (by omega)
  have h6 : quickPrime (x + 6) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h8 : quickPrime (x + 8) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h9 : quickPrime (x + 9) = false :=
    quickPrime_composite (d := 3) (by omega) (by omega) (by decide) (by omega)
  have h10 : quickPrime (x + 10) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h12 : quickPrime (x + 12) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h14 : quickPrime (x + 14) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h15 : quickPrime (x + 15) = false :=
    quickPrime_composite (d := 3) (by omega) (by omega) (by decide) (by omega)
  have h16 : quickPrime (x + 16) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h18 : quickPrime (x + 18) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h20 : quickPrime (x + 20) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h21 : quickPrime (x + 21) = false :=
    quickPrime_composite (d := 3) (by omega) (by omega) (by decide) (by omega)
  have h22 : quickPrime (x + 22) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h24 : quickPrime (x + 24) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h25 : quickPrime (x + 25) = false :=
    quickPrime_composite (d := 5) (by omega) (by omega) (by decide) (by omega)
  have h26 : quickPrime (x + 26) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  have h27 : quickPrime (x + 27) = false :=
    quickPrime_composite (d := 3) (by omega) (by omega) (by decide) (by omega)
  have h28 : quickPrime (x + 28) = false :=
    quickPrime_composite (d := 2) (by omega) (by omega) (by decide) (by omega)
  simp only [wheelValue, hz, if_false, countLoop, h0, h2, h3, h4, h5, h6, h8, h9, h10, h12, h14, h15, h16, h18, h20, h21, h22, h24, h25, h26, h27, h28,
    Bool.toNat_false, Nat.add_zero, Nat.zero_add]
  omega

private theorem countLoop_append (lo len extra acc : ℕ) :
    countLoop lo (len + extra) acc =
      countLoop lo len (countLoop (lo + len) extra acc) := by
  induction extra generalizing acc with
  | zero => rfl
  | succ extra ih =>
    rw [Nat.add_succ, countLoop, ih, countLoop, Nat.add_assoc]

private def wheelLoop (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => wheelLoop lo n (acc + wheelValue (lo + 30 * n))

private theorem wheelLoop_eq (lo len acc : ℕ) (hm : lo % 30 = 0)
    (h : lo + 30 * len ≤ 3853305) :
    wheelLoop lo len acc = countLoop lo (30 * len) acc := by
  induction len generalizing acc with
  | zero => rfl
  | succ len ih =>
    rw [wheelLoop, ih _ (by omega)]
    have he : 30 * (len + 1) = 30 * len + 30 := by omega
    rw [he, countLoop_append, countLoop_add (lo + 30 * len), wheelValue_eq _ (by omega) (by omega)]

private theorem wheelStep {lo hi a b : ℕ}
    (prev : Nat.primeCounting' lo = a)
    (check : lo ≤ hi ∧ hi ≤ 3853305 ∧ lo % 30 = 0 ∧ hi % 30 = 0 ∧
      a + wheelLoop lo ((hi - lo) / 30) 0 = b) : Nat.primeCounting' hi = b := by
  obtain ⟨hl, hh, hm, hn, hv⟩ := check
  rw [wheelLoop_eq _ _ _ hm (by omega), show 30 * ((hi - lo) / 30) = hi - lo by omega] at hv
  exact step prev ⟨hl, hh, hv⟩

open OMA.S_oeis_a237612

private def claim (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < pr n ∧ IsSquare (Nat.primeCounting (k * n))

private theorem w (n k root : ℕ) {p rank endpoint c : ℕ}
    (hr : Nat.primeCounting' p = rank) (hc : Nat.primeCounting' endpoint = c)
    (check : 0 < k ∧ k < p ∧ p ≤ 3853304 ∧ quickPrime p = true ∧ rank = n - 1 ∧
      k * n + 1 = endpoint ∧ c = root * root) : claim n := by
  obtain ⟨hk, hkp, hbound, hp, hn, he, hs⟩ := check
  rw [quickPrime_eq _ hbound] at hp
  have hnth : Nat.nth Nat.Prime (Nat.primeCounting' p) = p :=
    Nat.nth_count (of_decide_eq_true hp : p.Prime)
  rw [hr, hn] at hnth
  have hc' : Nat.primeCounting (k * n) = c := by
    change Nat.primeCounting' (k * n + 1) = c
    rwa [he]
  exact ⟨k, hk, hkp.trans_eq hnth.symm, root, hc'.trans hs⟩

private theorem wLower (n k root : ℕ) {endpoint c : ℕ}
    (hc : Nat.primeCounting' endpoint = c)
    (check : 0 < k ∧ k ≤ n ∧ k * n + 1 = endpoint ∧ c = root * root) : claim n := by
  obtain ⟨hk, hkn, he, hs⟩ := check
  have hn := Nat.add_two_le_nth_prime (n - 1)
  have hpr : k < pr n := by
    unfold pr
    omega
  have hc' : Nat.primeCounting (k * n) = c := by
    change Nat.primeCounting' (k * n + 1) = c
    rwa [he]
  exact ⟨k, hk, hpr, root, hc'.trans hs⟩

private theorem c0 : Nat.primeCounting' 0 = 0 := rfl
private theorem c2 : Nat.primeCounting' 2 = 0 :=
  pairedStep (c0) (by decide)

private theorem c3 : Nat.primeCounting' 3 = 1 :=
  pairedStep (c2) (by decide)

private theorem c8 : Nat.primeCounting' 8 = 4 :=
  pairedStep (c3) (by decide)

private theorem c9 : Nat.primeCounting' 9 = 4 :=
  pairedStep (c8) (by decide)

private theorem c10 : Nat.primeCounting' 10 = 4 :=
  pairedStep (c9) (by decide)

private theorem c11 : Nat.primeCounting' 11 = 4 :=
  pairedStep (c10) (by decide)

private theorem c24 : Nat.primeCounting' 24 = 9 :=
  pairedStep (c11) (by decide)

private theorem c25 : Nat.primeCounting' 25 = 9 :=
  pairedStep (c24) (by decide)

private theorem c26 : Nat.primeCounting' 26 = 9 :=
  pairedStep (c25) (by decide)

private theorem c27 : Nat.primeCounting' 27 = 9 :=
  pairedStep (c26) (by decide)

private theorem c28 : Nat.primeCounting' 28 = 9 :=
  pairedStep (c27) (by decide)

private theorem c29 : Nat.primeCounting' 29 = 9 :=
  pairedStep (c28) (by decide)

private theorem c47 : Nat.primeCounting' 47 = 14 :=
  pairedStep (c29) (by decide)

private theorem c53 : Nat.primeCounting' 53 = 15 :=
  pairedStep (c47) (by decide)

private theorem c54 : Nat.primeCounting' 54 = 16 :=
  pairedStep (c53) (by decide)

private theorem c55 : Nat.primeCounting' 55 = 16 :=
  pairedStep (c54) (by decide)

private theorem c56 : Nat.primeCounting' 56 = 16 :=
  pairedStep (c55) (by decide)

private theorem c57 : Nat.primeCounting' 57 = 16 :=
  pairedStep (c56) (by decide)

private theorem c58 : Nat.primeCounting' 58 = 16 :=
  pairedStep (c57) (by decide)

private theorem c59 : Nat.primeCounting' 59 = 16 :=
  pairedStep (c58) (by decide)

private theorem c98 : Nat.primeCounting' 98 = 25 :=
  pairedStep (c59) (by decide)

private theorem c99 : Nat.primeCounting' 99 = 25 :=
  pairedStep (c98) (by decide)

private theorem c100 : Nat.primeCounting' 100 = 25 :=
  pairedStep (c99) (by decide)

private theorem c101 : Nat.primeCounting' 101 = 25 :=
  pairedStep (c100) (by decide)

private theorem c152 : Nat.primeCounting' 152 = 36 :=
  pairedStep (c101) (by decide)

private theorem c153 : Nat.primeCounting' 153 = 36 :=
  pairedStep (c152) (by decide)

private theorem c154 : Nat.primeCounting' 154 = 36 :=
  pairedStep (c153) (by decide)

private theorem c155 : Nat.primeCounting' 155 = 36 :=
  pairedStep (c154) (by decide)

private theorem c156 : Nat.primeCounting' 156 = 36 :=
  pairedStep (c155) (by decide)

private theorem c157 : Nat.primeCounting' 157 = 36 :=
  pairedStep (c156) (by decide)

private theorem c179 : Nat.primeCounting' 179 = 40 :=
  pairedStep (c157) (by decide)

private theorem c191 : Nat.primeCounting' 191 = 42 :=
  pairedStep (c179) (by decide)

private theorem c228 : Nat.primeCounting' 228 = 49 :=
  pairedStep (c191) (by decide)

private theorem c229 : Nat.primeCounting' 229 = 49 :=
  pairedStep (c228) (by decide)

private theorem c293 : Nat.primeCounting' 293 = 61 :=
  pairedStep (c229) (by decide)

private theorem c311 : Nat.primeCounting' 311 = 63 :=
  pairedStep (c293) (by decide)

private theorem c312 : Nat.primeCounting' 312 = 64 :=
  pairedStep (c311) (by decide)

private theorem c313 : Nat.primeCounting' 313 = 64 :=
  pairedStep (c312) (by decide)

private theorem c317 : Nat.primeCounting' 317 = 65 :=
  pairedStep (c313) (by decide)

private theorem c353 : Nat.primeCounting' 353 = 70 :=
  pairedStep (c317) (by decide)

private theorem c367 : Nat.primeCounting' 367 = 72 :=
  pairedStep (c353) (by decide)

private theorem c420 : Nat.primeCounting' 420 = 81 :=
  pairedStep (c367) (by decide)

private theorem c421 : Nat.primeCounting' 421 = 81 :=
  pairedStep (c420) (by decide)

private theorem c439 : Nat.primeCounting' 439 = 84 :=
  pairedStep (c421) (by decide)

private theorem c449 : Nat.primeCounting' 449 = 86 :=
  pairedStep (c439) (by decide)

private theorem c457 : Nat.primeCounting' 457 = 87 :=
  pairedStep (c449) (by decide)

private theorem c461 : Nat.primeCounting' 461 = 88 :=
  pairedStep (c457) (by decide)

private theorem c542 : Nat.primeCounting' 542 = 100 :=
  pairedStep (c461) (by decide)

private theorem c543 : Nat.primeCounting' 543 = 100 :=
  pairedStep (c542) (by decide)

private theorem c544 : Nat.primeCounting' 544 = 100 :=
  pairedStep (c543) (by decide)

private theorem c545 : Nat.primeCounting' 545 = 100 :=
  pairedStep (c544) (by decide)

private theorem c546 : Nat.primeCounting' 546 = 100 :=
  pairedStep (c545) (by decide)

private theorem c547 : Nat.primeCounting' 547 = 100 :=
  pairedStep (c546) (by decide)

private theorem c587 : Nat.primeCounting' 587 = 106 :=
  pairedStep (c547) (by decide)

private theorem c661 : Nat.primeCounting' 661 = 120 :=
  pairedStep (c587) (by decide)

private theorem c662 : Nat.primeCounting' 662 = 121 :=
  pairedStep (c661) (by decide)

private theorem c663 : Nat.primeCounting' 663 = 121 :=
  pairedStep (c662) (by decide)

private theorem c664 : Nat.primeCounting' 664 = 121 :=
  pairedStep (c663) (by decide)

private theorem c665 : Nat.primeCounting' 665 = 121 :=
  pairedStep (c664) (by decide)

private theorem c666 : Nat.primeCounting' 666 = 121 :=
  pairedStep (c665) (by decide)

private theorem c667 : Nat.primeCounting' 667 = 121 :=
  pairedStep (c666) (by decide)

private theorem c668 : Nat.primeCounting' 668 = 121 :=
  pairedStep (c667) (by decide)

private theorem c669 : Nat.primeCounting' 669 = 121 :=
  pairedStep (c668) (by decide)

private theorem c670 : Nat.primeCounting' 670 = 121 :=
  pairedStep (c669) (by decide)

private theorem c671 : Nat.primeCounting' 671 = 121 :=
  pairedStep (c670) (by decide)

private theorem c672 : Nat.primeCounting' 672 = 121 :=
  pairedStep (c671) (by decide)

private theorem c673 : Nat.primeCounting' 673 = 121 :=
  pairedStep (c672) (by decide)

private theorem c701 : Nat.primeCounting' 701 = 125 :=
  pairedStep (c673) (by decide)

private theorem c733 : Nat.primeCounting' 733 = 129 :=
  pairedStep (c701) (by decide)

private theorem c743 : Nat.primeCounting' 743 = 131 :=
  pairedStep (c733) (by decide)

private theorem c797 : Nat.primeCounting' 797 = 138 :=
  pairedStep (c743) (by decide)

private theorem c828 : Nat.primeCounting' 828 = 144 :=
  pairedStep (c797) (by decide)

private theorem c829 : Nat.primeCounting' 829 = 144 :=
  pairedStep (c828) (by decide)

private theorem c839 : Nat.primeCounting' 839 = 145 :=
  pairedStep (c829) (by decide)

private theorem c941 : Nat.primeCounting' 941 = 159 :=
  pairedStep (c839) (by decide)

private theorem c971 : Nat.primeCounting' 971 = 163 :=
  pairedStep (c941) (by decide)

private theorem c1011 : Nat.primeCounting' 1011 = 169 :=
  pairedStep (c971) (by decide)

private theorem c1012 : Nat.primeCounting' 1012 = 169 :=
  pairedStep (c1011) (by decide)

private theorem c1013 : Nat.primeCounting' 1013 = 169 :=
  pairedStep (c1012) (by decide)

private theorem c1021 : Nat.primeCounting' 1021 = 171 :=
  pairedStep (c1013) (by decide)

private theorem c1195 : Nat.primeCounting' 1195 = 196 :=
  pairedStep (c1021) (by decide)

private theorem c1196 : Nat.primeCounting' 1196 = 196 :=
  pairedStep (c1195) (by decide)

private theorem c1197 : Nat.primeCounting' 1197 = 196 :=
  pairedStep (c1196) (by decide)

private theorem c1198 : Nat.primeCounting' 1198 = 196 :=
  pairedStep (c1197) (by decide)

private theorem c1199 : Nat.primeCounting' 1199 = 196 :=
  pairedStep (c1198) (by decide)

private theorem c1201 : Nat.primeCounting' 1201 = 196 :=
  pairedStep (c1199) (by decide)

private theorem c1303 : Nat.primeCounting' 1303 = 212 :=
  pairedStep (c1201) (by decide)

private theorem c1429 : Nat.primeCounting' 1429 = 225 :=
  pairedStep (c1303) (by decide)

private theorem c1567 : Nat.primeCounting' 1567 = 246 :=
  pairedStep (c1429) (by decide)

private theorem c1621 : Nat.primeCounting' 1621 = 256 :=
  pairedStep (c1567) (by decide)

private theorem c1777 : Nat.primeCounting' 1777 = 274 :=
  pairedStep (c1621) (by decide)

private theorem c1789 : Nat.primeCounting' 1789 = 277 :=
  pairedStep (c1777) (by decide)

private theorem c1881 : Nat.primeCounting' 1881 = 289 :=
  pairedStep (c1789) (by decide)

private theorem c1882 : Nat.primeCounting' 1882 = 289 :=
  pairedStep (c1881) (by decide)

private theorem c1883 : Nat.primeCounting' 1883 = 289 :=
  pairedStep (c1882) (by decide)

private theorem c1884 : Nat.primeCounting' 1884 = 289 :=
  pairedStep (c1883) (by decide)

private theorem c1885 : Nat.primeCounting' 1885 = 289 :=
  pairedStep (c1884) (by decide)

private theorem c1886 : Nat.primeCounting' 1886 = 289 :=
  pairedStep (c1885) (by decide)

private theorem c1887 : Nat.primeCounting' 1887 = 289 :=
  pairedStep (c1886) (by decide)

private theorem c1888 : Nat.primeCounting' 1888 = 289 :=
  pairedStep (c1887) (by decide)

private theorem c1889 : Nat.primeCounting' 1889 = 289 :=
  pairedStep (c1888) (by decide)

private theorem c1901 : Nat.primeCounting' 1901 = 290 :=
  pairedStep (c1889) (by decide)

private theorem c1949 : Nat.primeCounting' 1949 = 295 :=
  pairedStep (c1901) (by decide)

private theorem c2003 : Nat.primeCounting' 2003 = 303 :=
  pairedStep (c1949) (by decide)

private theorem c2131 : Nat.primeCounting' 2131 = 320 :=
  pairedStep (c2003) (by decide)

private theorem c2145 : Nat.primeCounting' 2145 = 324 :=
  pairedStep (c2131) (by decide)

private theorem c2146 : Nat.primeCounting' 2146 = 324 :=
  pairedStep (c2145) (by decide)

private theorem c2148 : Nat.primeCounting' 2148 = 324 :=
  pairedStep (c2146) (by decide)

private theorem c2149 : Nat.primeCounting' 2149 = 324 :=
  pairedStep (c2148) (by decide)

private theorem c2150 : Nat.primeCounting' 2150 = 324 :=
  pairedStep (c2149) (by decide)

private theorem c2151 : Nat.primeCounting' 2151 = 324 :=
  pairedStep (c2150) (by decide)

private theorem c2152 : Nat.primeCounting' 2152 = 324 :=
  pairedStep (c2151) (by decide)

private theorem c2153 : Nat.primeCounting' 2153 = 324 :=
  pairedStep (c2152) (by decide)

private theorem c2287 : Nat.primeCounting' 2287 = 339 :=
  pairedStep (c2153) (by decide)

private theorem c2439 : Nat.primeCounting' 2439 = 361 :=
  pairedStep (c2287) (by decide)

private theorem c2440 : Nat.primeCounting' 2440 = 361 :=
  pairedStep (c2439) (by decide)

private theorem c2441 : Nat.primeCounting' 2441 = 361 :=
  pairedStep (c2440) (by decide)

private theorem c2447 : Nat.primeCounting' 2447 = 362 :=
  pairedStep (c2441) (by decide)

private theorem c2531 : Nat.primeCounting' 2531 = 369 :=
  pairedStep (c2447) (by decide)

private theorem c2671 : Nat.primeCounting' 2671 = 386 :=
  pairedStep (c2531) (by decide)

private theorem c2743 : Nat.primeCounting' 2743 = 400 :=
  pairedStep (c2671) (by decide)

private theorem c2744 : Nat.primeCounting' 2744 = 400 :=
  pairedStep (c2743) (by decide)

private theorem c2745 : Nat.primeCounting' 2745 = 400 :=
  pairedStep (c2744) (by decide)

private theorem c2746 : Nat.primeCounting' 2746 = 400 :=
  pairedStep (c2745) (by decide)

private theorem c2749 : Nat.primeCounting' 2749 = 400 :=
  pairedStep (c2746) (by decide)

private theorem c2963 : Nat.primeCounting' 2963 = 426 :=
  pairedStep (c2749) (by decide)

private theorem c3000 : Nat.primeCounting' 3000 = 430 :=
  pairedStep (c2963) (by decide)

private theorem c3019 : Nat.primeCounting' 3019 = 432 :=
  pairedStep (c3000) (by decide)

private theorem c3067 : Nat.primeCounting' 3067 = 438 :=
  pairedStep (c3019) (by decide)

private theorem c3085 : Nat.primeCounting' 3085 = 441 :=
  pairedStep (c3067) (by decide)

private theorem c3086 : Nat.primeCounting' 3086 = 441 :=
  pairedStep (c3085) (by decide)

private theorem c3088 : Nat.primeCounting' 3088 = 441 :=
  pairedStep (c3086) (by decide)

private theorem c3089 : Nat.primeCounting' 3089 = 441 :=
  pairedStep (c3088) (by decide)

private theorem c3253 : Nat.primeCounting' 3253 = 458 :=
  pairedStep (c3089) (by decide)

private theorem c3259 : Nat.primeCounting' 3259 = 460 :=
  pairedStep (c3253) (by decide)

private theorem c3329 : Nat.primeCounting' 3329 = 468 :=
  pairedStep (c3259) (by decide)

private theorem c3433 : Nat.primeCounting' 3433 = 480 :=
  pairedStep (c3329) (by decide)

private theorem c3463 : Nat.primeCounting' 3463 = 484 :=
  pairedStep (c3433) (by decide)

private theorem c3593 : Nat.primeCounting' 3593 = 502 :=
  pairedStep (c3463) (by decide)

private theorem c3727 : Nat.primeCounting' 3727 = 519 :=
  pairedStep (c3593) (by decide)

private theorem c3779 : Nat.primeCounting' 3779 = 525 :=
  pairedStep (c3727) (by decide)

private theorem c3805 : Nat.primeCounting' 3805 = 529 :=
  pairedStep (c3779) (by decide)

private theorem c3806 : Nat.primeCounting' 3806 = 529 :=
  pairedStep (c3805) (by decide)

private theorem c3807 : Nat.primeCounting' 3807 = 529 :=
  pairedStep (c3806) (by decide)

private theorem c3808 : Nat.primeCounting' 3808 = 529 :=
  pairedStep (c3807) (by decide)

private theorem c3809 : Nat.primeCounting' 3809 = 529 :=
  pairedStep (c3808) (by decide)

private theorem c3810 : Nat.primeCounting' 3810 = 529 :=
  pairedStep (c3809) (by decide)

private theorem c3811 : Nat.primeCounting' 3811 = 529 :=
  pairedStep (c3810) (by decide)

private theorem c3812 : Nat.primeCounting' 3812 = 529 :=
  pairedStep (c3811) (by decide)

private theorem c3813 : Nat.primeCounting' 3813 = 529 :=
  pairedStep (c3812) (by decide)

private theorem c3814 : Nat.primeCounting' 3814 = 529 :=
  pairedStep (c3813) (by decide)

private theorem c3816 : Nat.primeCounting' 3816 = 529 :=
  pairedStep (c3814) (by decide)

private theorem c3817 : Nat.primeCounting' 3817 = 529 :=
  pairedStep (c3816) (by decide)

private theorem c3818 : Nat.primeCounting' 3818 = 529 :=
  pairedStep (c3817) (by decide)

private theorem c3820 : Nat.primeCounting' 3820 = 529 :=
  pairedStep (c3818) (by decide)

private theorem c3821 : Nat.primeCounting' 3821 = 529 :=
  pairedStep (c3820) (by decide)

private theorem c4021 : Nat.primeCounting' 4021 = 555 :=
  pairedStep (c3821) (by decide)

private theorem c4051 : Nat.primeCounting' 4051 = 558 :=
  pairedStep (c4021) (by decide)

private theorem c4093 : Nat.primeCounting' 4093 = 563 :=
  pairedStep (c4051) (by decide)

private theorem c4099 : Nat.primeCounting' 4099 = 564 :=
  pairedStep (c4093) (by decide)

private theorem c4213 : Nat.primeCounting' 4213 = 576 :=
  pairedStep (c4099) (by decide)

private theorem c4214 : Nat.primeCounting' 4214 = 576 :=
  pairedStep (c4213) (by decide)

private theorem c4215 : Nat.primeCounting' 4215 = 576 :=
  pairedStep (c4214) (by decide)

private theorem c4216 : Nat.primeCounting' 4216 = 576 :=
  pairedStep (c4215) (by decide)

private theorem c4217 : Nat.primeCounting' 4217 = 576 :=
  pairedStep (c4216) (by decide)

private theorem c4229 : Nat.primeCounting' 4229 = 578 :=
  pairedStep (c4217) (by decide)

private theorem c4357 : Nat.primeCounting' 4357 = 594 :=
  pairedStep (c4229) (by decide)

private theorem c4597 : Nat.primeCounting' 4597 = 621 :=
  pairedStep (c4357) (by decide)

private theorem c4639 : Nat.primeCounting' 4639 = 625 :=
  pairedStep (c4597) (by decide)

private theorem c4793 : Nat.primeCounting' 4793 = 644 :=
  pairedStep (c4639) (by decide)

private theorem c4871 : Nat.primeCounting' 4871 = 651 :=
  pairedStep (c4793) (by decide)

private theorem c5021 : Nat.primeCounting' 5021 = 672 :=
  pairedStep (c4871) (by decide)

private theorem c5053 : Nat.primeCounting' 5053 = 676 :=
  pairedStep (c5021) (by decide)

private theorem c5054 : Nat.primeCounting' 5054 = 676 :=
  pairedStep (c5053) (by decide)

private theorem c5055 : Nat.primeCounting' 5055 = 676 :=
  pairedStep (c5054) (by decide)

private theorem c5057 : Nat.primeCounting' 5057 = 676 :=
  pairedStep (c5055) (by decide)

private theorem c5058 : Nat.primeCounting' 5058 = 676 :=
  pairedStep (c5057) (by decide)

private theorem c5059 : Nat.primeCounting' 5059 = 676 :=
  pairedStep (c5058) (by decide)

private theorem c5167 : Nat.primeCounting' 5167 = 687 :=
  pairedStep (c5059) (by decide)

private theorem c5407 : Nat.primeCounting' 5407 = 712 :=
  pairedStep (c5167) (by decide)

private theorem c5521 : Nat.primeCounting' 5521 = 729 :=
  pairedStep (c5407) (by decide)

private theorem c5897 : Nat.primeCounting' 5897 = 775 :=
  pairedStep (c5521) (by decide)

private theorem c5953 : Nat.primeCounting' 5953 = 780 :=
  pairedStep (c5897) (by decide)

private theorem c6000 : Nat.primeCounting' 6000 = 783 :=
  pairedStep (c5953) (by decide)

private theorem c6009 : Nat.primeCounting' 6009 = 784 :=
  pairedStep (c6000) (by decide)

private theorem c6011 : Nat.primeCounting' 6011 = 784 :=
  pairedStep (c6009) (by decide)

private theorem c6047 : Nat.primeCounting' 6047 = 788 :=
  pairedStep (c6011) (by decide)

private theorem c6271 : Nat.primeCounting' 6271 = 815 :=
  pairedStep (c6047) (by decide)

private theorem c6481 : Nat.primeCounting' 6481 = 840 :=
  pairedStep (c6271) (by decide)

private theorem c6483 : Nat.primeCounting' 6483 = 841 :=
  pairedStep (c6481) (by decide)

private theorem c6487 : Nat.primeCounting' 6487 = 841 :=
  pairedStep (c6483) (by decide)

private theorem c6488 : Nat.primeCounting' 6488 = 841 :=
  pairedStep (c6487) (by decide)

private theorem c6489 : Nat.primeCounting' 6489 = 841 :=
  pairedStep (c6488) (by decide)

private theorem c6490 : Nat.primeCounting' 6490 = 841 :=
  pairedStep (c6489) (by decide)

private theorem c6491 : Nat.primeCounting' 6491 = 841 :=
  pairedStep (c6490) (by decide)

private theorem c6737 : Nat.primeCounting' 6737 = 868 :=
  pairedStep (c6491) (by decide)

private theorem c6781 : Nat.primeCounting' 6781 = 872 :=
  pairedStep (c6737) (by decide)

private theorem c7001 : Nat.primeCounting' 7001 = 900 :=
  pairedStep (c6781) (by decide)

private theorem c7187 : Nat.primeCounting' 7187 = 917 :=
  pairedStep (c7001) (by decide)

private theorem c7369 : Nat.primeCounting' 7369 = 937 :=
  pairedStep (c7187) (by decide)

private theorem c7576 : Nat.primeCounting' 7576 = 961 :=
  pairedStep (c7369) (by decide)

private theorem c7577 : Nat.primeCounting' 7577 = 961 :=
  pairedStep (c7576) (by decide)

private theorem c7703 : Nat.primeCounting' 7703 = 977 :=
  pairedStep (c7577) (by decide)

private theorem c7841 : Nat.primeCounting' 7841 = 990 :=
  pairedStep (c7703) (by decide)

private theorem c8163 : Nat.primeCounting' 8163 = 1024 :=
  pairedStep (c7841) (by decide)

private theorem c8164 : Nat.primeCounting' 8164 = 1024 :=
  pairedStep (c8163) (by decide)

private theorem c8166 : Nat.primeCounting' 8166 = 1024 :=
  pairedStep (c8164) (by decide)

private theorem c8740 : Nat.primeCounting' 8740 = 1089 :=
  pairedStep (c8166) (by decide)

private theorem c8741 : Nat.primeCounting' 8741 = 1089 :=
  pairedStep (c8740) (by decide)

private theorem c9000 : Nat.primeCounting' 9000 = 1117 :=
  pairedStep (c8741) (by decide)

private theorem c9343 : Nat.primeCounting' 9343 = 1156 :=
  pairedStep (c9000) (by decide)

private theorem c9934 : Nat.primeCounting' 9934 = 1225 :=
  pairedStep (c9343) (by decide)

private theorem c9937 : Nat.primeCounting' 9937 = 1225 :=
  pairedStep (c9934) (by decide)

private theorem c9938 : Nat.primeCounting' 9938 = 1225 :=
  pairedStep (c9937) (by decide)

private theorem c9941 : Nat.primeCounting' 9941 = 1225 :=
  pairedStep (c9938) (by decide)

private theorem c11323 : Nat.primeCounting' 11323 = 1369 :=
  pairedStep (c9941) (by decide)

private theorem c11324 : Nat.primeCounting' 11324 = 1369 :=
  pairedStep (c11323) (by decide)

private theorem c11325 : Nat.primeCounting' 11325 = 1369 :=
  pairedStep (c11324) (by decide)

private theorem c11326 : Nat.primeCounting' 11326 = 1369 :=
  pairedStep (c11325) (by decide)

private theorem c11327 : Nat.primeCounting' 11327 = 1369 :=
  pairedStep (c11326) (by decide)

private theorem c11328 : Nat.primeCounting' 11328 = 1369 :=
  pairedStep (c11327) (by decide)

private theorem c11329 : Nat.primeCounting' 11329 = 1369 :=
  pairedStep (c11328) (by decide)

private theorem c12000 : Nat.primeCounting' 12000 = 1438 :=
  pairedStep (c11329) (by decide)

private theorem c12051 : Nat.primeCounting' 12051 = 1444 :=
  pairedStep (c12000) (by decide)

private theorem c12053 : Nat.primeCounting' 12053 = 1444 :=
  pairedStep (c12051) (by decide)

private theorem c12054 : Nat.primeCounting' 12054 = 1444 :=
  pairedStep (c12053) (by decide)

private theorem c12055 : Nat.primeCounting' 12055 = 1444 :=
  pairedStep (c12054) (by decide)

private theorem c12057 : Nat.primeCounting' 12057 = 1444 :=
  pairedStep (c12055) (by decide)

private theorem c12061 : Nat.primeCounting' 12061 = 1444 :=
  pairedStep (c12057) (by decide)

private theorem c12063 : Nat.primeCounting' 12063 = 1444 :=
  pairedStep (c12061) (by decide)

private theorem c12065 : Nat.primeCounting' 12065 = 1444 :=
  pairedStep (c12063) (by decide)

private theorem c12069 : Nat.primeCounting' 12069 = 1444 :=
  pairedStep (c12065) (by decide)

private theorem c12070 : Nat.primeCounting' 12070 = 1444 :=
  pairedStep (c12069) (by decide)

private theorem c12071 : Nat.primeCounting' 12071 = 1444 :=
  pairedStep (c12070) (by decide)

private theorem c12745 : Nat.primeCounting' 12745 = 1521 :=
  pairedStep (c12071) (by decide)

private theorem c12748 : Nat.primeCounting' 12748 = 1521 :=
  pairedStep (c12745) (by decide)

private theorem c12751 : Nat.primeCounting' 12751 = 1521 :=
  pairedStep (c12748) (by decide)

private theorem c12753 : Nat.primeCounting' 12753 = 1521 :=
  pairedStep (c12751) (by decide)

private theorem c12754 : Nat.primeCounting' 12754 = 1521 :=
  pairedStep (c12753) (by decide)

private theorem c12755 : Nat.primeCounting' 12755 = 1521 :=
  pairedStep (c12754) (by decide)

private theorem c13501 : Nat.primeCounting' 13501 = 1600 :=
  pairedStep (c12755) (by decide)

private theorem c13502 : Nat.primeCounting' 13502 = 1600 :=
  pairedStep (c13501) (by decide)

private theorem c13504 : Nat.primeCounting' 13504 = 1600 :=
  pairedStep (c13502) (by decide)

private theorem c13505 : Nat.primeCounting' 13505 = 1600 :=
  pairedStep (c13504) (by decide)

private theorem c13506 : Nat.primeCounting' 13506 = 1600 :=
  pairedStep (c13505) (by decide)

private theorem c13509 : Nat.primeCounting' 13509 = 1600 :=
  pairedStep (c13506) (by decide)

private theorem c13510 : Nat.primeCounting' 13510 = 1600 :=
  pairedStep (c13509) (by decide)

private theorem c13511 : Nat.primeCounting' 13511 = 1600 :=
  pairedStep (c13510) (by decide)

private theorem c13513 : Nat.primeCounting' 13513 = 1600 :=
  pairedStep (c13511) (by decide)

private theorem c14329 : Nat.primeCounting' 14329 = 1681 :=
  pairedStep (c13513) (by decide)

private theorem c14330 : Nat.primeCounting' 14330 = 1681 :=
  pairedStep (c14329) (by decide)

private theorem c14337 : Nat.primeCounting' 14337 = 1681 :=
  pairedStep (c14330) (by decide)

private theorem c14338 : Nat.primeCounting' 14338 = 1681 :=
  pairedStep (c14337) (by decide)

private theorem c14339 : Nat.primeCounting' 14339 = 1681 :=
  pairedStep (c14338) (by decide)

private theorem c14341 : Nat.primeCounting' 14341 = 1681 :=
  pairedStep (c14339) (by decide)

private theorem c15000 : Nat.primeCounting' 15000 = 1754 :=
  pairedStep (c14341) (by decide)

private theorem c15103 : Nat.primeCounting' 15103 = 1764 :=
  pairedStep (c15000) (by decide)

private theorem c15106 : Nat.primeCounting' 15106 = 1764 :=
  pairedStep (c15103) (by decide)

private theorem c15107 : Nat.primeCounting' 15107 = 1764 :=
  pairedStep (c15106) (by decide)

private theorem c15879 : Nat.primeCounting' 15879 = 1849 :=
  pairedStep (c15107) (by decide)

private theorem c15881 : Nat.primeCounting' 15881 = 1849 :=
  pairedStep (c15879) (by decide)

private theorem c16753 : Nat.primeCounting' 16753 = 1936 :=
  pairedStep (c15881) (by decide)

private theorem c16759 : Nat.primeCounting' 16759 = 1936 :=
  pairedStep (c16753) (by decide)

private theorem c17613 : Nat.primeCounting' 17613 = 2025 :=
  pairedStep (c16759) (by decide)

private theorem c17617 : Nat.primeCounting' 17617 = 2025 :=
  pairedStep (c17613) (by decide)

private theorem c17619 : Nat.primeCounting' 17619 = 2025 :=
  pairedStep (c17617) (by decide)

private theorem c17621 : Nat.primeCounting' 17621 = 2025 :=
  pairedStep (c17619) (by decide)

private theorem c17622 : Nat.primeCounting' 17622 = 2025 :=
  pairedStep (c17621) (by decide)

private theorem c17623 : Nat.primeCounting' 17623 = 2025 :=
  pairedStep (c17622) (by decide)

private theorem c18000 : Nat.primeCounting' 18000 = 2064 :=
  pairedStep (c17623) (by decide)

private theorem c18463 : Nat.primeCounting' 18463 = 2116 :=
  pairedStep (c18000) (by decide)

private theorem c18468 : Nat.primeCounting' 18468 = 2116 :=
  pairedStep (c18463) (by decide)

private theorem c18469 : Nat.primeCounting' 18469 = 2116 :=
  pairedStep (c18468) (by decide)

private theorem c18470 : Nat.primeCounting' 18470 = 2116 :=
  pairedStep (c18469) (by decide)

private theorem c18472 : Nat.primeCounting' 18472 = 2116 :=
  pairedStep (c18470) (by decide)

private theorem c18474 : Nat.primeCounting' 18474 = 2116 :=
  pairedStep (c18472) (by decide)

private theorem c18476 : Nat.primeCounting' 18476 = 2116 :=
  pairedStep (c18474) (by decide)

private theorem c18481 : Nat.primeCounting' 18481 = 2116 :=
  pairedStep (c18476) (by decide)

private theorem c19475 : Nat.primeCounting' 19475 = 2209 :=
  pairedStep (c18481) (by decide)

private theorem c19476 : Nat.primeCounting' 19476 = 2209 :=
  pairedStep (c19475) (by decide)

private theorem c20395 : Nat.primeCounting' 20395 = 2304 :=
  pairedStep (c19476) (by decide)

private theorem c20399 : Nat.primeCounting' 20399 = 2304 :=
  pairedStep (c20395) (by decide)

private theorem c21000 : Nat.primeCounting' 21000 = 2360 :=
  pairedStep (c20399) (by decide)

private theorem c22309 : Nat.primeCounting' 22309 = 2500 :=
  pairedStep (c21000) (by decide)

private theorem c22311 : Nat.primeCounting' 22311 = 2500 :=
  pairedStep (c22309) (by decide)

private theorem c22321 : Nat.primeCounting' 22321 = 2500 :=
  pairedStep (c22311) (by decide)

private theorem c22326 : Nat.primeCounting' 22326 = 2500 :=
  pairedStep (c22321) (by decide)

private theorem c22327 : Nat.primeCounting' 22327 = 2500 :=
  pairedStep (c22326) (by decide)

private theorem c22331 : Nat.primeCounting' 22331 = 2500 :=
  pairedStep (c22327) (by decide)

private theorem c22335 : Nat.primeCounting' 22335 = 2500 :=
  pairedStep (c22331) (by decide)

private theorem c22339 : Nat.primeCounting' 22339 = 2500 :=
  pairedStep (c22335) (by decide)

private theorem c22340 : Nat.primeCounting' 22340 = 2500 :=
  pairedStep (c22339) (by decide)

private theorem c22342 : Nat.primeCounting' 22342 = 2500 :=
  pairedStep (c22340) (by decide)

private theorem c23329 : Nat.primeCounting' 23329 = 2601 :=
  pairedStep (c22342) (by decide)

private theorem c23330 : Nat.primeCounting' 23330 = 2601 :=
  pairedStep (c23329) (by decide)

private theorem c23332 : Nat.primeCounting' 23332 = 2601 :=
  pairedStep (c23330) (by decide)

private theorem c24000 : Nat.primeCounting' 24000 = 2668 :=
  pairedStep (c23332) (by decide)

private theorem c24361 : Nat.primeCounting' 24361 = 2704 :=
  pairedStep (c24000) (by decide)

private theorem c24363 : Nat.primeCounting' 24363 = 2704 :=
  pairedStep (c24361) (by decide)

private theorem c24366 : Nat.primeCounting' 24366 = 2704 :=
  pairedStep (c24363) (by decide)

private theorem c24367 : Nat.primeCounting' 24367 = 2704 :=
  pairedStep (c24366) (by decide)

private theorem c24368 : Nat.primeCounting' 24368 = 2704 :=
  pairedStep (c24367) (by decide)

private theorem c25471 : Nat.primeCounting' 25471 = 2809 :=
  pairedStep (c24368) (by decide)

private theorem c26575 : Nat.primeCounting' 26575 = 2916 :=
  pairedStep (c25471) (by decide)

private theorem c26577 : Nat.primeCounting' 26577 = 2916 :=
  pairedStep (c26575) (by decide)

private theorem c26581 : Nat.primeCounting' 26581 = 2916 :=
  pairedStep (c26577) (by decide)

private theorem c26586 : Nat.primeCounting' 26586 = 2916 :=
  pairedStep (c26581) (by decide)

private theorem c26587 : Nat.primeCounting' 26587 = 2916 :=
  pairedStep (c26586) (by decide)

private theorem c26589 : Nat.primeCounting' 26589 = 2916 :=
  pairedStep (c26587) (by decide)

private theorem c27000 : Nat.primeCounting' 27000 = 2961 :=
  pairedStep (c26589) (by decide)

private theorem c27741 : Nat.primeCounting' 27741 = 3025 :=
  pairedStep (c27000) (by decide)

private theorem c28797 : Nat.primeCounting' 28797 = 3136 :=
  pairedStep (c27741) (by decide)

private theorem c28798 : Nat.primeCounting' 28798 = 3136 :=
  pairedStep (c28797) (by decide)

private theorem c28799 : Nat.primeCounting' 28799 = 3136 :=
  pairedStep (c28798) (by decide)

private theorem c28800 : Nat.primeCounting' 28800 = 3136 :=
  pairedStep (c28799) (by decide)

private theorem c28801 : Nat.primeCounting' 28801 = 3136 :=
  pairedStep (c28800) (by decide)

private theorem c28805 : Nat.primeCounting' 28805 = 3136 :=
  pairedStep (c28801) (by decide)

private theorem c28806 : Nat.primeCounting' 28806 = 3136 :=
  pairedStep (c28805) (by decide)

private theorem c30000 : Nat.primeCounting' 30000 = 3245 :=
  pairedStep (c28806) (by decide)

private theorem c30049 : Nat.primeCounting' 30049 = 3249 :=
  pairedStep (c30000) (by decide)

private theorem c30052 : Nat.primeCounting' 30052 = 3249 :=
  pairedStep (c30049) (by decide)

private theorem c30053 : Nat.primeCounting' 30053 = 3249 :=
  pairedStep (c30052) (by decide)

private theorem c30054 : Nat.primeCounting' 30054 = 3249 :=
  pairedStep (c30053) (by decide)

private theorem c30057 : Nat.primeCounting' 30057 = 3249 :=
  pairedStep (c30054) (by decide)

private theorem c30058 : Nat.primeCounting' 30058 = 3249 :=
  pairedStep (c30057) (by decide)

private theorem c30059 : Nat.primeCounting' 30059 = 3249 :=
  pairedStep (c30058) (by decide)

private theorem c31231 : Nat.primeCounting' 31231 = 3364 :=
  pairedStep (c30059) (by decide)

private theorem c32431 : Nat.primeCounting' 32431 = 3481 :=
  pairedStep (c31231) (by decide)

private theorem c32437 : Nat.primeCounting' 32437 = 3481 :=
  pairedStep (c32431) (by decide)

private theorem c32440 : Nat.primeCounting' 32440 = 3481 :=
  pairedStep (c32437) (by decide)

private theorem c33000 : Nat.primeCounting' 33000 = 3538 :=
  pairedStep (c32440) (by decide)

private theorem c33616 : Nat.primeCounting' 33616 = 3600 :=
  pairedStep (c33000) (by decide)

private theorem c34851 : Nat.primeCounting' 34851 = 3721 :=
  pairedStep (c33616) (by decide)

private theorem c34861 : Nat.primeCounting' 34861 = 3721 :=
  pairedStep (c34851) (by decide)

private theorem c34862 : Nat.primeCounting' 34862 = 3721 :=
  pairedStep (c34861) (by decide)

private theorem c34867 : Nat.primeCounting' 34867 = 3721 :=
  pairedStep (c34862) (by decide)

private theorem c34870 : Nat.primeCounting' 34870 = 3721 :=
  pairedStep (c34867) (by decide)

private theorem c36000 : Nat.primeCounting' 36000 = 3824 :=
  pairedStep (c34870) (by decide)

private theorem c36224 : Nat.primeCounting' 36224 = 3844 :=
  pairedStep (c36000) (by decide)

private theorem c36226 : Nat.primeCounting' 36226 = 3844 :=
  pairedStep (c36224) (by decide)

private theorem c37505 : Nat.primeCounting' 37505 = 3969 :=
  pairedStep (c36226) (by decide)

private theorem c37507 : Nat.primeCounting' 37507 = 3969 :=
  pairedStep (c37505) (by decide)

private theorem c38875 : Nat.primeCounting' 38875 = 4096 :=
  pairedStep (c37507) (by decide)

private theorem c38882 : Nat.primeCounting' 38882 = 4096 :=
  pairedStep (c38875) (by decide)

private theorem c38884 : Nat.primeCounting' 38884 = 4096 :=
  pairedStep (c38882) (by decide)

private theorem c38890 : Nat.primeCounting' 38890 = 4096 :=
  pairedStep (c38884) (by decide)

private theorem c39000 : Nat.primeCounting' 39000 = 4107 :=
  pairedStep (c38890) (by decide)

private theorem c40233 : Nat.primeCounting' 40233 = 4225 :=
  pairedStep (c39000) (by decide)

private theorem c40236 : Nat.primeCounting' 40236 = 4225 :=
  pairedStep (c40233) (by decide)

private theorem c40237 : Nat.primeCounting' 40237 = 4225 :=
  pairedStep (c40236) (by decide)

private theorem c41645 : Nat.primeCounting' 41645 = 4356 :=
  pairedStep (c40237) (by decide)

private theorem c41647 : Nat.primeCounting' 41647 = 4356 :=
  pairedStep (c41645) (by decide)

private theorem c42000 : Nat.primeCounting' 42000 = 4392 :=
  pairedStep (c41647) (by decide)

private theorem c42945 : Nat.primeCounting' 42945 = 4489 :=
  pairedStep (c42000) (by decide)

private theorem c42947 : Nat.primeCounting' 42947 = 4489 :=
  pairedStep (c42945) (by decide)

private theorem c42948 : Nat.primeCounting' 42948 = 4489 :=
  pairedStep (c42947) (by decide)

private theorem c42952 : Nat.primeCounting' 42952 = 4489 :=
  pairedStep (c42948) (by decide)

private theorem c42953 : Nat.primeCounting' 42953 = 4489 :=
  pairedStep (c42952) (by decide)

private theorem c44500 : Nat.primeCounting' 44500 = 4624 :=
  pairedStep (c42953) (by decide)

private theorem c44501 : Nat.primeCounting' 44501 = 4624 :=
  pairedStep (c44500) (by decide)

private theorem c45000 : Nat.primeCounting' 45000 = 4675 :=
  pairedStep (c44501) (by decide)

private theorem c45991 : Nat.primeCounting' 45991 = 4761 :=
  pairedStep (c45000) (by decide)

private theorem c45995 : Nat.primeCounting' 45995 = 4761 :=
  pairedStep (c45991) (by decide)

private theorem c46000 : Nat.primeCounting' 46000 = 4761 :=
  pairedStep (c45995) (by decide)

private theorem c46003 : Nat.primeCounting' 46003 = 4761 :=
  pairedStep (c46000) (by decide)

private theorem c46005 : Nat.primeCounting' 46005 = 4761 :=
  pairedStep (c46003) (by decide)

private theorem c46009 : Nat.primeCounting' 46009 = 4761 :=
  pairedStep (c46005) (by decide)

private theorem c46011 : Nat.primeCounting' 46011 = 4761 :=
  pairedStep (c46009) (by decide)

private theorem c46014 : Nat.primeCounting' 46014 = 4761 :=
  pairedStep (c46011) (by decide)

private theorem c46017 : Nat.primeCounting' 46017 = 4761 :=
  pairedStep (c46014) (by decide)

private theorem c46021 : Nat.primeCounting' 46021 = 4761 :=
  pairedStep (c46017) (by decide)

private theorem c47531 : Nat.primeCounting' 47531 = 4900 :=
  pairedStep (c46021) (by decide)

private theorem c47533 : Nat.primeCounting' 47533 = 4900 :=
  pairedStep (c47531) (by decide)

private theorem c48000 : Nat.primeCounting' 48000 = 4946 :=
  pairedStep (c47533) (by decide)

private theorem c49039 : Nat.primeCounting' 49039 = 5041 :=
  pairedStep (c48000) (by decide)

private theorem c49040 : Nat.primeCounting' 49040 = 5041 :=
  pairedStep (c49039) (by decide)

private theorem c49041 : Nat.primeCounting' 49041 = 5041 :=
  pairedStep (c49040) (by decide)

private theorem c50545 : Nat.primeCounting' 50545 = 5184 :=
  pairedStep (c49041) (by decide)

private theorem c50546 : Nat.primeCounting' 50546 = 5184 :=
  pairedStep (c50545) (by decide)

private theorem c51000 : Nat.primeCounting' 51000 = 5222 :=
  pairedStep (c50546) (by decide)

private theorem c52126 : Nat.primeCounting' 52126 = 5329 :=
  pairedStep (c51000) (by decide)

private theorem c52127 : Nat.primeCounting' 52127 = 5329 :=
  pairedStep (c52126) (by decide)

private theorem c53733 : Nat.primeCounting' 53733 = 5476 :=
  pairedStep (c52127) (by decide)

private theorem c53735 : Nat.primeCounting' 53735 = 5476 :=
  pairedStep (c53733) (by decide)

private theorem c53736 : Nat.primeCounting' 53736 = 5476 :=
  pairedStep (c53735) (by decide)

private theorem c53738 : Nat.primeCounting' 53738 = 5476 :=
  pairedStep (c53736) (by decide)

private theorem c53739 : Nat.primeCounting' 53739 = 5476 :=
  pairedStep (c53738) (by decide)

private theorem c53740 : Nat.primeCounting' 53740 = 5476 :=
  pairedStep (c53739) (by decide)

private theorem c53743 : Nat.primeCounting' 53743 = 5476 :=
  pairedStep (c53740) (by decide)

private theorem c53748 : Nat.primeCounting' 53748 = 5476 :=
  pairedStep (c53743) (by decide)

private theorem c53751 : Nat.primeCounting' 53751 = 5476 :=
  pairedStep (c53748) (by decide)

private theorem c53755 : Nat.primeCounting' 53755 = 5476 :=
  pairedStep (c53751) (by decide)

private theorem c53758 : Nat.primeCounting' 53758 = 5476 :=
  pairedStep (c53755) (by decide)

private theorem c54000 : Nat.primeCounting' 54000 = 5500 :=
  pairedStep (c53758) (by decide)

private theorem c55385 : Nat.primeCounting' 55385 = 5625 :=
  pairedStep (c54000) (by decide)

private theorem c55388 : Nat.primeCounting' 55388 = 5625 :=
  pairedStep (c55385) (by decide)

private theorem c55389 : Nat.primeCounting' 55389 = 5625 :=
  pairedStep (c55388) (by decide)

private theorem c56953 : Nat.primeCounting' 56953 = 5776 :=
  pairedStep (c55389) (by decide)

private theorem c56957 : Nat.primeCounting' 56957 = 5776 :=
  pairedStep (c56953) (by decide)

private theorem c57000 : Nat.primeCounting' 57000 = 5782 :=
  pairedStep (c56957) (by decide)

private theorem c58589 : Nat.primeCounting' 58589 = 5929 :=
  pairedStep (c57000) (by decide)

private theorem c58591 : Nat.primeCounting' 58591 = 5929 :=
  pairedStep (c58589) (by decide)

private theorem c58599 : Nat.primeCounting' 58599 = 5929 :=
  pairedStep (c58591) (by decide)

private theorem c60000 : Nat.primeCounting' 60000 = 6057 :=
  pairedStep (c58599) (by decide)

private theorem c60292 : Nat.primeCounting' 60292 = 6084 :=
  pairedStep (c60000) (by decide)

private theorem c62085 : Nat.primeCounting' 62085 = 6241 :=
  pairedStep (c60292) (by decide)

private theorem c62091 : Nat.primeCounting' 62091 = 6241 :=
  pairedStep (c62085) (by decide)

private theorem c62093 : Nat.primeCounting' 62093 = 6241 :=
  pairedStep (c62091) (by decide)

private theorem c62095 : Nat.primeCounting' 62095 = 6241 :=
  pairedStep (c62093) (by decide)

private theorem c62099 : Nat.primeCounting' 62099 = 6241 :=
  pairedStep (c62095) (by decide)

private theorem c63000 : Nat.primeCounting' 63000 = 6320 :=
  pairedStep (c62099) (by decide)

private theorem c63823 : Nat.primeCounting' 63823 = 6400 :=
  pairedStep (c63000) (by decide)

private theorem c65689 : Nat.primeCounting' 65689 = 6561 :=
  pairedStep (c63823) (by decide)

private theorem c65690 : Nat.primeCounting' 65690 = 6561 :=
  pairedStep (c65689) (by decide)

private theorem c66000 : Nat.primeCounting' 66000 = 6591 :=
  pairedStep (c65690) (by decide)

private theorem c69000 : Nat.primeCounting' 69000 = 6854 :=
  wheelStep (c66000) (by decide)

private theorem c71277 : Nat.primeCounting' 71277 = 7056 :=
  pairedStep (c69000) (by decide)

private theorem c71281 : Nat.primeCounting' 71281 = 7056 :=
  pairedStep (c71277) (by decide)

private theorem c71285 : Nat.primeCounting' 71285 = 7056 :=
  pairedStep (c71281) (by decide)

private theorem c71287 : Nat.primeCounting' 71287 = 7056 :=
  pairedStep (c71285) (by decide)

private theorem c72000 : Nat.primeCounting' 72000 = 7128 :=
  pairedStep (c71287) (by decide)

private theorem c73063 : Nat.primeCounting' 73063 = 7225 :=
  pairedStep (c72000) (by decide)

private theorem c75000 : Nat.primeCounting' 75000 = 7393 :=
  pairedStep (c73063) (by decide)

private theorem c75021 : Nat.primeCounting' 75021 = 7396 :=
  pairedStep (c75000) (by decide)

private theorem c75025 : Nat.primeCounting' 75025 = 7396 :=
  pairedStep (c75021) (by decide)

private theorem c78000 : Nat.primeCounting' 78000 = 7662 :=
  pairedStep (c75025) (by decide)

private theorem c81000 : Nat.primeCounting' 81000 = 7925 :=
  wheelStep (c78000) (by decide)

private theorem c82901 : Nat.primeCounting' 82901 = 8100 :=
  pairedStep (c81000) (by decide)

private theorem c82903 : Nat.primeCounting' 82903 = 8100 :=
  pairedStep (c82901) (by decide)

private theorem c84000 : Nat.primeCounting' 84000 = 8190 :=
  pairedStep (c82903) (by decide)

private theorem c85045 : Nat.primeCounting' 85045 = 8281 :=
  pairedStep (c84000) (by decide)

private theorem c87000 : Nat.primeCounting' 87000 = 8450 :=
  pairedStep (c85045) (by decide)

private theorem c87153 : Nat.primeCounting' 87153 = 8464 :=
  pairedStep (c87000) (by decide)

private theorem c87164 : Nat.primeCounting' 87164 = 8464 :=
  pairedStep (c87153) (by decide)

private theorem c87166 : Nat.primeCounting' 87166 = 8464 :=
  pairedStep (c87164) (by decide)

private theorem c87169 : Nat.primeCounting' 87169 = 8464 :=
  pairedStep (c87166) (by decide)

private theorem c87172 : Nat.primeCounting' 87172 = 8464 :=
  pairedStep (c87169) (by decide)

private theorem c87173 : Nat.primeCounting' 87173 = 8464 :=
  pairedStep (c87172) (by decide)

private theorem c87174 : Nat.primeCounting' 87174 = 8464 :=
  pairedStep (c87173) (by decide)

private theorem c87175 : Nat.primeCounting' 87175 = 8464 :=
  pairedStep (c87174) (by decide)

private theorem c87176 : Nat.primeCounting' 87176 = 8464 :=
  pairedStep (c87175) (by decide)

private theorem c89305 : Nat.primeCounting' 89305 = 8649 :=
  pairedStep (c87176) (by decide)

private theorem c90000 : Nat.primeCounting' 90000 = 8713 :=
  pairedStep (c89305) (by decide)

private theorem c93000 : Nat.primeCounting' 93000 = 8984 :=
  wheelStep (c90000) (by decide)

private theorem c93481 : Nat.primeCounting' 93481 = 9025 :=
  pairedStep (c93000) (by decide)

private theorem c95609 : Nat.primeCounting' 95609 = 9216 :=
  pairedStep (c93481) (by decide)

private theorem c96000 : Nat.primeCounting' 96000 = 9252 :=
  pairedStep (c95609) (by decide)

private theorem c97882 : Nat.primeCounting' 97882 = 9409 :=
  pairedStep (c96000) (by decide)

private theorem c97883 : Nat.primeCounting' 97883 = 9409 :=
  pairedStep (c97882) (by decide)

private theorem c99000 : Nat.primeCounting' 99000 = 9505 :=
  pairedStep (c97883) (by decide)

private theorem c100171 : Nat.primeCounting' 100171 = 9604 :=
  pairedStep (c99000) (by decide)

private theorem c102000 : Nat.primeCounting' 102000 = 9766 :=
  pairedStep (c100171) (by decide)

private theorem c102337 : Nat.primeCounting' 102337 = 9801 :=
  pairedStep (c102000) (by decide)

private theorem c104743 : Nat.primeCounting' 104743 = 10000 :=
  pairedStep (c102337) (by decide)

private theorem c105000 : Nat.primeCounting' 105000 = 10024 :=
  pairedStep (c104743) (by decide)

private theorem c108000 : Nat.primeCounting' 108000 = 10274 :=
  wheelStep (c105000) (by decide)

private theorem c109444 : Nat.primeCounting' 109444 = 10404 :=
  pairedStep (c108000) (by decide)

private theorem c109447 : Nat.primeCounting' 109447 = 10404 :=
  pairedStep (c109444) (by decide)

private theorem c109451 : Nat.primeCounting' 109451 = 10404 :=
  pairedStep (c109447) (by decide)

private theorem c111000 : Nat.primeCounting' 111000 = 10536 :=
  pairedStep (c109451) (by decide)

private theorem c111865 : Nat.primeCounting' 111865 = 10609 :=
  pairedStep (c111000) (by decide)

private theorem c114000 : Nat.primeCounting' 114000 = 10789 :=
  pairedStep (c111865) (by decide)

private theorem c114301 : Nat.primeCounting' 114301 = 10816 :=
  pairedStep (c114000) (by decide)

private theorem c114305 : Nat.primeCounting' 114305 = 10816 :=
  pairedStep (c114301) (by decide)

private theorem c117000 : Nat.primeCounting' 117000 = 11045 :=
  pairedStep (c114305) (by decide)

private theorem c120000 : Nat.primeCounting' 120000 = 11301 :=
  wheelStep (c117000) (by decide)

private theorem c121633 : Nat.primeCounting' 121633 = 11449 :=
  pairedStep (c120000) (by decide)

private theorem c123000 : Nat.primeCounting' 123000 = 11563 :=
  pairedStep (c121633) (by decide)

private theorem c126000 : Nat.primeCounting' 126000 = 11818 :=
  wheelStep (c123000) (by decide)

private theorem c126721 : Nat.primeCounting' 126721 = 11881 :=
  pairedStep (c126000) (by decide)

private theorem c126726 : Nat.primeCounting' 126726 = 11881 :=
  pairedStep (c126721) (by decide)

private theorem c126729 : Nat.primeCounting' 126729 = 11881 :=
  pairedStep (c126726) (by decide)

private theorem c129000 : Nat.primeCounting' 129000 = 12076 :=
  pairedStep (c126729) (by decide)

private theorem c129286 : Nat.primeCounting' 129286 = 12100 :=
  pairedStep (c129000) (by decide)

private theorem c131931 : Nat.primeCounting' 131931 = 12321 :=
  pairedStep (c129286) (by decide)

private theorem c131932 : Nat.primeCounting' 131932 = 12321 :=
  pairedStep (c131931) (by decide)

private theorem c132000 : Nat.primeCounting' 132000 = 12327 :=
  pairedStep (c131932) (by decide)

private theorem c135000 : Nat.primeCounting' 135000 = 12576 :=
  wheelStep (c132000) (by decide)

private theorem c138000 : Nat.primeCounting' 138000 = 12841 :=
  wheelStep (c135000) (by decide)

private theorem c139871 : Nat.primeCounting' 139871 = 12996 :=
  pairedStep (c138000) (by decide)

private theorem c141000 : Nat.primeCounting' 141000 = 13097 :=
  pairedStep (c139871) (by decide)

private theorem c144000 : Nat.primeCounting' 144000 = 13343 :=
  wheelStep (c141000) (by decide)

private theorem c147000 : Nat.primeCounting' 147000 = 13591 :=
  wheelStep (c144000) (by decide)

private theorem c150000 : Nat.primeCounting' 150000 = 13848 :=
  wheelStep (c147000) (by decide)

private theorem c153000 : Nat.primeCounting' 153000 = 14111 :=
  wheelStep (c150000) (by decide)

private theorem c153613 : Nat.primeCounting' 153613 = 14161 :=
  pairedStep (c153000) (by decide)

private theorem c153616 : Nat.primeCounting' 153616 = 14161 :=
  pairedStep (c153613) (by decide)

private theorem c153622 : Nat.primeCounting' 153622 = 14161 :=
  pairedStep (c153616) (by decide)

private theorem c156000 : Nat.primeCounting' 156000 = 14357 :=
  pairedStep (c153622) (by decide)

private theorem c156599 : Nat.primeCounting' 156599 = 14400 :=
  pairedStep (c156000) (by decide)

private theorem c156601 : Nat.primeCounting' 156601 = 14400 :=
  pairedStep (c156599) (by decide)

private theorem c159000 : Nat.primeCounting' 159000 = 14598 :=
  pairedStep (c156601) (by decide)

private theorem c159527 : Nat.primeCounting' 159527 = 14641 :=
  pairedStep (c159000) (by decide)

private theorem c162000 : Nat.primeCounting' 162000 = 14852 :=
  pairedStep (c159527) (by decide)

private theorem c162496 : Nat.primeCounting' 162496 = 14884 :=
  pairedStep (c162000) (by decide)

private theorem c165000 : Nat.primeCounting' 165000 = 15093 :=
  pairedStep (c162496) (by decide)

private theorem c168000 : Nat.primeCounting' 168000 = 15337 :=
  wheelStep (c165000) (by decide)

private theorem c171000 : Nat.primeCounting' 171000 = 15584 :=
  wheelStep (c168000) (by decide)

private theorem c171536 : Nat.primeCounting' 171536 = 15625 :=
  pairedStep (c171000) (by decide)

private theorem c174000 : Nat.primeCounting' 174000 = 15833 :=
  pairedStep (c171536) (by decide)

private theorem c177000 : Nat.primeCounting' 177000 = 16086 :=
  wheelStep (c174000) (by decide)

private theorem c177601 : Nat.primeCounting' 177601 = 16129 :=
  pairedStep (c177000) (by decide)

private theorem c180000 : Nat.primeCounting' 180000 = 16342 :=
  pairedStep (c177601) (by decide)

private theorem c180505 : Nat.primeCounting' 180505 = 16384 :=
  pairedStep (c180000) (by decide)

private theorem c180511 : Nat.primeCounting' 180511 = 16384 :=
  pairedStep (c180505) (by decide)

private theorem c183000 : Nat.primeCounting' 183000 = 16583 :=
  pairedStep (c180511) (by decide)

private theorem c186000 : Nat.primeCounting' 186000 = 16836 :=
  wheelStep (c183000) (by decide)

private theorem c186759 : Nat.primeCounting' 186759 = 16900 :=
  pairedStep (c186000) (by decide)

private theorem c189000 : Nat.primeCounting' 189000 = 17082 :=
  pairedStep (c186759) (by decide)

private theorem c189925 : Nat.primeCounting' 189925 = 17161 :=
  pairedStep (c189000) (by decide)

private theorem c192000 : Nat.primeCounting' 192000 = 17326 :=
  pairedStep (c189925) (by decide)

private theorem c193095 : Nat.primeCounting' 193095 = 17424 :=
  pairedStep (c192000) (by decide)

private theorem c193113 : Nat.primeCounting' 193113 = 17424 :=
  pairedStep (c193095) (by decide)

private theorem c193114 : Nat.primeCounting' 193114 = 17424 :=
  pairedStep (c193113) (by decide)

private theorem c193117 : Nat.primeCounting' 193117 = 17424 :=
  pairedStep (c193114) (by decide)

private theorem c193119 : Nat.primeCounting' 193119 = 17424 :=
  pairedStep (c193117) (by decide)

private theorem c193121 : Nat.primeCounting' 193121 = 17424 :=
  pairedStep (c193119) (by decide)

private theorem c193126 : Nat.primeCounting' 193126 = 17424 :=
  pairedStep (c193121) (by decide)

private theorem c193132 : Nat.primeCounting' 193132 = 17424 :=
  pairedStep (c193126) (by decide)

private theorem c195000 : Nat.primeCounting' 195000 = 17573 :=
  pairedStep (c193132) (by decide)

private theorem c198000 : Nat.primeCounting' 198000 = 17821 :=
  wheelStep (c195000) (by decide)

private theorem c199676 : Nat.primeCounting' 199676 = 17956 :=
  pairedStep (c198000) (by decide)

private theorem c201000 : Nat.primeCounting' 201000 = 18061 :=
  pairedStep (c199676) (by decide)

private theorem c204000 : Nat.primeCounting' 204000 = 18304 :=
  wheelStep (c201000) (by decide)

private theorem c206305 : Nat.primeCounting' 206305 = 18496 :=
  pairedStep (c204000) (by decide)

private theorem c206311 : Nat.primeCounting' 206311 = 18496 :=
  pairedStep (c206305) (by decide)

private theorem c206320 : Nat.primeCounting' 206320 = 18496 :=
  pairedStep (c206311) (by decide)

private theorem c206323 : Nat.primeCounting' 206323 = 18496 :=
  pairedStep (c206320) (by decide)

private theorem c206326 : Nat.primeCounting' 206326 = 18496 :=
  pairedStep (c206323) (by decide)

private theorem c206331 : Nat.primeCounting' 206331 = 18496 :=
  pairedStep (c206326) (by decide)

private theorem c206337 : Nat.primeCounting' 206337 = 18496 :=
  pairedStep (c206331) (by decide)

private theorem c206341 : Nat.primeCounting' 206341 = 18496 :=
  pairedStep (c206337) (by decide)

private theorem c207000 : Nat.primeCounting' 207000 = 18547 :=
  pairedStep (c206341) (by decide)

private theorem c209574 : Nat.primeCounting' 209574 = 18769 :=
  pairedStep (c207000) (by decide)

private theorem c210000 : Nat.primeCounting' 210000 = 18807 :=
  pairedStep (c209574) (by decide)

private theorem c212983 : Nat.primeCounting' 212983 = 19044 :=
  pairedStep (c210000) (by decide)

private theorem c213000 : Nat.primeCounting' 213000 = 19046 :=
  pairedStep (c212983) (by decide)

private theorem c216000 : Nat.primeCounting' 216000 = 19287 :=
  wheelStep (c213000) (by decide)

private theorem c216490 : Nat.primeCounting' 216490 = 19321 :=
  pairedStep (c216000) (by decide)

private theorem c219000 : Nat.primeCounting' 219000 = 19527 :=
  pairedStep (c216490) (by decide)

private theorem c222000 : Nat.primeCounting' 222000 = 19776 :=
  wheelStep (c219000) (by decide)

private theorem c223267 : Nat.primeCounting' 223267 = 19881 :=
  pairedStep (c222000) (by decide)

private theorem c225000 : Nat.primeCounting' 225000 = 20020 :=
  pairedStep (c223267) (by decide)

private theorem c226783 : Nat.primeCounting' 226783 = 20164 :=
  pairedStep (c225000) (by decide)

private theorem c228000 : Nat.primeCounting' 228000 = 20260 :=
  pairedStep (c226783) (by decide)

private theorem c230125 : Nat.primeCounting' 230125 = 20449 :=
  pairedStep (c228000) (by decide)

private theorem c230137 : Nat.primeCounting' 230137 = 20449 :=
  pairedStep (c230125) (by decide)

private theorem c231000 : Nat.primeCounting' 231000 = 20521 :=
  pairedStep (c230137) (by decide)

private theorem c234000 : Nat.primeCounting' 234000 = 20746 :=
  wheelStep (c231000) (by decide)

private theorem c237000 : Nat.primeCounting' 237000 = 20982 :=
  wheelStep (c234000) (by decide)

private theorem c237615 : Nat.primeCounting' 237615 = 21025 :=
  pairedStep (c237000) (by decide)

private theorem c240000 : Nat.primeCounting' 240000 = 21221 :=
  pairedStep (c237615) (by decide)

private theorem c241182 : Nat.primeCounting' 241182 = 21316 :=
  pairedStep (c240000) (by decide)

private theorem c243000 : Nat.primeCounting' 243000 = 21468 :=
  pairedStep (c241182) (by decide)

private theorem c246000 : Nat.primeCounting' 246000 = 21713 :=
  wheelStep (c243000) (by decide)

private theorem c248301 : Nat.primeCounting' 248301 = 21904 :=
  pairedStep (c246000) (by decide)

private theorem c249000 : Nat.primeCounting' 249000 = 21964 :=
  pairedStep (c248301) (by decide)

private theorem c252000 : Nat.primeCounting' 252000 = 22203 :=
  wheelStep (c249000) (by decide)

private theorem c255000 : Nat.primeCounting' 255000 = 22438 :=
  wheelStep (c252000) (by decide)

private theorem c255711 : Nat.primeCounting' 255711 = 22500 :=
  pairedStep (c255000) (by decide)

private theorem c258000 : Nat.primeCounting' 258000 = 22675 :=
  pairedStep (c255711) (by decide)

private theorem c259549 : Nat.primeCounting' 259549 = 22801 :=
  pairedStep (c258000) (by decide)

private theorem c259551 : Nat.primeCounting' 259551 = 22801 :=
  pairedStep (c259549) (by decide)

private theorem c259556 : Nat.primeCounting' 259556 = 22801 :=
  pairedStep (c259551) (by decide)

private theorem c259558 : Nat.primeCounting' 259558 = 22801 :=
  pairedStep (c259556) (by decide)

private theorem c259561 : Nat.primeCounting' 259561 = 22801 :=
  pairedStep (c259558) (by decide)

private theorem c259573 : Nat.primeCounting' 259573 = 22801 :=
  pairedStep (c259561) (by decide)

private theorem c261000 : Nat.primeCounting' 261000 = 22914 :=
  pairedStep (c259573) (by decide)

private theorem c263441 : Nat.primeCounting' 263441 = 23104 :=
  pairedStep (c261000) (by decide)

private theorem c264000 : Nat.primeCounting' 264000 = 23150 :=
  pairedStep (c263441) (by decide)

private theorem c267000 : Nat.primeCounting' 267000 = 23395 :=
  wheelStep (c264000) (by decide)

private theorem c270000 : Nat.primeCounting' 270000 = 23642 :=
  wheelStep (c267000) (by decide)

private theorem c270849 : Nat.primeCounting' 270849 = 23716 :=
  pairedStep (c270000) (by decide)

private theorem c273000 : Nat.primeCounting' 273000 = 23887 :=
  pairedStep (c270849) (by decide)

private theorem c274849 : Nat.primeCounting' 274849 = 24025 :=
  pairedStep (c273000) (by decide)

private theorem c276000 : Nat.primeCounting' 276000 = 24121 :=
  pairedStep (c274849) (by decide)

private theorem c279000 : Nat.primeCounting' 279000 = 24359 :=
  wheelStep (c276000) (by decide)

private theorem c282000 : Nat.primeCounting' 282000 = 24604 :=
  wheelStep (c279000) (by decide)

private theorem c285000 : Nat.primeCounting' 285000 = 24843 :=
  wheelStep (c282000) (by decide)

private theorem c288000 : Nat.primeCounting' 288000 = 25062 :=
  wheelStep (c285000) (by decide)

private theorem c291000 : Nat.primeCounting' 291000 = 25308 :=
  wheelStep (c288000) (by decide)

private theorem c294000 : Nat.primeCounting' 294000 = 25531 :=
  wheelStep (c291000) (by decide)

private theorem c294820 : Nat.primeCounting' 294820 = 25600 :=
  pairedStep (c294000) (by decide)

private theorem c297000 : Nat.primeCounting' 297000 = 25773 :=
  pairedStep (c294820) (by decide)

private theorem c299019 : Nat.primeCounting' 299019 = 25921 :=
  pairedStep (c297000) (by decide)

private theorem c300000 : Nat.primeCounting' 300000 = 25997 :=
  pairedStep (c299019) (by decide)

private theorem c303000 : Nat.primeCounting' 303000 = 26237 :=
  wheelStep (c300000) (by decide)

private theorem c303070 : Nat.primeCounting' 303070 = 26244 :=
  pairedStep (c303000) (by decide)

private theorem c306000 : Nat.primeCounting' 306000 = 26489 :=
  pairedStep (c303070) (by decide)

private theorem c306951 : Nat.primeCounting' 306951 = 26569 :=
  pairedStep (c306000) (by decide)

private theorem c309000 : Nat.primeCounting' 309000 = 26720 :=
  pairedStep (c306951) (by decide)

private theorem c311245 : Nat.primeCounting' 311245 = 26896 :=
  pairedStep (c309000) (by decide)

private theorem c311249 : Nat.primeCounting' 311249 = 26896 :=
  pairedStep (c311245) (by decide)

private theorem c311261 : Nat.primeCounting' 311261 = 26896 :=
  pairedStep (c311249) (by decide)

private theorem c311273 : Nat.primeCounting' 311273 = 26896 :=
  pairedStep (c311261) (by decide)

private theorem c312000 : Nat.primeCounting' 312000 = 26948 :=
  pairedStep (c311273) (by decide)

private theorem c315000 : Nat.primeCounting' 315000 = 27196 :=
  wheelStep (c312000) (by decide)

private theorem c318000 : Nat.primeCounting' 318000 = 27441 :=
  wheelStep (c315000) (by decide)

private theorem c319397 : Nat.primeCounting' 319397 = 27556 :=
  pairedStep (c318000) (by decide)

private theorem c321000 : Nat.primeCounting' 321000 = 27687 :=
  pairedStep (c319397) (by decide)

private theorem c323569 : Nat.primeCounting' 323569 = 27889 :=
  pairedStep (c321000) (by decide)

private theorem c324000 : Nat.primeCounting' 324000 = 27919 :=
  pairedStep (c323569) (by decide)

private theorem c327000 : Nat.primeCounting' 327000 = 28164 :=
  wheelStep (c324000) (by decide)

private theorem c327699 : Nat.primeCounting' 327699 = 28224 :=
  pairedStep (c327000) (by decide)

private theorem c327701 : Nat.primeCounting' 327701 = 28224 :=
  pairedStep (c327699) (by decide)

private theorem c330000 : Nat.primeCounting' 330000 = 28404 :=
  pairedStep (c327701) (by decide)

private theorem c333000 : Nat.primeCounting' 333000 = 28638 :=
  wheelStep (c330000) (by decide)

private theorem c336000 : Nat.primeCounting' 336000 = 28873 :=
  wheelStep (c333000) (by decide)

private theorem c336327 : Nat.primeCounting' 336327 = 28900 :=
  pairedStep (c336000) (by decide)

private theorem c336331 : Nat.primeCounting' 336331 = 28900 :=
  pairedStep (c336327) (by decide)

private theorem c336351 : Nat.primeCounting' 336351 = 28900 :=
  pairedStep (c336331) (by decide)

private theorem c339000 : Nat.primeCounting' 339000 = 29114 :=
  pairedStep (c336351) (by decide)

private theorem c340726 : Nat.primeCounting' 340726 = 29241 :=
  pairedStep (c339000) (by decide)

private theorem c340737 : Nat.primeCounting' 340737 = 29241 :=
  pairedStep (c340726) (by decide)

private theorem c342000 : Nat.primeCounting' 342000 = 29343 :=
  pairedStep (c340737) (by decide)

private theorem c345000 : Nat.primeCounting' 345000 = 29580 :=
  wheelStep (c342000) (by decide)

private theorem c345033 : Nat.primeCounting' 345033 = 29584 :=
  pairedStep (c345000) (by decide)

private theorem c348000 : Nat.primeCounting' 348000 = 29818 :=
  pairedStep (c345033) (by decide)

private theorem c349406 : Nat.primeCounting' 349406 = 29929 :=
  pairedStep (c348000) (by decide)

private theorem c351000 : Nat.primeCounting' 351000 = 30051 :=
  pairedStep (c349406) (by decide)

private theorem c353809 : Nat.primeCounting' 353809 = 30276 :=
  pairedStep (c351000) (by decide)

private theorem c354000 : Nat.primeCounting' 354000 = 30290 :=
  pairedStep (c353809) (by decide)

private theorem c357000 : Nat.primeCounting' 357000 = 30523 :=
  wheelStep (c354000) (by decide)

private theorem c360000 : Nat.primeCounting' 360000 = 30757 :=
  wheelStep (c357000) (by decide)

private theorem c362961 : Nat.primeCounting' 362961 = 30976 :=
  pairedStep (c360000) (by decide)

private theorem c362968 : Nat.primeCounting' 362968 = 30976 :=
  pairedStep (c362961) (by decide)

private theorem c362969 : Nat.primeCounting' 362969 = 30976 :=
  pairedStep (c362968) (by decide)

private theorem c363000 : Nat.primeCounting' 363000 = 30980 :=
  pairedStep (c362969) (by decide)

private theorem c366000 : Nat.primeCounting' 366000 = 31218 :=
  wheelStep (c363000) (by decide)

private theorem c367285 : Nat.primeCounting' 367285 = 31329 :=
  pairedStep (c366000) (by decide)

private theorem c367298 : Nat.primeCounting' 367298 = 31329 :=
  pairedStep (c367285) (by decide)

private theorem c367303 : Nat.primeCounting' 367303 = 31329 :=
  pairedStep (c367298) (by decide)

private theorem c369000 : Nat.primeCounting' 369000 = 31454 :=
  pairedStep (c367303) (by decide)

private theorem c372000 : Nat.primeCounting' 372000 = 31668 :=
  wheelStep (c369000) (by decide)

private theorem c372225 : Nat.primeCounting' 372225 = 31684 :=
  pairedStep (c372000) (by decide)

private theorem c372241 : Nat.primeCounting' 372241 = 31684 :=
  pairedStep (c372225) (by decide)

private theorem c375000 : Nat.primeCounting' 375000 = 31904 :=
  pairedStep (c372241) (by decide)

private theorem c376691 : Nat.primeCounting' 376691 = 32041 :=
  pairedStep (c375000) (by decide)

private theorem c378000 : Nat.primeCounting' 378000 = 32140 :=
  pairedStep (c376691) (by decide)

private theorem c381000 : Nat.primeCounting' 381000 = 32372 :=
  wheelStep (c378000) (by decide)

private theorem c384000 : Nat.primeCounting' 384000 = 32603 :=
  wheelStep (c381000) (by decide)

private theorem c387000 : Nat.primeCounting' 387000 = 32839 :=
  wheelStep (c384000) (by decide)

private theorem c390000 : Nat.primeCounting' 390000 = 33067 :=
  wheelStep (c387000) (by decide)

private theorem c390712 : Nat.primeCounting' 390712 = 33124 :=
  pairedStep (c390000) (by decide)

private theorem c390721 : Nat.primeCounting' 390721 = 33124 :=
  pairedStep (c390712) (by decide)

private theorem c393000 : Nat.primeCounting' 393000 = 33313 :=
  pairedStep (c390721) (by decide)

private theorem c396000 : Nat.primeCounting' 396000 = 33547 :=
  wheelStep (c393000) (by decide)

private theorem c399000 : Nat.primeCounting' 399000 = 33779 :=
  wheelStep (c396000) (by decide)

private theorem c399947 : Nat.primeCounting' 399947 = 33856 :=
  pairedStep (c399000) (by decide)

private theorem c399951 : Nat.primeCounting' 399951 = 33856 :=
  pairedStep (c399947) (by decide)

private theorem c402000 : Nat.primeCounting' 402000 = 34001 :=
  pairedStep (c399951) (by decide)

private theorem c405000 : Nat.primeCounting' 405000 = 34222 :=
  wheelStep (c402000) (by decide)

private theorem c408000 : Nat.primeCounting' 408000 = 34453 :=
  wheelStep (c405000) (by decide)

private theorem c409830 : Nat.primeCounting' 409830 = 34596 :=
  wheelStep (c408000) (by decide)

private theorem c411000 : Nat.primeCounting' 411000 = 34687 :=
  wheelStep (c409830) (by decide)

private theorem c414000 : Nat.primeCounting' 414000 = 34911 :=
  wheelStep (c411000) (by decide)

private theorem c417000 : Nat.primeCounting' 417000 = 35148 :=
  wheelStep (c414000) (by decide)

private theorem c419438 : Nat.primeCounting' 419438 = 35344 :=
  pairedStep (c417000) (by decide)

private theorem c419441 : Nat.primeCounting' 419441 = 35344 :=
  pairedStep (c419438) (by decide)

private theorem c420000 : Nat.primeCounting' 420000 = 35390 :=
  pairedStep (c419441) (by decide)

private theorem c423000 : Nat.primeCounting' 423000 = 35615 :=
  wheelStep (c420000) (by decide)

private theorem c426000 : Nat.primeCounting' 426000 = 35853 :=
  wheelStep (c423000) (by decide)

private theorem c429000 : Nat.primeCounting' 429000 = 36073 :=
  wheelStep (c426000) (by decide)

private theorem c432000 : Nat.primeCounting' 432000 = 36317 :=
  wheelStep (c429000) (by decide)

private theorem c435000 : Nat.primeCounting' 435000 = 36566 :=
  wheelStep (c432000) (by decide)

private theorem c438000 : Nat.primeCounting' 438000 = 36791 :=
  wheelStep (c435000) (by decide)

private theorem c441000 : Nat.primeCounting' 441000 = 37020 :=
  wheelStep (c438000) (by decide)

private theorem c443847 : Nat.primeCounting' 443847 = 37249 :=
  pairedStep (c441000) (by decide)

private theorem c444000 : Nat.primeCounting' 444000 = 37265 :=
  pairedStep (c443847) (by decide)

private theorem c447000 : Nat.primeCounting' 447000 = 37483 :=
  wheelStep (c444000) (by decide)

private theorem c450000 : Nat.primeCounting' 450000 = 37706 :=
  wheelStep (c447000) (by decide)

private theorem c453000 : Nat.primeCounting' 453000 = 37937 :=
  wheelStep (c450000) (by decide)

private theorem c456000 : Nat.primeCounting' 456000 = 38165 :=
  wheelStep (c453000) (by decide)

private theorem c459000 : Nat.primeCounting' 459000 = 38390 :=
  wheelStep (c456000) (by decide)

private theorem c462000 : Nat.primeCounting' 462000 = 38604 :=
  wheelStep (c459000) (by decide)

private theorem c464687 : Nat.primeCounting' 464687 = 38809 :=
  pairedStep (c462000) (by decide)

private theorem c465000 : Nat.primeCounting' 465000 = 38840 :=
  pairedStep (c464687) (by decide)

private theorem c468000 : Nat.primeCounting' 468000 = 39066 :=
  wheelStep (c465000) (by decide)

private theorem c469755 : Nat.primeCounting' 469755 = 39204 :=
  pairedStep (c468000) (by decide)

private theorem c469757 : Nat.primeCounting' 469757 = 39204 :=
  pairedStep (c469755) (by decide)

private theorem c471000 : Nat.primeCounting' 471000 = 39310 :=
  pairedStep (c469757) (by decide)

private theorem c474000 : Nat.primeCounting' 474000 = 39539 :=
  wheelStep (c471000) (by decide)

private theorem c474781 : Nat.primeCounting' 474781 = 39601 :=
  pairedStep (c474000) (by decide)

private theorem c477000 : Nat.primeCounting' 477000 = 39780 :=
  pairedStep (c474781) (by decide)

private theorem c479921 : Nat.primeCounting' 479921 = 40000 :=
  pairedStep (c477000) (by decide)

private theorem c480000 : Nat.primeCounting' 480000 = 40005 :=
  pairedStep (c479921) (by decide)

private theorem c483000 : Nat.primeCounting' 483000 = 40242 :=
  wheelStep (c480000) (by decide)

private theorem c485266 : Nat.primeCounting' 485266 = 40401 :=
  pairedStep (c483000) (by decide)

private theorem c485299 : Nat.primeCounting' 485299 = 40401 :=
  pairedStep (c485266) (by decide)

private theorem c485305 : Nat.primeCounting' 485305 = 40401 :=
  pairedStep (c485299) (by decide)

private theorem c486000 : Nat.primeCounting' 486000 = 40445 :=
  pairedStep (c485305) (by decide)

private theorem c489000 : Nat.primeCounting' 489000 = 40688 :=
  wheelStep (c486000) (by decide)

private theorem c490510 : Nat.primeCounting' 490510 = 40804 :=
  pairedStep (c489000) (by decide)

private theorem c492000 : Nat.primeCounting' 492000 = 40920 :=
  pairedStep (c490510) (by decide)

private theorem c495000 : Nat.primeCounting' 495000 = 41149 :=
  wheelStep (c492000) (by decide)

private theorem c498000 : Nat.primeCounting' 498000 = 41385 :=
  wheelStep (c495000) (by decide)

private theorem c501000 : Nat.primeCounting' 501000 = 41617 :=
  wheelStep (c498000) (by decide)

private theorem c504000 : Nat.primeCounting' 504000 = 41834 :=
  wheelStep (c501000) (by decide)

private theorem c507000 : Nat.primeCounting' 507000 = 42069 :=
  wheelStep (c504000) (by decide)

private theorem c510000 : Nat.primeCounting' 510000 = 42291 :=
  wheelStep (c507000) (by decide)

private theorem c511876 : Nat.primeCounting' 511876 = 42436 :=
  pairedStep (c510000) (by decide)

private theorem c513000 : Nat.primeCounting' 513000 = 42515 :=
  pairedStep (c511876) (by decide)

private theorem c516000 : Nat.primeCounting' 516000 = 42739 :=
  wheelStep (c513000) (by decide)

private theorem c517281 : Nat.primeCounting' 517281 = 42849 :=
  pairedStep (c516000) (by decide)

private theorem c519000 : Nat.primeCounting' 519000 = 42983 :=
  pairedStep (c517281) (by decide)

private theorem c522000 : Nat.primeCounting' 522000 = 43217 :=
  wheelStep (c519000) (by decide)

private theorem c522630 : Nat.primeCounting' 522630 = 43264 :=
  wheelStep (c522000) (by decide)

private theorem c525000 : Nat.primeCounting' 525000 = 43442 :=
  wheelStep (c522630) (by decide)

private theorem c528000 : Nat.primeCounting' 528000 = 43677 :=
  wheelStep (c525000) (by decide)

private theorem c528049 : Nat.primeCounting' 528049 = 43681 :=
  pairedStep (c528000) (by decide)

private theorem c531000 : Nat.primeCounting' 531000 = 43905 :=
  pairedStep (c528049) (by decide)

private theorem c534000 : Nat.primeCounting' 534000 = 44126 :=
  wheelStep (c531000) (by decide)

private theorem c537000 : Nat.primeCounting' 537000 = 44356 :=
  wheelStep (c534000) (by decide)

private theorem c539239 : Nat.primeCounting' 539239 = 44521 :=
  pairedStep (c537000) (by decide)

private theorem c540000 : Nat.primeCounting' 540000 = 44572 :=
  pairedStep (c539239) (by decide)

private theorem c543000 : Nat.primeCounting' 543000 = 44800 :=
  wheelStep (c540000) (by decide)

private theorem c546000 : Nat.primeCounting' 546000 = 45018 :=
  wheelStep (c543000) (by decide)

private theorem c549000 : Nat.primeCounting' 549000 = 45244 :=
  wheelStep (c546000) (by decide)

private theorem c552000 : Nat.primeCounting' 552000 = 45476 :=
  wheelStep (c549000) (by decide)

private theorem c555000 : Nat.primeCounting' 555000 = 45704 :=
  wheelStep (c552000) (by decide)

private theorem c558000 : Nat.primeCounting' 558000 = 45921 :=
  wheelStep (c555000) (by decide)

private theorem c561000 : Nat.primeCounting' 561000 = 46158 :=
  wheelStep (c558000) (by decide)

private theorem c562108 : Nat.primeCounting' 562108 = 46225 :=
  pairedStep (c561000) (by decide)

private theorem c562117 : Nat.primeCounting' 562117 = 46225 :=
  pairedStep (c562108) (by decide)

private theorem c564000 : Nat.primeCounting' 564000 = 46369 :=
  pairedStep (c562117) (by decide)

private theorem c567000 : Nat.primeCounting' 567000 = 46596 :=
  wheelStep (c564000) (by decide)

private theorem c570000 : Nat.primeCounting' 570000 = 46819 :=
  wheelStep (c567000) (by decide)

private theorem c573000 : Nat.primeCounting' 573000 = 47061 :=
  wheelStep (c570000) (by decide)

private theorem c576000 : Nat.primeCounting' 576000 = 47280 :=
  wheelStep (c573000) (by decide)

private theorem c579000 : Nat.primeCounting' 579000 = 47511 :=
  wheelStep (c576000) (by decide)

private theorem c579211 : Nat.primeCounting' 579211 = 47524 :=
  pairedStep (c579000) (by decide)

private theorem c579233 : Nat.primeCounting' 579233 = 47524 :=
  pairedStep (c579211) (by decide)

private theorem c582000 : Nat.primeCounting' 582000 = 47740 :=
  pairedStep (c579233) (by decide)

private theorem c585000 : Nat.primeCounting' 585000 = 47963 :=
  wheelStep (c582000) (by decide)

private theorem c588000 : Nat.primeCounting' 588000 = 48210 :=
  wheelStep (c585000) (by decide)

private theorem c591000 : Nat.primeCounting' 591000 = 48422 :=
  wheelStep (c588000) (by decide)

private theorem c594000 : Nat.primeCounting' 594000 = 48646 :=
  wheelStep (c591000) (by decide)

private theorem c597000 : Nat.primeCounting' 597000 = 48880 :=
  wheelStep (c594000) (by decide)

private theorem c600000 : Nat.primeCounting' 600000 = 49098 :=
  wheelStep (c597000) (by decide)

private theorem c603000 : Nat.primeCounting' 603000 = 49330 :=
  wheelStep (c600000) (by decide)

private theorem c606000 : Nat.primeCounting' 606000 = 49553 :=
  wheelStep (c603000) (by decide)

private theorem c609000 : Nat.primeCounting' 609000 = 49781 :=
  wheelStep (c606000) (by decide)

private theorem c612000 : Nat.primeCounting' 612000 = 50005 :=
  wheelStep (c609000) (by decide)

private theorem c615000 : Nat.primeCounting' 615000 = 50231 :=
  wheelStep (c612000) (by decide)

private theorem c618000 : Nat.primeCounting' 618000 = 50472 :=
  wheelStep (c615000) (by decide)

private theorem c621000 : Nat.primeCounting' 621000 = 50689 :=
  wheelStep (c618000) (by decide)

private theorem c624000 : Nat.primeCounting' 624000 = 50908 :=
  wheelStep (c621000) (by decide)

private theorem c627000 : Nat.primeCounting' 627000 = 51125 :=
  wheelStep (c624000) (by decide)

private theorem c630000 : Nat.primeCounting' 630000 = 51341 :=
  wheelStep (c627000) (by decide)

private theorem c632486 : Nat.primeCounting' 632486 = 51529 :=
  pairedStep (c630000) (by decide)

private theorem c633000 : Nat.primeCounting' 633000 = 51566 :=
  pairedStep (c632486) (by decide)

private theorem c636000 : Nat.primeCounting' 636000 = 51796 :=
  wheelStep (c633000) (by decide)

private theorem c638686 : Nat.primeCounting' 638686 = 51984 :=
  pairedStep (c636000) (by decide)

private theorem c639000 : Nat.primeCounting' 639000 = 52002 :=
  pairedStep (c638686) (by decide)

private theorem c642000 : Nat.primeCounting' 642000 = 52222 :=
  wheelStep (c639000) (by decide)

private theorem c645000 : Nat.primeCounting' 645000 = 52446 :=
  wheelStep (c642000) (by decide)

private theorem c648000 : Nat.primeCounting' 648000 = 52674 :=
  wheelStep (c645000) (by decide)

private theorem c651000 : Nat.primeCounting' 651000 = 52892 :=
  wheelStep (c648000) (by decide)

private theorem c654000 : Nat.primeCounting' 654000 = 53120 :=
  wheelStep (c651000) (by decide)

private theorem c657000 : Nat.primeCounting' 657000 = 53342 :=
  wheelStep (c654000) (by decide)

private theorem c657273 : Nat.primeCounting' 657273 = 53361 :=
  pairedStep (c657000) (by decide)

private theorem c660000 : Nat.primeCounting' 660000 = 53564 :=
  pairedStep (c657273) (by decide)

private theorem c663000 : Nat.primeCounting' 663000 = 53791 :=
  wheelStep (c660000) (by decide)

private theorem c666000 : Nat.primeCounting' 666000 = 54022 :=
  wheelStep (c663000) (by decide)

private theorem c669000 : Nat.primeCounting' 669000 = 54235 :=
  wheelStep (c666000) (by decide)

private theorem c669756 : Nat.primeCounting' 669756 = 54289 :=
  pairedStep (c669000) (by decide)

private theorem c672000 : Nat.primeCounting' 672000 = 54460 :=
  pairedStep (c669756) (by decide)

private theorem c675000 : Nat.primeCounting' 675000 = 54686 :=
  wheelStep (c672000) (by decide)

private theorem c678000 : Nat.primeCounting' 678000 = 54898 :=
  wheelStep (c675000) (by decide)

private theorem c681000 : Nat.primeCounting' 681000 = 55138 :=
  wheelStep (c678000) (by decide)

private theorem c684000 : Nat.primeCounting' 684000 = 55360 :=
  wheelStep (c681000) (by decide)

private theorem c687000 : Nat.primeCounting' 687000 = 55580 :=
  wheelStep (c684000) (by decide)

private theorem c690000 : Nat.primeCounting' 690000 = 55815 :=
  wheelStep (c687000) (by decide)

private theorem c693000 : Nat.primeCounting' 693000 = 56031 :=
  wheelStep (c690000) (by decide)

private theorem c696000 : Nat.primeCounting' 696000 = 56257 :=
  wheelStep (c693000) (by decide)

private theorem c699000 : Nat.primeCounting' 699000 = 56471 :=
  wheelStep (c696000) (by decide)

private theorem c702000 : Nat.primeCounting' 702000 = 56689 :=
  wheelStep (c699000) (by decide)

private theorem c705000 : Nat.primeCounting' 705000 = 56928 :=
  wheelStep (c702000) (by decide)

private theorem c708000 : Nat.primeCounting' 708000 = 57152 :=
  wheelStep (c705000) (by decide)

private theorem c711000 : Nat.primeCounting' 711000 = 57384 :=
  wheelStep (c708000) (by decide)

private theorem c714000 : Nat.primeCounting' 714000 = 57605 :=
  wheelStep (c711000) (by decide)

private theorem c717000 : Nat.primeCounting' 717000 = 57823 :=
  wheelStep (c714000) (by decide)

private theorem c720000 : Nat.primeCounting' 720000 = 58029 :=
  wheelStep (c717000) (by decide)

private theorem c723000 : Nat.primeCounting' 723000 = 58257 :=
  wheelStep (c720000) (by decide)

private theorem c726000 : Nat.primeCounting' 726000 = 58487 :=
  wheelStep (c723000) (by decide)

private theorem c729000 : Nat.primeCounting' 729000 = 58714 :=
  wheelStep (c726000) (by decide)

private theorem c732000 : Nat.primeCounting' 732000 = 58934 :=
  wheelStep (c729000) (by decide)

private theorem c733581 : Nat.primeCounting' 733581 = 59049 :=
  pairedStep (c732000) (by decide)

private theorem c733585 : Nat.primeCounting' 733585 = 59049 :=
  pairedStep (c733581) (by decide)

private theorem c735000 : Nat.primeCounting' 735000 = 59154 :=
  pairedStep (c733585) (by decide)

private theorem c738000 : Nat.primeCounting' 738000 = 59380 :=
  wheelStep (c735000) (by decide)

private theorem c741000 : Nat.primeCounting' 741000 = 59598 :=
  wheelStep (c738000) (by decide)

private theorem c744000 : Nat.primeCounting' 744000 = 59812 :=
  wheelStep (c741000) (by decide)

private theorem c747000 : Nat.primeCounting' 747000 = 60019 :=
  wheelStep (c744000) (by decide)

private theorem c750000 : Nat.primeCounting' 750000 = 60238 :=
  wheelStep (c747000) (by decide)

private theorem c753000 : Nat.primeCounting' 753000 = 60464 :=
  wheelStep (c750000) (by decide)

private theorem c756000 : Nat.primeCounting' 756000 = 60688 :=
  wheelStep (c753000) (by decide)

private theorem c759000 : Nat.primeCounting' 759000 = 60901 :=
  wheelStep (c756000) (by decide)

private theorem c762000 : Nat.primeCounting' 762000 = 61135 :=
  wheelStep (c759000) (by decide)

private theorem c765000 : Nat.primeCounting' 765000 = 61354 :=
  wheelStep (c762000) (by decide)

private theorem c768000 : Nat.primeCounting' 768000 = 61582 :=
  wheelStep (c765000) (by decide)

private theorem c771000 : Nat.primeCounting' 771000 = 61810 :=
  wheelStep (c768000) (by decide)

private theorem c774000 : Nat.primeCounting' 774000 = 62031 :=
  wheelStep (c771000) (by decide)

private theorem c777000 : Nat.primeCounting' 777000 = 62240 :=
  wheelStep (c774000) (by decide)

private theorem c780000 : Nat.primeCounting' 780000 = 62468 :=
  wheelStep (c777000) (by decide)

private theorem c783000 : Nat.primeCounting' 783000 = 62688 :=
  wheelStep (c780000) (by decide)

private theorem c786000 : Nat.primeCounting' 786000 = 62915 :=
  wheelStep (c783000) (by decide)

private theorem c789000 : Nat.primeCounting' 789000 = 63138 :=
  wheelStep (c786000) (by decide)

private theorem c792000 : Nat.primeCounting' 792000 = 63355 :=
  wheelStep (c789000) (by decide)

private theorem c795000 : Nat.primeCounting' 795000 = 63581 :=
  wheelStep (c792000) (by decide)

private theorem c798000 : Nat.primeCounting' 798000 = 63809 :=
  wheelStep (c795000) (by decide)

private theorem c801000 : Nat.primeCounting' 801000 = 64036 :=
  wheelStep (c798000) (by decide)

private theorem c804000 : Nat.primeCounting' 804000 = 64241 :=
  wheelStep (c801000) (by decide)

private theorem c807000 : Nat.primeCounting' 807000 = 64466 :=
  wheelStep (c804000) (by decide)

private theorem c810000 : Nat.primeCounting' 810000 = 64683 :=
  wheelStep (c807000) (by decide)

private theorem c813000 : Nat.primeCounting' 813000 = 64902 :=
  wheelStep (c810000) (by decide)

private theorem c816000 : Nat.primeCounting' 816000 = 65121 :=
  wheelStep (c813000) (by decide)

private theorem c819000 : Nat.primeCounting' 819000 = 65333 :=
  wheelStep (c816000) (by decide)

private theorem c822000 : Nat.primeCounting' 822000 = 65563 :=
  wheelStep (c819000) (by decide)

private theorem c825000 : Nat.primeCounting' 825000 = 65796 :=
  wheelStep (c822000) (by decide)

private theorem c828000 : Nat.primeCounting' 828000 = 66024 :=
  wheelStep (c825000) (by decide)

private theorem c828386 : Nat.primeCounting' 828386 = 66049 :=
  pairedStep (c828000) (by decide)

private theorem c831000 : Nat.primeCounting' 831000 = 66237 :=
  pairedStep (c828386) (by decide)

private theorem c834000 : Nat.primeCounting' 834000 = 66466 :=
  wheelStep (c831000) (by decide)

private theorem c835462 : Nat.primeCounting' 835462 = 66564 :=
  pairedStep (c834000) (by decide)

private theorem c837000 : Nat.primeCounting' 837000 = 66677 :=
  pairedStep (c835462) (by decide)

private theorem c840000 : Nat.primeCounting' 840000 = 66890 :=
  wheelStep (c837000) (by decide)

private theorem c843000 : Nat.primeCounting' 843000 = 67112 :=
  wheelStep (c840000) (by decide)

private theorem c846000 : Nat.primeCounting' 846000 = 67328 :=
  wheelStep (c843000) (by decide)

private theorem c849000 : Nat.primeCounting' 849000 = 67549 :=
  wheelStep (c846000) (by decide)

private theorem c849754 : Nat.primeCounting' 849754 = 67600 :=
  pairedStep (c849000) (by decide)

private theorem c852000 : Nat.primeCounting' 852000 = 67764 :=
  pairedStep (c849754) (by decide)

private theorem c855000 : Nat.primeCounting' 855000 = 67975 :=
  wheelStep (c852000) (by decide)

private theorem c858000 : Nat.primeCounting' 858000 = 68202 :=
  wheelStep (c855000) (by decide)

private theorem c861000 : Nat.primeCounting' 861000 = 68419 :=
  wheelStep (c858000) (by decide)

private theorem c864000 : Nat.primeCounting' 864000 = 68636 :=
  wheelStep (c861000) (by decide)

private theorem c867000 : Nat.primeCounting' 867000 = 68864 :=
  wheelStep (c864000) (by decide)

private theorem c870000 : Nat.primeCounting' 870000 = 69095 :=
  wheelStep (c867000) (by decide)

private theorem c873000 : Nat.primeCounting' 873000 = 69308 :=
  wheelStep (c870000) (by decide)

private theorem c876000 : Nat.primeCounting' 876000 = 69528 :=
  wheelStep (c873000) (by decide)

private theorem c879000 : Nat.primeCounting' 879000 = 69748 :=
  wheelStep (c876000) (by decide)

private theorem c882000 : Nat.primeCounting' 882000 = 69972 :=
  wheelStep (c879000) (by decide)

private theorem c885000 : Nat.primeCounting' 885000 = 70186 :=
  wheelStep (c882000) (by decide)

private theorem c885512 : Nat.primeCounting' 885512 = 70225 :=
  pairedStep (c885000) (by decide)

private theorem c888000 : Nat.primeCounting' 888000 = 70410 :=
  pairedStep (c885512) (by decide)

private theorem c891000 : Nat.primeCounting' 891000 = 70623 :=
  wheelStep (c888000) (by decide)

private theorem c894000 : Nat.primeCounting' 894000 = 70844 :=
  wheelStep (c891000) (by decide)

private theorem c897000 : Nat.primeCounting' 897000 = 71062 :=
  wheelStep (c894000) (by decide)

private theorem c900000 : Nat.primeCounting' 900000 = 71274 :=
  wheelStep (c897000) (by decide)

private theorem c903000 : Nat.primeCounting' 903000 = 71491 :=
  wheelStep (c900000) (by decide)

private theorem c906000 : Nat.primeCounting' 906000 = 71705 :=
  wheelStep (c903000) (by decide)

private theorem c909000 : Nat.primeCounting' 909000 = 71944 :=
  wheelStep (c906000) (by decide)

private theorem c912000 : Nat.primeCounting' 912000 = 72169 :=
  wheelStep (c909000) (by decide)

private theorem c914889 : Nat.primeCounting' 914889 = 72361 :=
  pairedStep (c912000) (by decide)

private theorem c915000 : Nat.primeCounting' 915000 = 72367 :=
  pairedStep (c914889) (by decide)

private theorem c918000 : Nat.primeCounting' 918000 = 72588 :=
  wheelStep (c915000) (by decide)

private theorem c921000 : Nat.primeCounting' 921000 = 72806 :=
  wheelStep (c918000) (by decide)

private theorem c924000 : Nat.primeCounting' 924000 = 73031 :=
  wheelStep (c921000) (by decide)

private theorem c927000 : Nat.primeCounting' 927000 = 73261 :=
  wheelStep (c924000) (by decide)

private theorem c930000 : Nat.primeCounting' 930000 = 73474 :=
  wheelStep (c927000) (by decide)

private theorem c933000 : Nat.primeCounting' 933000 = 73688 :=
  wheelStep (c930000) (by decide)

private theorem c936000 : Nat.primeCounting' 936000 = 73905 :=
  wheelStep (c933000) (by decide)

private theorem c939000 : Nat.primeCounting' 939000 = 74119 :=
  wheelStep (c936000) (by decide)

private theorem c942000 : Nat.primeCounting' 942000 = 74340 :=
  wheelStep (c939000) (by decide)

private theorem c945000 : Nat.primeCounting' 945000 = 74561 :=
  wheelStep (c942000) (by decide)

private theorem c948000 : Nat.primeCounting' 948000 = 74765 :=
  wheelStep (c945000) (by decide)

private theorem c951000 : Nat.primeCounting' 951000 = 74983 :=
  wheelStep (c948000) (by decide)

private theorem c954000 : Nat.primeCounting' 954000 = 75196 :=
  wheelStep (c951000) (by decide)

private theorem c957000 : Nat.primeCounting' 957000 = 75403 :=
  wheelStep (c954000) (by decide)

private theorem c960000 : Nat.primeCounting' 960000 = 75618 :=
  wheelStep (c957000) (by decide)

private theorem c963000 : Nat.primeCounting' 963000 = 75845 :=
  wheelStep (c960000) (by decide)

private theorem c966000 : Nat.primeCounting' 966000 = 76063 :=
  wheelStep (c963000) (by decide)

private theorem c969000 : Nat.primeCounting' 969000 = 76277 :=
  wheelStep (c966000) (by decide)

private theorem c972000 : Nat.primeCounting' 972000 = 76504 :=
  wheelStep (c969000) (by decide)

private theorem c975000 : Nat.primeCounting' 975000 = 76726 :=
  wheelStep (c972000) (by decide)

private theorem c978000 : Nat.primeCounting' 978000 = 76922 :=
  wheelStep (c975000) (by decide)

private theorem c981000 : Nat.primeCounting' 981000 = 77134 :=
  wheelStep (c978000) (by decide)

private theorem c984000 : Nat.primeCounting' 984000 = 77349 :=
  wheelStep (c981000) (by decide)

private theorem c987000 : Nat.primeCounting' 987000 = 77571 :=
  wheelStep (c984000) (by decide)

private theorem c990000 : Nat.primeCounting' 990000 = 77777 :=
  wheelStep (c987000) (by decide)

private theorem c993000 : Nat.primeCounting' 993000 = 77992 :=
  wheelStep (c990000) (by decide)

private theorem c996000 : Nat.primeCounting' 996000 = 78207 :=
  wheelStep (c993000) (by decide)

private theorem c999000 : Nat.primeCounting' 999000 = 78433 :=
  wheelStep (c996000) (by decide)

private theorem c1002000 : Nat.primeCounting' 1002000 = 78650 :=
  wheelStep (c999000) (by decide)

private theorem c1005000 : Nat.primeCounting' 1005000 = 78866 :=
  wheelStep (c1002000) (by decide)

private theorem c1008000 : Nat.primeCounting' 1008000 = 79097 :=
  wheelStep (c1005000) (by decide)

private theorem c1011000 : Nat.primeCounting' 1011000 = 79317 :=
  wheelStep (c1008000) (by decide)

private theorem c1014000 : Nat.primeCounting' 1014000 = 79537 :=
  wheelStep (c1011000) (by decide)

private theorem c1017000 : Nat.primeCounting' 1017000 = 79754 :=
  wheelStep (c1014000) (by decide)

private theorem c1020000 : Nat.primeCounting' 1020000 = 79970 :=
  wheelStep (c1017000) (by decide)

private theorem c1023000 : Nat.primeCounting' 1023000 = 80195 :=
  wheelStep (c1020000) (by decide)

private theorem c1026000 : Nat.primeCounting' 1026000 = 80413 :=
  wheelStep (c1023000) (by decide)

private theorem c1029000 : Nat.primeCounting' 1029000 = 80627 :=
  wheelStep (c1026000) (by decide)

private theorem c1032000 : Nat.primeCounting' 1032000 = 80835 :=
  wheelStep (c1029000) (by decide)

private theorem c1035000 : Nat.primeCounting' 1035000 = 81060 :=
  wheelStep (c1032000) (by decide)

private theorem c1037333 : Nat.primeCounting' 1037333 = 81225 :=
  pairedStep (c1035000) (by decide)

private theorem c1038000 : Nat.primeCounting' 1038000 = 81269 :=
  pairedStep (c1037333) (by decide)

private theorem c1041000 : Nat.primeCounting' 1041000 = 81480 :=
  wheelStep (c1038000) (by decide)

private theorem c1044000 : Nat.primeCounting' 1044000 = 81697 :=
  wheelStep (c1041000) (by decide)

private theorem c1047000 : Nat.primeCounting' 1047000 = 81911 :=
  wheelStep (c1044000) (by decide)

private theorem c1050000 : Nat.primeCounting' 1050000 = 82134 :=
  wheelStep (c1047000) (by decide)

private theorem c1053000 : Nat.primeCounting' 1053000 = 82336 :=
  wheelStep (c1050000) (by decide)

private theorem c1056000 : Nat.primeCounting' 1056000 = 82546 :=
  wheelStep (c1053000) (by decide)

private theorem c1059000 : Nat.primeCounting' 1059000 = 82761 :=
  wheelStep (c1056000) (by decide)

private theorem c1062000 : Nat.primeCounting' 1062000 = 82974 :=
  wheelStep (c1059000) (by decide)

private theorem c1065000 : Nat.primeCounting' 1065000 = 83186 :=
  wheelStep (c1062000) (by decide)

private theorem c1068000 : Nat.primeCounting' 1068000 = 83399 :=
  wheelStep (c1065000) (by decide)

private theorem c1071000 : Nat.primeCounting' 1071000 = 83622 :=
  wheelStep (c1068000) (by decide)

private theorem c1074000 : Nat.primeCounting' 1074000 = 83830 :=
  wheelStep (c1071000) (by decide)

private theorem c1077000 : Nat.primeCounting' 1077000 = 84058 :=
  wheelStep (c1074000) (by decide)

private theorem c1080000 : Nat.primeCounting' 1080000 = 84270 :=
  wheelStep (c1077000) (by decide)

private theorem c1083000 : Nat.primeCounting' 1083000 = 84491 :=
  wheelStep (c1080000) (by decide)

private theorem c1086000 : Nat.primeCounting' 1086000 = 84701 :=
  wheelStep (c1083000) (by decide)

private theorem c1089000 : Nat.primeCounting' 1089000 = 84920 :=
  wheelStep (c1086000) (by decide)

private theorem c1092000 : Nat.primeCounting' 1092000 = 85129 :=
  wheelStep (c1089000) (by decide)

private theorem c1095000 : Nat.primeCounting' 1095000 = 85365 :=
  wheelStep (c1092000) (by decide)

private theorem c1098000 : Nat.primeCounting' 1098000 = 85577 :=
  wheelStep (c1095000) (by decide)

private theorem c1101000 : Nat.primeCounting' 1101000 = 85787 :=
  wheelStep (c1098000) (by decide)

private theorem c1104000 : Nat.primeCounting' 1104000 = 86004 :=
  wheelStep (c1101000) (by decide)

private theorem c1107000 : Nat.primeCounting' 1107000 = 86232 :=
  wheelStep (c1104000) (by decide)

private theorem c1110000 : Nat.primeCounting' 1110000 = 86450 :=
  wheelStep (c1107000) (by decide)

private theorem c1113000 : Nat.primeCounting' 1113000 = 86681 :=
  wheelStep (c1110000) (by decide)

private theorem c1116000 : Nat.primeCounting' 1116000 = 86895 :=
  wheelStep (c1113000) (by decide)

private theorem c1119000 : Nat.primeCounting' 1119000 = 87108 :=
  wheelStep (c1116000) (by decide)

private theorem c1122000 : Nat.primeCounting' 1122000 = 87313 :=
  wheelStep (c1119000) (by decide)

private theorem c1125000 : Nat.primeCounting' 1125000 = 87519 :=
  wheelStep (c1122000) (by decide)

private theorem c1128000 : Nat.primeCounting' 1128000 = 87735 :=
  wheelStep (c1125000) (by decide)

private theorem c1131000 : Nat.primeCounting' 1131000 = 87954 :=
  wheelStep (c1128000) (by decide)

private theorem c1134000 : Nat.primeCounting' 1134000 = 88178 :=
  wheelStep (c1131000) (by decide)

private theorem c1137000 : Nat.primeCounting' 1137000 = 88397 :=
  wheelStep (c1134000) (by decide)

private theorem c1140000 : Nat.primeCounting' 1140000 = 88602 :=
  wheelStep (c1137000) (by decide)

private theorem c1143000 : Nat.primeCounting' 1143000 = 88812 :=
  wheelStep (c1140000) (by decide)

private theorem c1146000 : Nat.primeCounting' 1146000 = 89020 :=
  wheelStep (c1143000) (by decide)

private theorem c1149000 : Nat.primeCounting' 1149000 = 89230 :=
  wheelStep (c1146000) (by decide)

private theorem c1152000 : Nat.primeCounting' 1152000 = 89454 :=
  wheelStep (c1149000) (by decide)

private theorem c1155000 : Nat.primeCounting' 1155000 = 89661 :=
  wheelStep (c1152000) (by decide)

private theorem c1158000 : Nat.primeCounting' 1158000 = 89887 :=
  wheelStep (c1155000) (by decide)

private theorem c1161000 : Nat.primeCounting' 1161000 = 90100 :=
  wheelStep (c1158000) (by decide)

private theorem c1164000 : Nat.primeCounting' 1164000 = 90343 :=
  wheelStep (c1161000) (by decide)

private theorem c1167000 : Nat.primeCounting' 1167000 = 90554 :=
  wheelStep (c1164000) (by decide)

private theorem c1167697 : Nat.primeCounting' 1167697 = 90601 :=
  pairedStep (c1167000) (by decide)

private theorem c1170000 : Nat.primeCounting' 1170000 = 90764 :=
  pairedStep (c1167697) (by decide)

private theorem c1173000 : Nat.primeCounting' 1173000 = 90981 :=
  wheelStep (c1170000) (by decide)

private theorem c1176000 : Nat.primeCounting' 1176000 = 91193 :=
  wheelStep (c1173000) (by decide)

private theorem c1179000 : Nat.primeCounting' 1179000 = 91417 :=
  wheelStep (c1176000) (by decide)

private theorem c1182000 : Nat.primeCounting' 1182000 = 91642 :=
  wheelStep (c1179000) (by decide)

private theorem c1185000 : Nat.primeCounting' 1185000 = 91863 :=
  wheelStep (c1182000) (by decide)

private theorem c1188000 : Nat.primeCounting' 1188000 = 92079 :=
  wheelStep (c1185000) (by decide)

private theorem c1191000 : Nat.primeCounting' 1191000 = 92293 :=
  wheelStep (c1188000) (by decide)

private theorem c1194000 : Nat.primeCounting' 1194000 = 92516 :=
  wheelStep (c1191000) (by decide)

private theorem c1197000 : Nat.primeCounting' 1197000 = 92720 :=
  wheelStep (c1194000) (by decide)

private theorem c1200000 : Nat.primeCounting' 1200000 = 92938 :=
  wheelStep (c1197000) (by decide)

private theorem c1203000 : Nat.primeCounting' 1203000 = 93144 :=
  wheelStep (c1200000) (by decide)

private theorem c1206000 : Nat.primeCounting' 1206000 = 93343 :=
  wheelStep (c1203000) (by decide)

private theorem c1209000 : Nat.primeCounting' 1209000 = 93542 :=
  wheelStep (c1206000) (by decide)

private theorem c1212000 : Nat.primeCounting' 1212000 = 93765 :=
  wheelStep (c1209000) (by decide)

private theorem c1215000 : Nat.primeCounting' 1215000 = 93992 :=
  wheelStep (c1212000) (by decide)

private theorem c1218000 : Nat.primeCounting' 1218000 = 94211 :=
  wheelStep (c1215000) (by decide)

private theorem c1218589 : Nat.primeCounting' 1218589 = 94249 :=
  pairedStep (c1218000) (by decide)

private theorem c1221000 : Nat.primeCounting' 1221000 = 94418 :=
  pairedStep (c1218589) (by decide)

private theorem c1224000 : Nat.primeCounting' 1224000 = 94624 :=
  wheelStep (c1221000) (by decide)

private theorem c1227000 : Nat.primeCounting' 1227000 = 94845 :=
  wheelStep (c1224000) (by decide)

private theorem c1230000 : Nat.primeCounting' 1230000 = 95051 :=
  wheelStep (c1227000) (by decide)

private theorem c1233000 : Nat.primeCounting' 1233000 = 95262 :=
  wheelStep (c1230000) (by decide)

private theorem c1236000 : Nat.primeCounting' 1236000 = 95461 :=
  wheelStep (c1233000) (by decide)

private theorem c1239000 : Nat.primeCounting' 1239000 = 95671 :=
  wheelStep (c1236000) (by decide)

private theorem c1242000 : Nat.primeCounting' 1242000 = 95886 :=
  wheelStep (c1239000) (by decide)

private theorem c1245000 : Nat.primeCounting' 1245000 = 96101 :=
  wheelStep (c1242000) (by decide)

private theorem c1248000 : Nat.primeCounting' 1248000 = 96316 :=
  wheelStep (c1245000) (by decide)

private theorem c1251000 : Nat.primeCounting' 1251000 = 96539 :=
  wheelStep (c1248000) (by decide)

private theorem c1254000 : Nat.primeCounting' 1254000 = 96734 :=
  wheelStep (c1251000) (by decide)

private theorem c1257000 : Nat.primeCounting' 1257000 = 96958 :=
  wheelStep (c1254000) (by decide)

private theorem c1260000 : Nat.primeCounting' 1260000 = 97182 :=
  wheelStep (c1257000) (by decide)

private theorem c1263000 : Nat.primeCounting' 1263000 = 97393 :=
  wheelStep (c1260000) (by decide)

private theorem c1266000 : Nat.primeCounting' 1266000 = 97614 :=
  wheelStep (c1263000) (by decide)

private theorem c1269000 : Nat.primeCounting' 1269000 = 97830 :=
  wheelStep (c1266000) (by decide)

private theorem c1272000 : Nat.primeCounting' 1272000 = 98052 :=
  wheelStep (c1269000) (by decide)

private theorem c1275000 : Nat.primeCounting' 1275000 = 98257 :=
  wheelStep (c1272000) (by decide)

private theorem c1278000 : Nat.primeCounting' 1278000 = 98463 :=
  wheelStep (c1275000) (by decide)

private theorem c1281000 : Nat.primeCounting' 1281000 = 98674 :=
  wheelStep (c1278000) (by decide)

private theorem c1284000 : Nat.primeCounting' 1284000 = 98892 :=
  wheelStep (c1281000) (by decide)

private theorem c1287000 : Nat.primeCounting' 1287000 = 99109 :=
  wheelStep (c1284000) (by decide)

private theorem c1290000 : Nat.primeCounting' 1290000 = 99332 :=
  wheelStep (c1287000) (by decide)

private theorem c1293000 : Nat.primeCounting' 1293000 = 99535 :=
  wheelStep (c1290000) (by decide)

private theorem c1296000 : Nat.primeCounting' 1296000 = 99740 :=
  wheelStep (c1293000) (by decide)

private theorem c1299000 : Nat.primeCounting' 1299000 = 99948 :=
  wheelStep (c1296000) (by decide)

private theorem c1302000 : Nat.primeCounting' 1302000 = 100166 :=
  wheelStep (c1299000) (by decide)

private theorem c1305000 : Nat.primeCounting' 1305000 = 100380 :=
  wheelStep (c1302000) (by decide)

private theorem c1308000 : Nat.primeCounting' 1308000 = 100586 :=
  wheelStep (c1305000) (by decide)

private theorem c1311000 : Nat.primeCounting' 1311000 = 100804 :=
  wheelStep (c1308000) (by decide)

private theorem c1314000 : Nat.primeCounting' 1314000 = 101013 :=
  wheelStep (c1311000) (by decide)

private theorem c1317000 : Nat.primeCounting' 1317000 = 101221 :=
  wheelStep (c1314000) (by decide)

private theorem c1320000 : Nat.primeCounting' 1320000 = 101433 :=
  wheelStep (c1317000) (by decide)

private theorem c1323000 : Nat.primeCounting' 1323000 = 101662 :=
  wheelStep (c1320000) (by decide)

private theorem c1326000 : Nat.primeCounting' 1326000 = 101867 :=
  wheelStep (c1323000) (by decide)

private theorem c1329000 : Nat.primeCounting' 1329000 = 102080 :=
  wheelStep (c1326000) (by decide)

private theorem c1332000 : Nat.primeCounting' 1332000 = 102287 :=
  wheelStep (c1329000) (by decide)

private theorem c1335000 : Nat.primeCounting' 1335000 = 102493 :=
  wheelStep (c1332000) (by decide)

private theorem c1338000 : Nat.primeCounting' 1338000 = 102709 :=
  wheelStep (c1335000) (by decide)

private theorem c1341000 : Nat.primeCounting' 1341000 = 102927 :=
  wheelStep (c1338000) (by decide)

private theorem c1342540 : Nat.primeCounting' 1342540 = 103041 :=
  pairedStep (c1341000) (by decide)

private theorem c1344000 : Nat.primeCounting' 1344000 = 103147 :=
  pairedStep (c1342540) (by decide)

private theorem c1347000 : Nat.primeCounting' 1347000 = 103349 :=
  wheelStep (c1344000) (by decide)

private theorem c1350000 : Nat.primeCounting' 1350000 = 103544 :=
  wheelStep (c1347000) (by decide)

private theorem c1353000 : Nat.primeCounting' 1353000 = 103765 :=
  wheelStep (c1350000) (by decide)

private theorem c1356000 : Nat.primeCounting' 1356000 = 103981 :=
  wheelStep (c1353000) (by decide)

private theorem c1359000 : Nat.primeCounting' 1359000 = 104193 :=
  wheelStep (c1356000) (by decide)

private theorem c1362000 : Nat.primeCounting' 1362000 = 104402 :=
  wheelStep (c1359000) (by decide)

private theorem c1365000 : Nat.primeCounting' 1365000 = 104613 :=
  wheelStep (c1362000) (by decide)

private theorem c1368000 : Nat.primeCounting' 1368000 = 104824 :=
  wheelStep (c1365000) (by decide)

private theorem c1371000 : Nat.primeCounting' 1371000 = 105040 :=
  wheelStep (c1368000) (by decide)

private theorem c1374000 : Nat.primeCounting' 1374000 = 105242 :=
  wheelStep (c1371000) (by decide)

private theorem c1377000 : Nat.primeCounting' 1377000 = 105459 :=
  wheelStep (c1374000) (by decide)

private theorem c1380000 : Nat.primeCounting' 1380000 = 105690 :=
  wheelStep (c1377000) (by decide)

private theorem c1383000 : Nat.primeCounting' 1383000 = 105897 :=
  wheelStep (c1380000) (by decide)

private theorem c1386000 : Nat.primeCounting' 1386000 = 106109 :=
  wheelStep (c1383000) (by decide)

private theorem c1388385 : Nat.primeCounting' 1388385 = 106276 :=
  pairedStep (c1386000) (by decide)

private theorem c1388392 : Nat.primeCounting' 1388392 = 106276 :=
  pairedStep (c1388385) (by decide)

private theorem c1389000 : Nat.primeCounting' 1389000 = 106313 :=
  pairedStep (c1388392) (by decide)

private theorem c1392000 : Nat.primeCounting' 1392000 = 106527 :=
  wheelStep (c1389000) (by decide)

private theorem c1395000 : Nat.primeCounting' 1395000 = 106737 :=
  wheelStep (c1392000) (by decide)

private theorem c1398000 : Nat.primeCounting' 1398000 = 106964 :=
  wheelStep (c1395000) (by decide)

private theorem c1401000 : Nat.primeCounting' 1401000 = 107191 :=
  wheelStep (c1398000) (by decide)

private theorem c1404000 : Nat.primeCounting' 1404000 = 107397 :=
  wheelStep (c1401000) (by decide)

private theorem c1407000 : Nat.primeCounting' 1407000 = 107591 :=
  wheelStep (c1404000) (by decide)

private theorem c1410000 : Nat.primeCounting' 1410000 = 107805 :=
  wheelStep (c1407000) (by decide)

private theorem c1413000 : Nat.primeCounting' 1413000 = 108029 :=
  wheelStep (c1410000) (by decide)

private theorem c1416000 : Nat.primeCounting' 1416000 = 108215 :=
  wheelStep (c1413000) (by decide)

private theorem c1419000 : Nat.primeCounting' 1419000 = 108415 :=
  wheelStep (c1416000) (by decide)

private theorem c1422000 : Nat.primeCounting' 1422000 = 108627 :=
  wheelStep (c1419000) (by decide)

private theorem c1425000 : Nat.primeCounting' 1425000 = 108843 :=
  wheelStep (c1422000) (by decide)

private theorem c1428000 : Nat.primeCounting' 1428000 = 109065 :=
  wheelStep (c1425000) (by decide)

private theorem c1431000 : Nat.primeCounting' 1431000 = 109271 :=
  wheelStep (c1428000) (by decide)

private theorem c1434000 : Nat.primeCounting' 1434000 = 109493 :=
  wheelStep (c1431000) (by decide)

private theorem c1437000 : Nat.primeCounting' 1437000 = 109711 :=
  wheelStep (c1434000) (by decide)

private theorem c1440000 : Nat.primeCounting' 1440000 = 109928 :=
  wheelStep (c1437000) (by decide)

private theorem c1443000 : Nat.primeCounting' 1443000 = 110136 :=
  wheelStep (c1440000) (by decide)

private theorem c1446000 : Nat.primeCounting' 1446000 = 110345 :=
  wheelStep (c1443000) (by decide)

private theorem c1449000 : Nat.primeCounting' 1449000 = 110556 :=
  wheelStep (c1446000) (by decide)

private theorem c1452000 : Nat.primeCounting' 1452000 = 110769 :=
  wheelStep (c1449000) (by decide)

private theorem c1455000 : Nat.primeCounting' 1455000 = 110988 :=
  wheelStep (c1452000) (by decide)

private theorem c1458000 : Nat.primeCounting' 1458000 = 111200 :=
  wheelStep (c1455000) (by decide)

private theorem c1461000 : Nat.primeCounting' 1461000 = 111405 :=
  wheelStep (c1458000) (by decide)

private theorem c1464000 : Nat.primeCounting' 1464000 = 111627 :=
  wheelStep (c1461000) (by decide)

private theorem c1467000 : Nat.primeCounting' 1467000 = 111844 :=
  wheelStep (c1464000) (by decide)

private theorem c1470000 : Nat.primeCounting' 1470000 = 112047 :=
  wheelStep (c1467000) (by decide)

private theorem c1473000 : Nat.primeCounting' 1473000 = 112254 :=
  wheelStep (c1470000) (by decide)

private theorem c1476000 : Nat.primeCounting' 1476000 = 112448 :=
  wheelStep (c1473000) (by decide)

private theorem c1479000 : Nat.primeCounting' 1479000 = 112674 :=
  wheelStep (c1476000) (by decide)

private theorem c1482000 : Nat.primeCounting' 1482000 = 112891 :=
  wheelStep (c1479000) (by decide)

private theorem c1485000 : Nat.primeCounting' 1485000 = 113104 :=
  wheelStep (c1482000) (by decide)

private theorem c1488000 : Nat.primeCounting' 1488000 = 113310 :=
  wheelStep (c1485000) (by decide)

private theorem c1491000 : Nat.primeCounting' 1491000 = 113533 :=
  wheelStep (c1488000) (by decide)

private theorem c1494000 : Nat.primeCounting' 1494000 = 113750 :=
  wheelStep (c1491000) (by decide)

private theorem c1497000 : Nat.primeCounting' 1497000 = 113961 :=
  wheelStep (c1494000) (by decide)

private theorem c1500000 : Nat.primeCounting' 1500000 = 114155 :=
  wheelStep (c1497000) (by decide)

private theorem c1503000 : Nat.primeCounting' 1503000 = 114375 :=
  wheelStep (c1500000) (by decide)

private theorem c1506000 : Nat.primeCounting' 1506000 = 114604 :=
  wheelStep (c1503000) (by decide)

private theorem c1509000 : Nat.primeCounting' 1509000 = 114821 :=
  wheelStep (c1506000) (by decide)

private theorem c1512000 : Nat.primeCounting' 1512000 = 115034 :=
  wheelStep (c1509000) (by decide)

private theorem c1515000 : Nat.primeCounting' 1515000 = 115246 :=
  wheelStep (c1512000) (by decide)

private theorem c1518000 : Nat.primeCounting' 1518000 = 115453 :=
  wheelStep (c1515000) (by decide)

private theorem c1521000 : Nat.primeCounting' 1521000 = 115656 :=
  wheelStep (c1518000) (by decide)

private theorem c1524000 : Nat.primeCounting' 1524000 = 115860 :=
  wheelStep (c1521000) (by decide)

private theorem c1527000 : Nat.primeCounting' 1527000 = 116066 :=
  wheelStep (c1524000) (by decide)

private theorem c1530000 : Nat.primeCounting' 1530000 = 116279 :=
  wheelStep (c1527000) (by decide)

private theorem c1533000 : Nat.primeCounting' 1533000 = 116471 :=
  wheelStep (c1530000) (by decide)

private theorem c1536000 : Nat.primeCounting' 1536000 = 116684 :=
  wheelStep (c1533000) (by decide)

private theorem c1539000 : Nat.primeCounting' 1539000 = 116898 :=
  wheelStep (c1536000) (by decide)

private theorem c1542000 : Nat.primeCounting' 1542000 = 117108 :=
  wheelStep (c1539000) (by decide)

private theorem c1545000 : Nat.primeCounting' 1545000 = 117296 :=
  wheelStep (c1542000) (by decide)

private theorem c1548000 : Nat.primeCounting' 1548000 = 117523 :=
  wheelStep (c1545000) (by decide)

private theorem c1551000 : Nat.primeCounting' 1551000 = 117735 :=
  wheelStep (c1548000) (by decide)

private theorem c1554000 : Nat.primeCounting' 1554000 = 117943 :=
  wheelStep (c1551000) (by decide)

private theorem c1557000 : Nat.primeCounting' 1557000 = 118156 :=
  wheelStep (c1554000) (by decide)

private theorem c1560000 : Nat.primeCounting' 1560000 = 118376 :=
  wheelStep (c1557000) (by decide)

private theorem c1563000 : Nat.primeCounting' 1563000 = 118563 :=
  wheelStep (c1560000) (by decide)

private theorem c1566000 : Nat.primeCounting' 1566000 = 118789 :=
  wheelStep (c1563000) (by decide)

private theorem c1569000 : Nat.primeCounting' 1569000 = 118987 :=
  wheelStep (c1566000) (by decide)

private theorem c1572000 : Nat.primeCounting' 1572000 = 119203 :=
  wheelStep (c1569000) (by decide)

private theorem c1575000 : Nat.primeCounting' 1575000 = 119414 :=
  wheelStep (c1572000) (by decide)

private theorem c1578000 : Nat.primeCounting' 1578000 = 119625 :=
  wheelStep (c1575000) (by decide)

private theorem c1581000 : Nat.primeCounting' 1581000 = 119829 :=
  wheelStep (c1578000) (by decide)

private theorem c1584000 : Nat.primeCounting' 1584000 = 120032 :=
  wheelStep (c1581000) (by decide)

private theorem c1587000 : Nat.primeCounting' 1587000 = 120237 :=
  wheelStep (c1584000) (by decide)

private theorem c1590000 : Nat.primeCounting' 1590000 = 120451 :=
  wheelStep (c1587000) (by decide)

private theorem c1593000 : Nat.primeCounting' 1593000 = 120645 :=
  wheelStep (c1590000) (by decide)

private theorem c1596000 : Nat.primeCounting' 1596000 = 120861 :=
  wheelStep (c1593000) (by decide)

private theorem c1599000 : Nat.primeCounting' 1599000 = 121067 :=
  wheelStep (c1596000) (by decide)

private theorem c1602000 : Nat.primeCounting' 1602000 = 121276 :=
  wheelStep (c1599000) (by decide)

private theorem c1605000 : Nat.primeCounting' 1605000 = 121504 :=
  wheelStep (c1602000) (by decide)

private theorem c1608000 : Nat.primeCounting' 1608000 = 121715 :=
  wheelStep (c1605000) (by decide)

private theorem c1611000 : Nat.primeCounting' 1611000 = 121923 :=
  wheelStep (c1608000) (by decide)

private theorem c1614000 : Nat.primeCounting' 1614000 = 122115 :=
  wheelStep (c1611000) (by decide)

private theorem c1617000 : Nat.primeCounting' 1617000 = 122330 :=
  wheelStep (c1614000) (by decide)

private theorem c1620000 : Nat.primeCounting' 1620000 = 122540 :=
  wheelStep (c1617000) (by decide)

private theorem c1623000 : Nat.primeCounting' 1623000 = 122750 :=
  wheelStep (c1620000) (by decide)

private theorem c1626000 : Nat.primeCounting' 1626000 = 122959 :=
  wheelStep (c1623000) (by decide)

private theorem c1629000 : Nat.primeCounting' 1629000 = 123181 :=
  wheelStep (c1626000) (by decide)

private theorem c1632000 : Nat.primeCounting' 1632000 = 123388 :=
  wheelStep (c1629000) (by decide)

private theorem c1635000 : Nat.primeCounting' 1635000 = 123615 :=
  wheelStep (c1632000) (by decide)

private theorem c1638000 : Nat.primeCounting' 1638000 = 123815 :=
  wheelStep (c1635000) (by decide)

private theorem c1641000 : Nat.primeCounting' 1641000 = 124010 :=
  wheelStep (c1638000) (by decide)

private theorem c1644000 : Nat.primeCounting' 1644000 = 124220 :=
  wheelStep (c1641000) (by decide)

private theorem c1647000 : Nat.primeCounting' 1647000 = 124433 :=
  wheelStep (c1644000) (by decide)

private theorem c1650000 : Nat.primeCounting' 1650000 = 124634 :=
  wheelStep (c1647000) (by decide)

private theorem c1653000 : Nat.primeCounting' 1653000 = 124846 :=
  wheelStep (c1650000) (by decide)

private theorem c1656000 : Nat.primeCounting' 1656000 = 125065 :=
  wheelStep (c1653000) (by decide)

private theorem c1659000 : Nat.primeCounting' 1659000 = 125270 :=
  wheelStep (c1656000) (by decide)

private theorem c1662000 : Nat.primeCounting' 1662000 = 125469 :=
  wheelStep (c1659000) (by decide)

private theorem c1665000 : Nat.primeCounting' 1665000 = 125670 :=
  wheelStep (c1662000) (by decide)

private theorem c1668000 : Nat.primeCounting' 1668000 = 125903 :=
  wheelStep (c1665000) (by decide)

private theorem c1671000 : Nat.primeCounting' 1671000 = 126119 :=
  wheelStep (c1668000) (by decide)

private theorem c1674000 : Nat.primeCounting' 1674000 = 126320 :=
  wheelStep (c1671000) (by decide)

private theorem c1677000 : Nat.primeCounting' 1677000 = 126534 :=
  wheelStep (c1674000) (by decide)

private theorem c1680000 : Nat.primeCounting' 1680000 = 126753 :=
  wheelStep (c1677000) (by decide)

private theorem c1683000 : Nat.primeCounting' 1683000 = 126958 :=
  wheelStep (c1680000) (by decide)

private theorem c1686000 : Nat.primeCounting' 1686000 = 127162 :=
  wheelStep (c1683000) (by decide)

private theorem c1689000 : Nat.primeCounting' 1689000 = 127368 :=
  wheelStep (c1686000) (by decide)

private theorem c1692000 : Nat.primeCounting' 1692000 = 127570 :=
  wheelStep (c1689000) (by decide)

private theorem c1695000 : Nat.primeCounting' 1695000 = 127780 :=
  wheelStep (c1692000) (by decide)

private theorem c1698000 : Nat.primeCounting' 1698000 = 127991 :=
  wheelStep (c1695000) (by decide)

private theorem c1701000 : Nat.primeCounting' 1701000 = 128209 :=
  wheelStep (c1698000) (by decide)

private theorem c1704000 : Nat.primeCounting' 1704000 = 128418 :=
  wheelStep (c1701000) (by decide)

private theorem c1707000 : Nat.primeCounting' 1707000 = 128626 :=
  wheelStep (c1704000) (by decide)

private theorem c1710000 : Nat.primeCounting' 1710000 = 128837 :=
  wheelStep (c1707000) (by decide)

private theorem c1713000 : Nat.primeCounting' 1713000 = 129043 :=
  wheelStep (c1710000) (by decide)

private theorem c1716000 : Nat.primeCounting' 1716000 = 129246 :=
  wheelStep (c1713000) (by decide)

private theorem c1719000 : Nat.primeCounting' 1719000 = 129458 :=
  wheelStep (c1716000) (by decide)

private theorem c1722000 : Nat.primeCounting' 1722000 = 129663 :=
  wheelStep (c1719000) (by decide)

private theorem c1725000 : Nat.primeCounting' 1725000 = 129862 :=
  wheelStep (c1722000) (by decide)

private theorem c1728000 : Nat.primeCounting' 1728000 = 130079 :=
  wheelStep (c1725000) (by decide)

private theorem c1731000 : Nat.primeCounting' 1731000 = 130279 :=
  wheelStep (c1728000) (by decide)

private theorem c1734000 : Nat.primeCounting' 1734000 = 130483 :=
  wheelStep (c1731000) (by decide)

private theorem c1737000 : Nat.primeCounting' 1737000 = 130688 :=
  wheelStep (c1734000) (by decide)

private theorem c1740000 : Nat.primeCounting' 1740000 = 130902 :=
  wheelStep (c1737000) (by decide)

private theorem c1743000 : Nat.primeCounting' 1743000 = 131104 :=
  wheelStep (c1740000) (by decide)

private theorem c1746000 : Nat.primeCounting' 1746000 = 131309 :=
  wheelStep (c1743000) (by decide)

private theorem c1749000 : Nat.primeCounting' 1749000 = 131527 :=
  wheelStep (c1746000) (by decide)

private theorem c1752000 : Nat.primeCounting' 1752000 = 131749 :=
  wheelStep (c1749000) (by decide)

private theorem c1755000 : Nat.primeCounting' 1755000 = 131965 :=
  wheelStep (c1752000) (by decide)

private theorem c1758000 : Nat.primeCounting' 1758000 = 132166 :=
  wheelStep (c1755000) (by decide)

private theorem c1761000 : Nat.primeCounting' 1761000 = 132356 :=
  wheelStep (c1758000) (by decide)

private theorem c1764000 : Nat.primeCounting' 1764000 = 132552 :=
  wheelStep (c1761000) (by decide)

private theorem c1767000 : Nat.primeCounting' 1767000 = 132757 :=
  wheelStep (c1764000) (by decide)

private theorem c1770000 : Nat.primeCounting' 1770000 = 132971 :=
  wheelStep (c1767000) (by decide)

private theorem c1773000 : Nat.primeCounting' 1773000 = 133173 :=
  wheelStep (c1770000) (by decide)

private theorem c1776000 : Nat.primeCounting' 1776000 = 133391 :=
  wheelStep (c1773000) (by decide)

private theorem c1779000 : Nat.primeCounting' 1779000 = 133605 :=
  wheelStep (c1776000) (by decide)

private theorem c1782000 : Nat.primeCounting' 1782000 = 133817 :=
  wheelStep (c1779000) (by decide)

private theorem c1785000 : Nat.primeCounting' 1785000 = 134026 :=
  wheelStep (c1782000) (by decide)

private theorem c1788000 : Nat.primeCounting' 1788000 = 134231 :=
  wheelStep (c1785000) (by decide)

private theorem c1791000 : Nat.primeCounting' 1791000 = 134433 :=
  wheelStep (c1788000) (by decide)

private theorem c1794000 : Nat.primeCounting' 1794000 = 134646 :=
  wheelStep (c1791000) (by decide)

private theorem c1797000 : Nat.primeCounting' 1797000 = 134855 :=
  wheelStep (c1794000) (by decide)

private theorem c1800000 : Nat.primeCounting' 1800000 = 135072 :=
  wheelStep (c1797000) (by decide)

private theorem c1803000 : Nat.primeCounting' 1803000 = 135271 :=
  wheelStep (c1800000) (by decide)

private theorem c1806000 : Nat.primeCounting' 1806000 = 135482 :=
  wheelStep (c1803000) (by decide)

private theorem c1809000 : Nat.primeCounting' 1809000 = 135698 :=
  wheelStep (c1806000) (by decide)

private theorem c1812000 : Nat.primeCounting' 1812000 = 135912 :=
  wheelStep (c1809000) (by decide)

private theorem c1815000 : Nat.primeCounting' 1815000 = 136117 :=
  wheelStep (c1812000) (by decide)

private theorem c1818000 : Nat.primeCounting' 1818000 = 136315 :=
  wheelStep (c1815000) (by decide)

private theorem c1821000 : Nat.primeCounting' 1821000 = 136526 :=
  wheelStep (c1818000) (by decide)

private theorem c1824000 : Nat.primeCounting' 1824000 = 136733 :=
  wheelStep (c1821000) (by decide)

private theorem c1827000 : Nat.primeCounting' 1827000 = 136958 :=
  wheelStep (c1824000) (by decide)

private theorem c1830000 : Nat.primeCounting' 1830000 = 137166 :=
  wheelStep (c1827000) (by decide)

private theorem c1833000 : Nat.primeCounting' 1833000 = 137381 :=
  wheelStep (c1830000) (by decide)

private theorem c1836000 : Nat.primeCounting' 1836000 = 137584 :=
  wheelStep (c1833000) (by decide)

private theorem c1839000 : Nat.primeCounting' 1839000 = 137774 :=
  wheelStep (c1836000) (by decide)

private theorem c1842000 : Nat.primeCounting' 1842000 = 137973 :=
  wheelStep (c1839000) (by decide)

private theorem c1845000 : Nat.primeCounting' 1845000 = 138193 :=
  wheelStep (c1842000) (by decide)

private theorem c1848000 : Nat.primeCounting' 1848000 = 138406 :=
  wheelStep (c1845000) (by decide)

private theorem c1851000 : Nat.primeCounting' 1851000 = 138599 :=
  wheelStep (c1848000) (by decide)

private theorem c1854000 : Nat.primeCounting' 1854000 = 138818 :=
  wheelStep (c1851000) (by decide)

private theorem c1857000 : Nat.primeCounting' 1857000 = 139040 :=
  wheelStep (c1854000) (by decide)

private theorem c1860000 : Nat.primeCounting' 1860000 = 139249 :=
  wheelStep (c1857000) (by decide)

private theorem c1863000 : Nat.primeCounting' 1863000 = 139453 :=
  wheelStep (c1860000) (by decide)

private theorem c1866000 : Nat.primeCounting' 1866000 = 139676 :=
  wheelStep (c1863000) (by decide)

private theorem c1869000 : Nat.primeCounting' 1869000 = 139892 :=
  wheelStep (c1866000) (by decide)

private theorem c1872000 : Nat.primeCounting' 1872000 = 140094 :=
  wheelStep (c1869000) (by decide)

private theorem c1875000 : Nat.primeCounting' 1875000 = 140291 :=
  wheelStep (c1872000) (by decide)

private theorem c1878000 : Nat.primeCounting' 1878000 = 140505 :=
  wheelStep (c1875000) (by decide)

private theorem c1881000 : Nat.primeCounting' 1881000 = 140716 :=
  wheelStep (c1878000) (by decide)

private theorem c1884000 : Nat.primeCounting' 1884000 = 140920 :=
  wheelStep (c1881000) (by decide)

private theorem c1887000 : Nat.primeCounting' 1887000 = 141130 :=
  wheelStep (c1884000) (by decide)

private theorem c1890000 : Nat.primeCounting' 1890000 = 141338 :=
  wheelStep (c1887000) (by decide)

private theorem c1893000 : Nat.primeCounting' 1893000 = 141557 :=
  wheelStep (c1890000) (by decide)

private theorem c1896000 : Nat.primeCounting' 1896000 = 141755 :=
  wheelStep (c1893000) (by decide)

private theorem c1899000 : Nat.primeCounting' 1899000 = 141967 :=
  wheelStep (c1896000) (by decide)

private theorem c1902000 : Nat.primeCounting' 1902000 = 142161 :=
  wheelStep (c1899000) (by decide)

private theorem c1905000 : Nat.primeCounting' 1905000 = 142366 :=
  wheelStep (c1902000) (by decide)

private theorem c1908000 : Nat.primeCounting' 1908000 = 142573 :=
  wheelStep (c1905000) (by decide)

private theorem c1911000 : Nat.primeCounting' 1911000 = 142787 :=
  wheelStep (c1908000) (by decide)

private theorem c1914000 : Nat.primeCounting' 1914000 = 143002 :=
  wheelStep (c1911000) (by decide)

private theorem c1917000 : Nat.primeCounting' 1917000 = 143214 :=
  wheelStep (c1914000) (by decide)

private theorem c1920000 : Nat.primeCounting' 1920000 = 143414 :=
  wheelStep (c1917000) (by decide)

private theorem c1923000 : Nat.primeCounting' 1923000 = 143616 :=
  wheelStep (c1920000) (by decide)

private theorem c1926000 : Nat.primeCounting' 1926000 = 143827 :=
  wheelStep (c1923000) (by decide)

private theorem c1929000 : Nat.primeCounting' 1929000 = 144052 :=
  wheelStep (c1926000) (by decide)

private theorem c1932000 : Nat.primeCounting' 1932000 = 144262 :=
  wheelStep (c1929000) (by decide)

private theorem c1935000 : Nat.primeCounting' 1935000 = 144462 :=
  wheelStep (c1932000) (by decide)

private theorem c1938000 : Nat.primeCounting' 1938000 = 144662 :=
  wheelStep (c1935000) (by decide)

private theorem c1941000 : Nat.primeCounting' 1941000 = 144877 :=
  wheelStep (c1938000) (by decide)

private theorem c1944000 : Nat.primeCounting' 1944000 = 145090 :=
  wheelStep (c1941000) (by decide)

private theorem c1947000 : Nat.primeCounting' 1947000 = 145308 :=
  wheelStep (c1944000) (by decide)

private theorem c1950000 : Nat.primeCounting' 1950000 = 145502 :=
  wheelStep (c1947000) (by decide)

private theorem c1953000 : Nat.primeCounting' 1953000 = 145705 :=
  wheelStep (c1950000) (by decide)

private theorem c1956000 : Nat.primeCounting' 1956000 = 145922 :=
  wheelStep (c1953000) (by decide)

private theorem c1959000 : Nat.primeCounting' 1959000 = 146115 :=
  wheelStep (c1956000) (by decide)

private theorem c1962000 : Nat.primeCounting' 1962000 = 146331 :=
  wheelStep (c1959000) (by decide)

private theorem c1965000 : Nat.primeCounting' 1965000 = 146533 :=
  wheelStep (c1962000) (by decide)

private theorem c1968000 : Nat.primeCounting' 1968000 = 146728 :=
  wheelStep (c1965000) (by decide)

private theorem c1971000 : Nat.primeCounting' 1971000 = 146925 :=
  wheelStep (c1968000) (by decide)

private theorem c1974000 : Nat.primeCounting' 1974000 = 147127 :=
  wheelStep (c1971000) (by decide)

private theorem c1977000 : Nat.primeCounting' 1977000 = 147326 :=
  wheelStep (c1974000) (by decide)

private theorem c1980000 : Nat.primeCounting' 1980000 = 147529 :=
  wheelStep (c1977000) (by decide)

private theorem c1983000 : Nat.primeCounting' 1983000 = 147752 :=
  wheelStep (c1980000) (by decide)

private theorem c1986000 : Nat.primeCounting' 1986000 = 147949 :=
  wheelStep (c1983000) (by decide)

private theorem c1989000 : Nat.primeCounting' 1989000 = 148161 :=
  wheelStep (c1986000) (by decide)

private theorem c1992000 : Nat.primeCounting' 1992000 = 148367 :=
  wheelStep (c1989000) (by decide)

private theorem c1995000 : Nat.primeCounting' 1995000 = 148573 :=
  wheelStep (c1992000) (by decide)

private theorem c1998000 : Nat.primeCounting' 1998000 = 148794 :=
  wheelStep (c1995000) (by decide)

private theorem c2001000 : Nat.primeCounting' 2001000 = 149002 :=
  wheelStep (c1998000) (by decide)

private theorem c2004000 : Nat.primeCounting' 2004000 = 149206 :=
  wheelStep (c2001000) (by decide)

private theorem c2007000 : Nat.primeCounting' 2007000 = 149413 :=
  wheelStep (c2004000) (by decide)

private theorem c2010000 : Nat.primeCounting' 2010000 = 149638 :=
  wheelStep (c2007000) (by decide)

private theorem c2013000 : Nat.primeCounting' 2013000 = 149832 :=
  wheelStep (c2010000) (by decide)

private theorem c2016000 : Nat.primeCounting' 2016000 = 150058 :=
  wheelStep (c2013000) (by decide)

private theorem c2019000 : Nat.primeCounting' 2019000 = 150258 :=
  wheelStep (c2016000) (by decide)

private theorem c2022000 : Nat.primeCounting' 2022000 = 150471 :=
  wheelStep (c2019000) (by decide)

private theorem c2025000 : Nat.primeCounting' 2025000 = 150669 :=
  wheelStep (c2022000) (by decide)

private theorem c2028000 : Nat.primeCounting' 2028000 = 150878 :=
  wheelStep (c2025000) (by decide)

private theorem c2031000 : Nat.primeCounting' 2031000 = 151085 :=
  wheelStep (c2028000) (by decide)

private theorem c2034000 : Nat.primeCounting' 2034000 = 151307 :=
  wheelStep (c2031000) (by decide)

private theorem c2037000 : Nat.primeCounting' 2037000 = 151509 :=
  wheelStep (c2034000) (by decide)

private theorem c2040000 : Nat.primeCounting' 2040000 = 151711 :=
  wheelStep (c2037000) (by decide)

private theorem c2043000 : Nat.primeCounting' 2043000 = 151915 :=
  wheelStep (c2040000) (by decide)

private theorem c2046000 : Nat.primeCounting' 2046000 = 152118 :=
  wheelStep (c2043000) (by decide)

private theorem c2049000 : Nat.primeCounting' 2049000 = 152315 :=
  wheelStep (c2046000) (by decide)

private theorem c2052000 : Nat.primeCounting' 2052000 = 152521 :=
  wheelStep (c2049000) (by decide)

private theorem c2055000 : Nat.primeCounting' 2055000 = 152726 :=
  wheelStep (c2052000) (by decide)

private theorem c2058000 : Nat.primeCounting' 2058000 = 152933 :=
  wheelStep (c2055000) (by decide)

private theorem c2061000 : Nat.primeCounting' 2061000 = 153140 :=
  wheelStep (c2058000) (by decide)

private theorem c2064000 : Nat.primeCounting' 2064000 = 153354 :=
  wheelStep (c2061000) (by decide)

private theorem c2067000 : Nat.primeCounting' 2067000 = 153566 :=
  wheelStep (c2064000) (by decide)

private theorem c2070000 : Nat.primeCounting' 2070000 = 153772 :=
  wheelStep (c2067000) (by decide)

private theorem c2073000 : Nat.primeCounting' 2073000 = 153972 :=
  wheelStep (c2070000) (by decide)

private theorem c2076000 : Nat.primeCounting' 2076000 = 154174 :=
  wheelStep (c2073000) (by decide)

private theorem c2079000 : Nat.primeCounting' 2079000 = 154370 :=
  wheelStep (c2076000) (by decide)

private theorem c2082000 : Nat.primeCounting' 2082000 = 154576 :=
  wheelStep (c2079000) (by decide)

private theorem c2085000 : Nat.primeCounting' 2085000 = 154775 :=
  wheelStep (c2082000) (by decide)

private theorem c2088000 : Nat.primeCounting' 2088000 = 154992 :=
  wheelStep (c2085000) (by decide)

private theorem c2091000 : Nat.primeCounting' 2091000 = 155196 :=
  wheelStep (c2088000) (by decide)

private theorem c2094000 : Nat.primeCounting' 2094000 = 155405 :=
  wheelStep (c2091000) (by decide)

private theorem c2097000 : Nat.primeCounting' 2097000 = 155600 :=
  wheelStep (c2094000) (by decide)

private theorem c2100000 : Nat.primeCounting' 2100000 = 155805 :=
  wheelStep (c2097000) (by decide)

private theorem c2103000 : Nat.primeCounting' 2103000 = 156020 :=
  wheelStep (c2100000) (by decide)

private theorem c2106000 : Nat.primeCounting' 2106000 = 156230 :=
  wheelStep (c2103000) (by decide)

private theorem c2109000 : Nat.primeCounting' 2109000 = 156440 :=
  wheelStep (c2106000) (by decide)

private theorem c2112000 : Nat.primeCounting' 2112000 = 156644 :=
  wheelStep (c2109000) (by decide)

private theorem c2115000 : Nat.primeCounting' 2115000 = 156841 :=
  wheelStep (c2112000) (by decide)

private theorem c2118000 : Nat.primeCounting' 2118000 = 157057 :=
  wheelStep (c2115000) (by decide)

private theorem c2121000 : Nat.primeCounting' 2121000 = 157256 :=
  wheelStep (c2118000) (by decide)

private theorem c2124000 : Nat.primeCounting' 2124000 = 157458 :=
  wheelStep (c2121000) (by decide)

private theorem c2127000 : Nat.primeCounting' 2127000 = 157668 :=
  wheelStep (c2124000) (by decide)

private theorem c2130000 : Nat.primeCounting' 2130000 = 157884 :=
  wheelStep (c2127000) (by decide)

private theorem c2133000 : Nat.primeCounting' 2133000 = 158085 :=
  wheelStep (c2130000) (by decide)

private theorem c2136000 : Nat.primeCounting' 2136000 = 158279 :=
  wheelStep (c2133000) (by decide)

private theorem c2139000 : Nat.primeCounting' 2139000 = 158493 :=
  wheelStep (c2136000) (by decide)

private theorem c2142000 : Nat.primeCounting' 2142000 = 158699 :=
  wheelStep (c2139000) (by decide)

private theorem c2145000 : Nat.primeCounting' 2145000 = 158919 :=
  wheelStep (c2142000) (by decide)

private theorem c2148000 : Nat.primeCounting' 2148000 = 159118 :=
  wheelStep (c2145000) (by decide)

private theorem c2151000 : Nat.primeCounting' 2151000 = 159314 :=
  wheelStep (c2148000) (by decide)

private theorem c2154000 : Nat.primeCounting' 2154000 = 159526 :=
  wheelStep (c2151000) (by decide)

private theorem c2157000 : Nat.primeCounting' 2157000 = 159734 :=
  wheelStep (c2154000) (by decide)

private theorem c2160000 : Nat.primeCounting' 2160000 = 159962 :=
  wheelStep (c2157000) (by decide)

private theorem c2163000 : Nat.primeCounting' 2163000 = 160162 :=
  wheelStep (c2160000) (by decide)

private theorem c2166000 : Nat.primeCounting' 2166000 = 160363 :=
  wheelStep (c2163000) (by decide)

private theorem c2169000 : Nat.primeCounting' 2169000 = 160567 :=
  wheelStep (c2166000) (by decide)

private theorem c2172000 : Nat.primeCounting' 2172000 = 160764 :=
  wheelStep (c2169000) (by decide)

private theorem c2175000 : Nat.primeCounting' 2175000 = 160973 :=
  wheelStep (c2172000) (by decide)

private theorem c2178000 : Nat.primeCounting' 2178000 = 161188 :=
  wheelStep (c2175000) (by decide)

private theorem c2181000 : Nat.primeCounting' 2181000 = 161387 :=
  wheelStep (c2178000) (by decide)

private theorem c2184000 : Nat.primeCounting' 2184000 = 161583 :=
  wheelStep (c2181000) (by decide)

private theorem c2187000 : Nat.primeCounting' 2187000 = 161791 :=
  wheelStep (c2184000) (by decide)

private theorem c2190000 : Nat.primeCounting' 2190000 = 161998 :=
  wheelStep (c2187000) (by decide)

private theorem c2193000 : Nat.primeCounting' 2193000 = 162206 :=
  wheelStep (c2190000) (by decide)

private theorem c2196000 : Nat.primeCounting' 2196000 = 162409 :=
  wheelStep (c2193000) (by decide)

private theorem c2199000 : Nat.primeCounting' 2199000 = 162604 :=
  wheelStep (c2196000) (by decide)

private theorem c2202000 : Nat.primeCounting' 2202000 = 162800 :=
  wheelStep (c2199000) (by decide)

private theorem c2205000 : Nat.primeCounting' 2205000 = 163009 :=
  wheelStep (c2202000) (by decide)

private theorem c2208000 : Nat.primeCounting' 2208000 = 163223 :=
  wheelStep (c2205000) (by decide)

private theorem c2211000 : Nat.primeCounting' 2211000 = 163444 :=
  wheelStep (c2208000) (by decide)

private theorem c2214000 : Nat.primeCounting' 2214000 = 163630 :=
  wheelStep (c2211000) (by decide)

private theorem c2217000 : Nat.primeCounting' 2217000 = 163829 :=
  wheelStep (c2214000) (by decide)

private theorem c2220000 : Nat.primeCounting' 2220000 = 164023 :=
  wheelStep (c2217000) (by decide)

private theorem c2223000 : Nat.primeCounting' 2223000 = 164221 :=
  wheelStep (c2220000) (by decide)

private theorem c2226000 : Nat.primeCounting' 2226000 = 164430 :=
  wheelStep (c2223000) (by decide)

private theorem c2229000 : Nat.primeCounting' 2229000 = 164650 :=
  wheelStep (c2226000) (by decide)

private theorem c2232000 : Nat.primeCounting' 2232000 = 164852 :=
  wheelStep (c2229000) (by decide)

private theorem c2235000 : Nat.primeCounting' 2235000 = 165060 :=
  wheelStep (c2232000) (by decide)

private theorem c2238000 : Nat.primeCounting' 2238000 = 165264 :=
  wheelStep (c2235000) (by decide)

private theorem c2241000 : Nat.primeCounting' 2241000 = 165468 :=
  wheelStep (c2238000) (by decide)

private theorem c2244000 : Nat.primeCounting' 2244000 = 165668 :=
  wheelStep (c2241000) (by decide)

private theorem c2247000 : Nat.primeCounting' 2247000 = 165873 :=
  wheelStep (c2244000) (by decide)

private theorem c2250000 : Nat.primeCounting' 2250000 = 166081 :=
  wheelStep (c2247000) (by decide)

private theorem c2253000 : Nat.primeCounting' 2253000 = 166268 :=
  wheelStep (c2250000) (by decide)

private theorem c2256000 : Nat.primeCounting' 2256000 = 166485 :=
  wheelStep (c2253000) (by decide)

private theorem c2259000 : Nat.primeCounting' 2259000 = 166708 :=
  wheelStep (c2256000) (by decide)

private theorem c2262000 : Nat.primeCounting' 2262000 = 166913 :=
  wheelStep (c2259000) (by decide)

private theorem c2265000 : Nat.primeCounting' 2265000 = 167123 :=
  wheelStep (c2262000) (by decide)

private theorem c2268000 : Nat.primeCounting' 2268000 = 167329 :=
  wheelStep (c2265000) (by decide)

private theorem c2271000 : Nat.primeCounting' 2271000 = 167544 :=
  wheelStep (c2268000) (by decide)

private theorem c2274000 : Nat.primeCounting' 2274000 = 167762 :=
  wheelStep (c2271000) (by decide)

private theorem c2277000 : Nat.primeCounting' 2277000 = 167964 :=
  wheelStep (c2274000) (by decide)

private theorem c2280000 : Nat.primeCounting' 2280000 = 168164 :=
  wheelStep (c2277000) (by decide)

private theorem c2283000 : Nat.primeCounting' 2283000 = 168356 :=
  wheelStep (c2280000) (by decide)

private theorem c2286000 : Nat.primeCounting' 2286000 = 168554 :=
  wheelStep (c2283000) (by decide)

private theorem c2289000 : Nat.primeCounting' 2289000 = 168758 :=
  wheelStep (c2286000) (by decide)

private theorem c2292000 : Nat.primeCounting' 2292000 = 168965 :=
  wheelStep (c2289000) (by decide)

private theorem c2295000 : Nat.primeCounting' 2295000 = 169165 :=
  wheelStep (c2292000) (by decide)

private theorem c2298000 : Nat.primeCounting' 2298000 = 169370 :=
  wheelStep (c2295000) (by decide)

private theorem c2301000 : Nat.primeCounting' 2301000 = 169584 :=
  wheelStep (c2298000) (by decide)

private theorem c2304000 : Nat.primeCounting' 2304000 = 169789 :=
  wheelStep (c2301000) (by decide)

private theorem c2307000 : Nat.primeCounting' 2307000 = 169980 :=
  wheelStep (c2304000) (by decide)

private theorem c2310000 : Nat.primeCounting' 2310000 = 170201 :=
  wheelStep (c2307000) (by decide)

private theorem c2313000 : Nat.primeCounting' 2313000 = 170397 :=
  wheelStep (c2310000) (by decide)

private theorem c2316000 : Nat.primeCounting' 2316000 = 170596 :=
  wheelStep (c2313000) (by decide)

private theorem c2319000 : Nat.primeCounting' 2319000 = 170793 :=
  wheelStep (c2316000) (by decide)

private theorem c2322000 : Nat.primeCounting' 2322000 = 170986 :=
  wheelStep (c2319000) (by decide)

private theorem c2325000 : Nat.primeCounting' 2325000 = 171189 :=
  wheelStep (c2322000) (by decide)

private theorem c2328000 : Nat.primeCounting' 2328000 = 171406 :=
  wheelStep (c2325000) (by decide)

private theorem c2331000 : Nat.primeCounting' 2331000 = 171597 :=
  wheelStep (c2328000) (by decide)

private theorem c2334000 : Nat.primeCounting' 2334000 = 171806 :=
  wheelStep (c2331000) (by decide)

private theorem c2337000 : Nat.primeCounting' 2337000 = 172011 :=
  wheelStep (c2334000) (by decide)

private theorem c2340000 : Nat.primeCounting' 2340000 = 172206 :=
  wheelStep (c2337000) (by decide)

private theorem c2343000 : Nat.primeCounting' 2343000 = 172417 :=
  wheelStep (c2340000) (by decide)

private theorem c2346000 : Nat.primeCounting' 2346000 = 172619 :=
  wheelStep (c2343000) (by decide)

private theorem c2349000 : Nat.primeCounting' 2349000 = 172813 :=
  wheelStep (c2346000) (by decide)

private theorem c2352000 : Nat.primeCounting' 2352000 = 173011 :=
  wheelStep (c2349000) (by decide)

private theorem c2355000 : Nat.primeCounting' 2355000 = 173215 :=
  wheelStep (c2352000) (by decide)

private theorem c2358000 : Nat.primeCounting' 2358000 = 173421 :=
  wheelStep (c2355000) (by decide)

private theorem c2361000 : Nat.primeCounting' 2361000 = 173627 :=
  wheelStep (c2358000) (by decide)

private theorem c2364000 : Nat.primeCounting' 2364000 = 173837 :=
  wheelStep (c2361000) (by decide)

private theorem c2367000 : Nat.primeCounting' 2367000 = 174047 :=
  wheelStep (c2364000) (by decide)

private theorem c2370000 : Nat.primeCounting' 2370000 = 174254 :=
  wheelStep (c2367000) (by decide)

private theorem c2373000 : Nat.primeCounting' 2373000 = 174457 :=
  wheelStep (c2370000) (by decide)

private theorem c2376000 : Nat.primeCounting' 2376000 = 174646 :=
  wheelStep (c2373000) (by decide)

private theorem c2379000 : Nat.primeCounting' 2379000 = 174850 :=
  wheelStep (c2376000) (by decide)

private theorem c2382000 : Nat.primeCounting' 2382000 = 175066 :=
  wheelStep (c2379000) (by decide)

private theorem c2385000 : Nat.primeCounting' 2385000 = 175265 :=
  wheelStep (c2382000) (by decide)

private theorem c2388000 : Nat.primeCounting' 2388000 = 175477 :=
  wheelStep (c2385000) (by decide)

private theorem c2391000 : Nat.primeCounting' 2391000 = 175689 :=
  wheelStep (c2388000) (by decide)

private theorem c2394000 : Nat.primeCounting' 2394000 = 175884 :=
  wheelStep (c2391000) (by decide)

private theorem c2397000 : Nat.primeCounting' 2397000 = 176080 :=
  wheelStep (c2394000) (by decide)

private theorem c2400000 : Nat.primeCounting' 2400000 = 176302 :=
  wheelStep (c2397000) (by decide)

private theorem c2403000 : Nat.primeCounting' 2403000 = 176493 :=
  wheelStep (c2400000) (by decide)

private theorem c2406000 : Nat.primeCounting' 2406000 = 176704 :=
  wheelStep (c2403000) (by decide)

private theorem c2409000 : Nat.primeCounting' 2409000 = 176896 :=
  wheelStep (c2406000) (by decide)

private theorem c2412000 : Nat.primeCounting' 2412000 = 177090 :=
  wheelStep (c2409000) (by decide)

private theorem c2415000 : Nat.primeCounting' 2415000 = 177309 :=
  wheelStep (c2412000) (by decide)

private theorem c2418000 : Nat.primeCounting' 2418000 = 177519 :=
  wheelStep (c2415000) (by decide)

private theorem c2421000 : Nat.primeCounting' 2421000 = 177719 :=
  wheelStep (c2418000) (by decide)

private theorem c2424000 : Nat.primeCounting' 2424000 = 177927 :=
  wheelStep (c2421000) (by decide)

private theorem c2427000 : Nat.primeCounting' 2427000 = 178128 :=
  wheelStep (c2424000) (by decide)

private theorem c2430000 : Nat.primeCounting' 2430000 = 178326 :=
  wheelStep (c2427000) (by decide)

private theorem c2433000 : Nat.primeCounting' 2433000 = 178522 :=
  wheelStep (c2430000) (by decide)

private theorem c2436000 : Nat.primeCounting' 2436000 = 178732 :=
  wheelStep (c2433000) (by decide)

private theorem c2439000 : Nat.primeCounting' 2439000 = 178919 :=
  wheelStep (c2436000) (by decide)

private theorem c2442000 : Nat.primeCounting' 2442000 = 179131 :=
  wheelStep (c2439000) (by decide)

private theorem c2445000 : Nat.primeCounting' 2445000 = 179337 :=
  wheelStep (c2442000) (by decide)

private theorem c2448000 : Nat.primeCounting' 2448000 = 179536 :=
  wheelStep (c2445000) (by decide)

private theorem c2451000 : Nat.primeCounting' 2451000 = 179744 :=
  wheelStep (c2448000) (by decide)

private theorem c2454000 : Nat.primeCounting' 2454000 = 179961 :=
  wheelStep (c2451000) (by decide)

private theorem c2457000 : Nat.primeCounting' 2457000 = 180159 :=
  wheelStep (c2454000) (by decide)

private theorem c2460000 : Nat.primeCounting' 2460000 = 180371 :=
  wheelStep (c2457000) (by decide)

private theorem c2463000 : Nat.primeCounting' 2463000 = 180572 :=
  wheelStep (c2460000) (by decide)

private theorem c2466000 : Nat.primeCounting' 2466000 = 180784 :=
  wheelStep (c2463000) (by decide)

private theorem c2469000 : Nat.primeCounting' 2469000 = 180977 :=
  wheelStep (c2466000) (by decide)

private theorem c2472000 : Nat.primeCounting' 2472000 = 181178 :=
  wheelStep (c2469000) (by decide)

private theorem c2475000 : Nat.primeCounting' 2475000 = 181378 :=
  wheelStep (c2472000) (by decide)

private theorem c2478000 : Nat.primeCounting' 2478000 = 181577 :=
  wheelStep (c2475000) (by decide)

private theorem c2481000 : Nat.primeCounting' 2481000 = 181778 :=
  wheelStep (c2478000) (by decide)

private theorem c2484000 : Nat.primeCounting' 2484000 = 181974 :=
  wheelStep (c2481000) (by decide)

private theorem c2487000 : Nat.primeCounting' 2487000 = 182191 :=
  wheelStep (c2484000) (by decide)

private theorem c2490000 : Nat.primeCounting' 2490000 = 182398 :=
  wheelStep (c2487000) (by decide)

private theorem c2493000 : Nat.primeCounting' 2493000 = 182587 :=
  wheelStep (c2490000) (by decide)

private theorem c2496000 : Nat.primeCounting' 2496000 = 182792 :=
  wheelStep (c2493000) (by decide)

private theorem c2499000 : Nat.primeCounting' 2499000 = 182999 :=
  wheelStep (c2496000) (by decide)

private theorem c2502000 : Nat.primeCounting' 2502000 = 183201 :=
  wheelStep (c2499000) (by decide)

private theorem c2505000 : Nat.primeCounting' 2505000 = 183415 :=
  wheelStep (c2502000) (by decide)

private theorem c2508000 : Nat.primeCounting' 2508000 = 183613 :=
  wheelStep (c2505000) (by decide)

private theorem c2511000 : Nat.primeCounting' 2511000 = 183815 :=
  wheelStep (c2508000) (by decide)

private theorem c2514000 : Nat.primeCounting' 2514000 = 184023 :=
  wheelStep (c2511000) (by decide)

private theorem c2517000 : Nat.primeCounting' 2517000 = 184223 :=
  wheelStep (c2514000) (by decide)

private theorem c2520000 : Nat.primeCounting' 2520000 = 184423 :=
  wheelStep (c2517000) (by decide)

private theorem c2523000 : Nat.primeCounting' 2523000 = 184625 :=
  wheelStep (c2520000) (by decide)

private theorem c2526000 : Nat.primeCounting' 2526000 = 184848 :=
  wheelStep (c2523000) (by decide)

private theorem c2529000 : Nat.primeCounting' 2529000 = 185042 :=
  wheelStep (c2526000) (by decide)

private theorem c2532000 : Nat.primeCounting' 2532000 = 185265 :=
  wheelStep (c2529000) (by decide)

private theorem c2535000 : Nat.primeCounting' 2535000 = 185461 :=
  wheelStep (c2532000) (by decide)

private theorem c2538000 : Nat.primeCounting' 2538000 = 185651 :=
  wheelStep (c2535000) (by decide)

private theorem c2541000 : Nat.primeCounting' 2541000 = 185858 :=
  wheelStep (c2538000) (by decide)

private theorem c2544000 : Nat.primeCounting' 2544000 = 186053 :=
  wheelStep (c2541000) (by decide)

private theorem c2547000 : Nat.primeCounting' 2547000 = 186258 :=
  wheelStep (c2544000) (by decide)

private theorem c2550000 : Nat.primeCounting' 2550000 = 186462 :=
  wheelStep (c2547000) (by decide)

private theorem c2553000 : Nat.primeCounting' 2553000 = 186662 :=
  wheelStep (c2550000) (by decide)

private theorem c2556000 : Nat.primeCounting' 2556000 = 186870 :=
  wheelStep (c2553000) (by decide)

private theorem c2559000 : Nat.primeCounting' 2559000 = 187062 :=
  wheelStep (c2556000) (by decide)

private theorem c2562000 : Nat.primeCounting' 2562000 = 187280 :=
  wheelStep (c2559000) (by decide)

private theorem c2565000 : Nat.primeCounting' 2565000 = 187478 :=
  wheelStep (c2562000) (by decide)

private theorem c2568000 : Nat.primeCounting' 2568000 = 187680 :=
  wheelStep (c2565000) (by decide)

private theorem c2571000 : Nat.primeCounting' 2571000 = 187886 :=
  wheelStep (c2568000) (by decide)

private theorem c2574000 : Nat.primeCounting' 2574000 = 188085 :=
  wheelStep (c2571000) (by decide)

private theorem c2577000 : Nat.primeCounting' 2577000 = 188303 :=
  wheelStep (c2574000) (by decide)

private theorem c2580000 : Nat.primeCounting' 2580000 = 188511 :=
  wheelStep (c2577000) (by decide)

private theorem c2583000 : Nat.primeCounting' 2583000 = 188726 :=
  wheelStep (c2580000) (by decide)

private theorem c2586000 : Nat.primeCounting' 2586000 = 188931 :=
  wheelStep (c2583000) (by decide)

private theorem c2589000 : Nat.primeCounting' 2589000 = 189130 :=
  wheelStep (c2586000) (by decide)

private theorem c2592000 : Nat.primeCounting' 2592000 = 189335 :=
  wheelStep (c2589000) (by decide)

private theorem c2595000 : Nat.primeCounting' 2595000 = 189540 :=
  wheelStep (c2592000) (by decide)

private theorem c2598000 : Nat.primeCounting' 2598000 = 189747 :=
  wheelStep (c2595000) (by decide)

private theorem c2601000 : Nat.primeCounting' 2601000 = 189943 :=
  wheelStep (c2598000) (by decide)

private theorem c2604000 : Nat.primeCounting' 2604000 = 190138 :=
  wheelStep (c2601000) (by decide)

private theorem c2607000 : Nat.primeCounting' 2607000 = 190335 :=
  wheelStep (c2604000) (by decide)

private theorem c2610000 : Nat.primeCounting' 2610000 = 190533 :=
  wheelStep (c2607000) (by decide)

private theorem c2613000 : Nat.primeCounting' 2613000 = 190740 :=
  wheelStep (c2610000) (by decide)

private theorem c2616000 : Nat.primeCounting' 2616000 = 190957 :=
  wheelStep (c2613000) (by decide)

private theorem c2619000 : Nat.primeCounting' 2619000 = 191158 :=
  wheelStep (c2616000) (by decide)

private theorem c2622000 : Nat.primeCounting' 2622000 = 191346 :=
  wheelStep (c2619000) (by decide)

private theorem c2625000 : Nat.primeCounting' 2625000 = 191557 :=
  wheelStep (c2622000) (by decide)

private theorem c2628000 : Nat.primeCounting' 2628000 = 191751 :=
  wheelStep (c2625000) (by decide)

private theorem c2631000 : Nat.primeCounting' 2631000 = 191955 :=
  wheelStep (c2628000) (by decide)

private theorem c2634000 : Nat.primeCounting' 2634000 = 192179 :=
  wheelStep (c2631000) (by decide)

private theorem c2637000 : Nat.primeCounting' 2637000 = 192370 :=
  wheelStep (c2634000) (by decide)

private theorem c2640000 : Nat.primeCounting' 2640000 = 192567 :=
  wheelStep (c2637000) (by decide)

private theorem c2643000 : Nat.primeCounting' 2643000 = 192771 :=
  wheelStep (c2640000) (by decide)

private theorem c2646000 : Nat.primeCounting' 2646000 = 192990 :=
  wheelStep (c2643000) (by decide)

private theorem c2649000 : Nat.primeCounting' 2649000 = 193190 :=
  wheelStep (c2646000) (by decide)

private theorem c2652000 : Nat.primeCounting' 2652000 = 193397 :=
  wheelStep (c2649000) (by decide)

private theorem c2655000 : Nat.primeCounting' 2655000 = 193598 :=
  wheelStep (c2652000) (by decide)

private theorem c2658000 : Nat.primeCounting' 2658000 = 193812 :=
  wheelStep (c2655000) (by decide)

private theorem c2661000 : Nat.primeCounting' 2661000 = 194015 :=
  wheelStep (c2658000) (by decide)

private theorem c2664000 : Nat.primeCounting' 2664000 = 194204 :=
  wheelStep (c2661000) (by decide)

private theorem c2667000 : Nat.primeCounting' 2667000 = 194419 :=
  wheelStep (c2664000) (by decide)

private theorem c2670000 : Nat.primeCounting' 2670000 = 194613 :=
  wheelStep (c2667000) (by decide)

private theorem c2673000 : Nat.primeCounting' 2673000 = 194795 :=
  wheelStep (c2670000) (by decide)

private theorem c2676000 : Nat.primeCounting' 2676000 = 195007 :=
  wheelStep (c2673000) (by decide)

private theorem c2679000 : Nat.primeCounting' 2679000 = 195201 :=
  wheelStep (c2676000) (by decide)

private theorem c2682000 : Nat.primeCounting' 2682000 = 195412 :=
  wheelStep (c2679000) (by decide)

private theorem c2685000 : Nat.primeCounting' 2685000 = 195615 :=
  wheelStep (c2682000) (by decide)

private theorem c2688000 : Nat.primeCounting' 2688000 = 195822 :=
  wheelStep (c2685000) (by decide)

private theorem c2691000 : Nat.primeCounting' 2691000 = 196027 :=
  wheelStep (c2688000) (by decide)

private theorem c2694000 : Nat.primeCounting' 2694000 = 196229 :=
  wheelStep (c2691000) (by decide)

private theorem c2697000 : Nat.primeCounting' 2697000 = 196436 :=
  wheelStep (c2694000) (by decide)

private theorem c2700000 : Nat.primeCounting' 2700000 = 196645 :=
  wheelStep (c2697000) (by decide)

private theorem c2703000 : Nat.primeCounting' 2703000 = 196841 :=
  wheelStep (c2700000) (by decide)

private theorem c2706000 : Nat.primeCounting' 2706000 = 197051 :=
  wheelStep (c2703000) (by decide)

private theorem c2709000 : Nat.primeCounting' 2709000 = 197260 :=
  wheelStep (c2706000) (by decide)

private theorem c2712000 : Nat.primeCounting' 2712000 = 197453 :=
  wheelStep (c2709000) (by decide)

private theorem c2715000 : Nat.primeCounting' 2715000 = 197663 :=
  wheelStep (c2712000) (by decide)

private theorem c2718000 : Nat.primeCounting' 2718000 = 197869 :=
  wheelStep (c2715000) (by decide)

private theorem c2721000 : Nat.primeCounting' 2721000 = 198079 :=
  wheelStep (c2718000) (by decide)

private theorem c2724000 : Nat.primeCounting' 2724000 = 198279 :=
  wheelStep (c2721000) (by decide)

private theorem c2727000 : Nat.primeCounting' 2727000 = 198464 :=
  wheelStep (c2724000) (by decide)

private theorem c2730000 : Nat.primeCounting' 2730000 = 198664 :=
  wheelStep (c2727000) (by decide)

private theorem c2733000 : Nat.primeCounting' 2733000 = 198868 :=
  wheelStep (c2730000) (by decide)

private theorem c2736000 : Nat.primeCounting' 2736000 = 199056 :=
  wheelStep (c2733000) (by decide)

private theorem c2739000 : Nat.primeCounting' 2739000 = 199246 :=
  wheelStep (c2736000) (by decide)

private theorem c2742000 : Nat.primeCounting' 2742000 = 199461 :=
  wheelStep (c2739000) (by decide)

private theorem c2745000 : Nat.primeCounting' 2745000 = 199667 :=
  wheelStep (c2742000) (by decide)

private theorem c2748000 : Nat.primeCounting' 2748000 = 199871 :=
  wheelStep (c2745000) (by decide)

private theorem c2751000 : Nat.primeCounting' 2751000 = 200064 :=
  wheelStep (c2748000) (by decide)

private theorem c2754000 : Nat.primeCounting' 2754000 = 200262 :=
  wheelStep (c2751000) (by decide)

private theorem c2757000 : Nat.primeCounting' 2757000 = 200463 :=
  wheelStep (c2754000) (by decide)

private theorem c2760000 : Nat.primeCounting' 2760000 = 200664 :=
  wheelStep (c2757000) (by decide)

private theorem c2763000 : Nat.primeCounting' 2763000 = 200879 :=
  wheelStep (c2760000) (by decide)

private theorem c2766000 : Nat.primeCounting' 2766000 = 201080 :=
  wheelStep (c2763000) (by decide)

private theorem c2769000 : Nat.primeCounting' 2769000 = 201285 :=
  wheelStep (c2766000) (by decide)

private theorem c2772000 : Nat.primeCounting' 2772000 = 201484 :=
  wheelStep (c2769000) (by decide)

private theorem c2775000 : Nat.primeCounting' 2775000 = 201687 :=
  wheelStep (c2772000) (by decide)

private theorem c2778000 : Nat.primeCounting' 2778000 = 201884 :=
  wheelStep (c2775000) (by decide)

private theorem c2781000 : Nat.primeCounting' 2781000 = 202078 :=
  wheelStep (c2778000) (by decide)

private theorem c2784000 : Nat.primeCounting' 2784000 = 202281 :=
  wheelStep (c2781000) (by decide)

private theorem c2787000 : Nat.primeCounting' 2787000 = 202490 :=
  wheelStep (c2784000) (by decide)

private theorem c2790000 : Nat.primeCounting' 2790000 = 202678 :=
  wheelStep (c2787000) (by decide)

private theorem c2793000 : Nat.primeCounting' 2793000 = 202883 :=
  wheelStep (c2790000) (by decide)

private theorem c2796000 : Nat.primeCounting' 2796000 = 203084 :=
  wheelStep (c2793000) (by decide)

private theorem c2799000 : Nat.primeCounting' 2799000 = 203284 :=
  wheelStep (c2796000) (by decide)

private theorem c2802000 : Nat.primeCounting' 2802000 = 203492 :=
  wheelStep (c2799000) (by decide)

private theorem c2805000 : Nat.primeCounting' 2805000 = 203709 :=
  wheelStep (c2802000) (by decide)

private theorem c2808000 : Nat.primeCounting' 2808000 = 203899 :=
  wheelStep (c2805000) (by decide)

private theorem c2811000 : Nat.primeCounting' 2811000 = 204123 :=
  wheelStep (c2808000) (by decide)

private theorem c2814000 : Nat.primeCounting' 2814000 = 204344 :=
  wheelStep (c2811000) (by decide)

private theorem c2817000 : Nat.primeCounting' 2817000 = 204535 :=
  wheelStep (c2814000) (by decide)

private theorem c2820000 : Nat.primeCounting' 2820000 = 204747 :=
  wheelStep (c2817000) (by decide)

private theorem c2823000 : Nat.primeCounting' 2823000 = 204962 :=
  wheelStep (c2820000) (by decide)

private theorem c2826000 : Nat.primeCounting' 2826000 = 205161 :=
  wheelStep (c2823000) (by decide)

private theorem c2829000 : Nat.primeCounting' 2829000 = 205340 :=
  wheelStep (c2826000) (by decide)

private theorem c2832000 : Nat.primeCounting' 2832000 = 205551 :=
  wheelStep (c2829000) (by decide)

private theorem c2835000 : Nat.primeCounting' 2835000 = 205774 :=
  wheelStep (c2832000) (by decide)

private theorem c2838000 : Nat.primeCounting' 2838000 = 205983 :=
  wheelStep (c2835000) (by decide)

private theorem c2841000 : Nat.primeCounting' 2841000 = 206178 :=
  wheelStep (c2838000) (by decide)

private theorem c2844000 : Nat.primeCounting' 2844000 = 206389 :=
  wheelStep (c2841000) (by decide)

private theorem c2847000 : Nat.primeCounting' 2847000 = 206577 :=
  wheelStep (c2844000) (by decide)

private theorem c2850000 : Nat.primeCounting' 2850000 = 206789 :=
  wheelStep (c2847000) (by decide)

private theorem c2853000 : Nat.primeCounting' 2853000 = 206987 :=
  wheelStep (c2850000) (by decide)

private theorem c2856000 : Nat.primeCounting' 2856000 = 207192 :=
  wheelStep (c2853000) (by decide)

private theorem c2859000 : Nat.primeCounting' 2859000 = 207380 :=
  wheelStep (c2856000) (by decide)

private theorem c2862000 : Nat.primeCounting' 2862000 = 207581 :=
  wheelStep (c2859000) (by decide)

private theorem c2865000 : Nat.primeCounting' 2865000 = 207780 :=
  wheelStep (c2862000) (by decide)

private theorem c2868000 : Nat.primeCounting' 2868000 = 207993 :=
  wheelStep (c2865000) (by decide)

private theorem c2871000 : Nat.primeCounting' 2871000 = 208182 :=
  wheelStep (c2868000) (by decide)

private theorem c2874000 : Nat.primeCounting' 2874000 = 208392 :=
  wheelStep (c2871000) (by decide)

private theorem c2877000 : Nat.primeCounting' 2877000 = 208580 :=
  wheelStep (c2874000) (by decide)

private theorem c2880000 : Nat.primeCounting' 2880000 = 208769 :=
  wheelStep (c2877000) (by decide)

private theorem c2883000 : Nat.primeCounting' 2883000 = 208974 :=
  wheelStep (c2880000) (by decide)

private theorem c2886000 : Nat.primeCounting' 2886000 = 209175 :=
  wheelStep (c2883000) (by decide)

private theorem c2889000 : Nat.primeCounting' 2889000 = 209376 :=
  wheelStep (c2886000) (by decide)

private theorem c2892000 : Nat.primeCounting' 2892000 = 209578 :=
  wheelStep (c2889000) (by decide)

private theorem c2895000 : Nat.primeCounting' 2895000 = 209778 :=
  wheelStep (c2892000) (by decide)

private theorem c2898000 : Nat.primeCounting' 2898000 = 209970 :=
  wheelStep (c2895000) (by decide)

private theorem c2901000 : Nat.primeCounting' 2901000 = 210179 :=
  wheelStep (c2898000) (by decide)

private theorem c2904000 : Nat.primeCounting' 2904000 = 210374 :=
  wheelStep (c2901000) (by decide)

private theorem c2907000 : Nat.primeCounting' 2907000 = 210579 :=
  wheelStep (c2904000) (by decide)

private theorem c2910000 : Nat.primeCounting' 2910000 = 210790 :=
  wheelStep (c2907000) (by decide)

private theorem c2913000 : Nat.primeCounting' 2913000 = 210982 :=
  wheelStep (c2910000) (by decide)

private theorem c2916000 : Nat.primeCounting' 2916000 = 211178 :=
  wheelStep (c2913000) (by decide)

private theorem c2919000 : Nat.primeCounting' 2919000 = 211384 :=
  wheelStep (c2916000) (by decide)

private theorem c2922000 : Nat.primeCounting' 2922000 = 211590 :=
  wheelStep (c2919000) (by decide)

private theorem c2925000 : Nat.primeCounting' 2925000 = 211793 :=
  wheelStep (c2922000) (by decide)

private theorem c2928000 : Nat.primeCounting' 2928000 = 211989 :=
  wheelStep (c2925000) (by decide)

private theorem c2931000 : Nat.primeCounting' 2931000 = 212195 :=
  wheelStep (c2928000) (by decide)

private theorem c2934000 : Nat.primeCounting' 2934000 = 212384 :=
  wheelStep (c2931000) (by decide)

private theorem c2937000 : Nat.primeCounting' 2937000 = 212594 :=
  wheelStep (c2934000) (by decide)

private theorem c2940000 : Nat.primeCounting' 2940000 = 212804 :=
  wheelStep (c2937000) (by decide)

private theorem c2943000 : Nat.primeCounting' 2943000 = 212984 :=
  wheelStep (c2940000) (by decide)

private theorem c2946000 : Nat.primeCounting' 2946000 = 213182 :=
  wheelStep (c2943000) (by decide)

private theorem c2949000 : Nat.primeCounting' 2949000 = 213380 :=
  wheelStep (c2946000) (by decide)

private theorem c2952000 : Nat.primeCounting' 2952000 = 213595 :=
  wheelStep (c2949000) (by decide)

private theorem c2955000 : Nat.primeCounting' 2955000 = 213787 :=
  wheelStep (c2952000) (by decide)

private theorem c2958000 : Nat.primeCounting' 2958000 = 213972 :=
  wheelStep (c2955000) (by decide)

private theorem c2961000 : Nat.primeCounting' 2961000 = 214181 :=
  wheelStep (c2958000) (by decide)

private theorem c2964000 : Nat.primeCounting' 2964000 = 214387 :=
  wheelStep (c2961000) (by decide)

private theorem c2967000 : Nat.primeCounting' 2967000 = 214593 :=
  wheelStep (c2964000) (by decide)

private theorem c2970000 : Nat.primeCounting' 2970000 = 214799 :=
  wheelStep (c2967000) (by decide)

private theorem c2973000 : Nat.primeCounting' 2973000 = 214992 :=
  wheelStep (c2970000) (by decide)

private theorem c2976000 : Nat.primeCounting' 2976000 = 215194 :=
  wheelStep (c2973000) (by decide)

private theorem c2979000 : Nat.primeCounting' 2979000 = 215386 :=
  wheelStep (c2976000) (by decide)

private theorem c2982000 : Nat.primeCounting' 2982000 = 215604 :=
  wheelStep (c2979000) (by decide)

private theorem c2985000 : Nat.primeCounting' 2985000 = 215808 :=
  wheelStep (c2982000) (by decide)

private theorem c2988000 : Nat.primeCounting' 2988000 = 216009 :=
  wheelStep (c2985000) (by decide)

private theorem c2991000 : Nat.primeCounting' 2991000 = 216198 :=
  wheelStep (c2988000) (by decide)

private theorem c2994000 : Nat.primeCounting' 2994000 = 216408 :=
  wheelStep (c2991000) (by decide)

private theorem c2997000 : Nat.primeCounting' 2997000 = 216601 :=
  wheelStep (c2994000) (by decide)

private theorem c3000000 : Nat.primeCounting' 3000000 = 216816 :=
  wheelStep (c2997000) (by decide)

private theorem c3003000 : Nat.primeCounting' 3003000 = 217016 :=
  wheelStep (c3000000) (by decide)

private theorem c3006000 : Nat.primeCounting' 3006000 = 217227 :=
  wheelStep (c3003000) (by decide)

private theorem c3009000 : Nat.primeCounting' 3009000 = 217419 :=
  wheelStep (c3006000) (by decide)

private theorem c3012000 : Nat.primeCounting' 3012000 = 217626 :=
  wheelStep (c3009000) (by decide)

private theorem c3015000 : Nat.primeCounting' 3015000 = 217830 :=
  wheelStep (c3012000) (by decide)

private theorem c3018000 : Nat.primeCounting' 3018000 = 218022 :=
  wheelStep (c3015000) (by decide)

private theorem c3021000 : Nat.primeCounting' 3021000 = 218220 :=
  wheelStep (c3018000) (by decide)

private theorem c3024000 : Nat.primeCounting' 3024000 = 218412 :=
  wheelStep (c3021000) (by decide)

private theorem c3027000 : Nat.primeCounting' 3027000 = 218618 :=
  wheelStep (c3024000) (by decide)

private theorem c3030000 : Nat.primeCounting' 3030000 = 218808 :=
  wheelStep (c3027000) (by decide)

private theorem c3033000 : Nat.primeCounting' 3033000 = 219012 :=
  wheelStep (c3030000) (by decide)

private theorem c3036000 : Nat.primeCounting' 3036000 = 219207 :=
  wheelStep (c3033000) (by decide)

private theorem c3039000 : Nat.primeCounting' 3039000 = 219405 :=
  wheelStep (c3036000) (by decide)

private theorem c3042000 : Nat.primeCounting' 3042000 = 219605 :=
  wheelStep (c3039000) (by decide)

private theorem c3045000 : Nat.primeCounting' 3045000 = 219810 :=
  wheelStep (c3042000) (by decide)

private theorem c3048000 : Nat.primeCounting' 3048000 = 220011 :=
  wheelStep (c3045000) (by decide)

private theorem c3051000 : Nat.primeCounting' 3051000 = 220202 :=
  wheelStep (c3048000) (by decide)

private theorem c3054000 : Nat.primeCounting' 3054000 = 220406 :=
  wheelStep (c3051000) (by decide)

private theorem c3057000 : Nat.primeCounting' 3057000 = 220599 :=
  wheelStep (c3054000) (by decide)

private theorem c3060000 : Nat.primeCounting' 3060000 = 220793 :=
  wheelStep (c3057000) (by decide)

private theorem c3063000 : Nat.primeCounting' 3063000 = 221001 :=
  wheelStep (c3060000) (by decide)

private theorem c3066000 : Nat.primeCounting' 3066000 = 221186 :=
  wheelStep (c3063000) (by decide)

private theorem c3069000 : Nat.primeCounting' 3069000 = 221387 :=
  wheelStep (c3066000) (by decide)

private theorem c3072000 : Nat.primeCounting' 3072000 = 221603 :=
  wheelStep (c3069000) (by decide)

private theorem c3075000 : Nat.primeCounting' 3075000 = 221812 :=
  wheelStep (c3072000) (by decide)

private theorem c3078000 : Nat.primeCounting' 3078000 = 222020 :=
  wheelStep (c3075000) (by decide)

private theorem c3081000 : Nat.primeCounting' 3081000 = 222224 :=
  wheelStep (c3078000) (by decide)

private theorem c3084000 : Nat.primeCounting' 3084000 = 222417 :=
  wheelStep (c3081000) (by decide)

private theorem c3087000 : Nat.primeCounting' 3087000 = 222618 :=
  wheelStep (c3084000) (by decide)

private theorem c3090000 : Nat.primeCounting' 3090000 = 222838 :=
  wheelStep (c3087000) (by decide)

private theorem c3093000 : Nat.primeCounting' 3093000 = 223044 :=
  wheelStep (c3090000) (by decide)

private theorem c3096000 : Nat.primeCounting' 3096000 = 223238 :=
  wheelStep (c3093000) (by decide)

private theorem c3099000 : Nat.primeCounting' 3099000 = 223435 :=
  wheelStep (c3096000) (by decide)

private theorem c3102000 : Nat.primeCounting' 3102000 = 223610 :=
  wheelStep (c3099000) (by decide)

private theorem c3105000 : Nat.primeCounting' 3105000 = 223825 :=
  wheelStep (c3102000) (by decide)

private theorem c3108000 : Nat.primeCounting' 3108000 = 224029 :=
  wheelStep (c3105000) (by decide)

private theorem c3111000 : Nat.primeCounting' 3111000 = 224236 :=
  wheelStep (c3108000) (by decide)

private theorem c3114000 : Nat.primeCounting' 3114000 = 224432 :=
  wheelStep (c3111000) (by decide)

private theorem c3117000 : Nat.primeCounting' 3117000 = 224636 :=
  wheelStep (c3114000) (by decide)

private theorem c3120000 : Nat.primeCounting' 3120000 = 224845 :=
  wheelStep (c3117000) (by decide)

private theorem c3123000 : Nat.primeCounting' 3123000 = 225045 :=
  wheelStep (c3120000) (by decide)

private theorem c3126000 : Nat.primeCounting' 3126000 = 225238 :=
  wheelStep (c3123000) (by decide)

private theorem c3129000 : Nat.primeCounting' 3129000 = 225442 :=
  wheelStep (c3126000) (by decide)

private theorem c3132000 : Nat.primeCounting' 3132000 = 225651 :=
  wheelStep (c3129000) (by decide)

private theorem c3135000 : Nat.primeCounting' 3135000 = 225844 :=
  wheelStep (c3132000) (by decide)

private theorem c3138000 : Nat.primeCounting' 3138000 = 226038 :=
  wheelStep (c3135000) (by decide)

private theorem c3141000 : Nat.primeCounting' 3141000 = 226234 :=
  wheelStep (c3138000) (by decide)

private theorem c3144000 : Nat.primeCounting' 3144000 = 226428 :=
  wheelStep (c3141000) (by decide)

private theorem c3147000 : Nat.primeCounting' 3147000 = 226631 :=
  wheelStep (c3144000) (by decide)

private theorem c3150000 : Nat.primeCounting' 3150000 = 226835 :=
  wheelStep (c3147000) (by decide)

private theorem c3153000 : Nat.primeCounting' 3153000 = 227044 :=
  wheelStep (c3150000) (by decide)

private theorem c3156000 : Nat.primeCounting' 3156000 = 227247 :=
  wheelStep (c3153000) (by decide)

private theorem c3159000 : Nat.primeCounting' 3159000 = 227444 :=
  wheelStep (c3156000) (by decide)

private theorem c3162000 : Nat.primeCounting' 3162000 = 227635 :=
  wheelStep (c3159000) (by decide)

private theorem c3165000 : Nat.primeCounting' 3165000 = 227840 :=
  wheelStep (c3162000) (by decide)

private theorem c3168000 : Nat.primeCounting' 3168000 = 228056 :=
  wheelStep (c3165000) (by decide)

private theorem c3171000 : Nat.primeCounting' 3171000 = 228246 :=
  wheelStep (c3168000) (by decide)

private theorem c3174000 : Nat.primeCounting' 3174000 = 228459 :=
  wheelStep (c3171000) (by decide)

private theorem c3177000 : Nat.primeCounting' 3177000 = 228653 :=
  wheelStep (c3174000) (by decide)

private theorem c3180000 : Nat.primeCounting' 3180000 = 228843 :=
  wheelStep (c3177000) (by decide)

private theorem c3183000 : Nat.primeCounting' 3183000 = 229051 :=
  wheelStep (c3180000) (by decide)

private theorem c3186000 : Nat.primeCounting' 3186000 = 229256 :=
  wheelStep (c3183000) (by decide)

private theorem c3189000 : Nat.primeCounting' 3189000 = 229460 :=
  wheelStep (c3186000) (by decide)

private theorem c3192000 : Nat.primeCounting' 3192000 = 229664 :=
  wheelStep (c3189000) (by decide)

private theorem c3195000 : Nat.primeCounting' 3195000 = 229868 :=
  wheelStep (c3192000) (by decide)

private theorem c3198000 : Nat.primeCounting' 3198000 = 230071 :=
  wheelStep (c3195000) (by decide)

private theorem c3201000 : Nat.primeCounting' 3201000 = 230285 :=
  wheelStep (c3198000) (by decide)

private theorem c3204000 : Nat.primeCounting' 3204000 = 230499 :=
  wheelStep (c3201000) (by decide)

private theorem c3207000 : Nat.primeCounting' 3207000 = 230689 :=
  wheelStep (c3204000) (by decide)

private theorem c3210000 : Nat.primeCounting' 3210000 = 230895 :=
  wheelStep (c3207000) (by decide)

private theorem c3213000 : Nat.primeCounting' 3213000 = 231103 :=
  wheelStep (c3210000) (by decide)

private theorem c3216000 : Nat.primeCounting' 3216000 = 231301 :=
  wheelStep (c3213000) (by decide)

private theorem c3219000 : Nat.primeCounting' 3219000 = 231511 :=
  wheelStep (c3216000) (by decide)

private theorem c3222000 : Nat.primeCounting' 3222000 = 231705 :=
  wheelStep (c3219000) (by decide)

private theorem c3225000 : Nat.primeCounting' 3225000 = 231905 :=
  wheelStep (c3222000) (by decide)

private theorem c3228000 : Nat.primeCounting' 3228000 = 232108 :=
  wheelStep (c3225000) (by decide)

private theorem c3231000 : Nat.primeCounting' 3231000 = 232304 :=
  wheelStep (c3228000) (by decide)

private theorem c3234000 : Nat.primeCounting' 3234000 = 232515 :=
  wheelStep (c3231000) (by decide)

private theorem c3237000 : Nat.primeCounting' 3237000 = 232723 :=
  wheelStep (c3234000) (by decide)

private theorem c3240000 : Nat.primeCounting' 3240000 = 232928 :=
  wheelStep (c3237000) (by decide)

private theorem c3243000 : Nat.primeCounting' 3243000 = 233115 :=
  wheelStep (c3240000) (by decide)

private theorem c3246000 : Nat.primeCounting' 3246000 = 233311 :=
  wheelStep (c3243000) (by decide)

private theorem c3249000 : Nat.primeCounting' 3249000 = 233512 :=
  wheelStep (c3246000) (by decide)

private theorem c3252000 : Nat.primeCounting' 3252000 = 233714 :=
  wheelStep (c3249000) (by decide)

private theorem c3255000 : Nat.primeCounting' 3255000 = 233905 :=
  wheelStep (c3252000) (by decide)

private theorem c3258000 : Nat.primeCounting' 3258000 = 234104 :=
  wheelStep (c3255000) (by decide)

private theorem c3261000 : Nat.primeCounting' 3261000 = 234320 :=
  wheelStep (c3258000) (by decide)

private theorem c3264000 : Nat.primeCounting' 3264000 = 234512 :=
  wheelStep (c3261000) (by decide)

private theorem c3267000 : Nat.primeCounting' 3267000 = 234715 :=
  wheelStep (c3264000) (by decide)

private theorem c3270000 : Nat.primeCounting' 3270000 = 234916 :=
  wheelStep (c3267000) (by decide)

private theorem c3273000 : Nat.primeCounting' 3273000 = 235110 :=
  wheelStep (c3270000) (by decide)

private theorem c3276000 : Nat.primeCounting' 3276000 = 235316 :=
  wheelStep (c3273000) (by decide)

private theorem c3279000 : Nat.primeCounting' 3279000 = 235536 :=
  wheelStep (c3276000) (by decide)

private theorem c3282000 : Nat.primeCounting' 3282000 = 235715 :=
  wheelStep (c3279000) (by decide)

private theorem c3285000 : Nat.primeCounting' 3285000 = 235917 :=
  wheelStep (c3282000) (by decide)

private theorem c3288000 : Nat.primeCounting' 3288000 = 236116 :=
  wheelStep (c3285000) (by decide)

private theorem c3291000 : Nat.primeCounting' 3291000 = 236324 :=
  wheelStep (c3288000) (by decide)

private theorem c3294000 : Nat.primeCounting' 3294000 = 236515 :=
  wheelStep (c3291000) (by decide)

private theorem c3297000 : Nat.primeCounting' 3297000 = 236709 :=
  wheelStep (c3294000) (by decide)

private theorem c3300000 : Nat.primeCounting' 3300000 = 236900 :=
  wheelStep (c3297000) (by decide)

private theorem c3303000 : Nat.primeCounting' 3303000 = 237090 :=
  wheelStep (c3300000) (by decide)

private theorem c3306000 : Nat.primeCounting' 3306000 = 237296 :=
  wheelStep (c3303000) (by decide)

private theorem c3309000 : Nat.primeCounting' 3309000 = 237501 :=
  wheelStep (c3306000) (by decide)

private theorem c3312000 : Nat.primeCounting' 3312000 = 237709 :=
  wheelStep (c3309000) (by decide)

private theorem c3315000 : Nat.primeCounting' 3315000 = 237906 :=
  wheelStep (c3312000) (by decide)

private theorem c3318000 : Nat.primeCounting' 3318000 = 238102 :=
  wheelStep (c3315000) (by decide)

private theorem c3321000 : Nat.primeCounting' 3321000 = 238293 :=
  wheelStep (c3318000) (by decide)

private theorem c3324000 : Nat.primeCounting' 3324000 = 238491 :=
  wheelStep (c3321000) (by decide)

private theorem c3327000 : Nat.primeCounting' 3327000 = 238705 :=
  wheelStep (c3324000) (by decide)

private theorem c3330000 : Nat.primeCounting' 3330000 = 238910 :=
  wheelStep (c3327000) (by decide)

private theorem c3333000 : Nat.primeCounting' 3333000 = 239092 :=
  wheelStep (c3330000) (by decide)

private theorem c3336000 : Nat.primeCounting' 3336000 = 239290 :=
  wheelStep (c3333000) (by decide)

private theorem c3339000 : Nat.primeCounting' 3339000 = 239489 :=
  wheelStep (c3336000) (by decide)

private theorem c3342000 : Nat.primeCounting' 3342000 = 239699 :=
  wheelStep (c3339000) (by decide)

private theorem c3345000 : Nat.primeCounting' 3345000 = 239898 :=
  wheelStep (c3342000) (by decide)

private theorem c3348000 : Nat.primeCounting' 3348000 = 240092 :=
  wheelStep (c3345000) (by decide)

private theorem c3351000 : Nat.primeCounting' 3351000 = 240299 :=
  wheelStep (c3348000) (by decide)

private theorem c3354000 : Nat.primeCounting' 3354000 = 240480 :=
  wheelStep (c3351000) (by decide)

private theorem c3357000 : Nat.primeCounting' 3357000 = 240673 :=
  wheelStep (c3354000) (by decide)

private theorem c3360000 : Nat.primeCounting' 3360000 = 240853 :=
  wheelStep (c3357000) (by decide)

private theorem c3363000 : Nat.primeCounting' 3363000 = 241041 :=
  wheelStep (c3360000) (by decide)

private theorem c3366000 : Nat.primeCounting' 3366000 = 241263 :=
  wheelStep (c3363000) (by decide)

private theorem c3369000 : Nat.primeCounting' 3369000 = 241468 :=
  wheelStep (c3366000) (by decide)

private theorem c3372000 : Nat.primeCounting' 3372000 = 241673 :=
  wheelStep (c3369000) (by decide)

private theorem c3375000 : Nat.primeCounting' 3375000 = 241867 :=
  wheelStep (c3372000) (by decide)

private theorem c3378000 : Nat.primeCounting' 3378000 = 242075 :=
  wheelStep (c3375000) (by decide)

private theorem c3381000 : Nat.primeCounting' 3381000 = 242274 :=
  wheelStep (c3378000) (by decide)

private theorem c3384000 : Nat.primeCounting' 3384000 = 242469 :=
  wheelStep (c3381000) (by decide)

private theorem c3387000 : Nat.primeCounting' 3387000 = 242676 :=
  wheelStep (c3384000) (by decide)

private theorem c3390000 : Nat.primeCounting' 3390000 = 242877 :=
  wheelStep (c3387000) (by decide)

private theorem c3393000 : Nat.primeCounting' 3393000 = 243067 :=
  wheelStep (c3390000) (by decide)

private theorem c3396000 : Nat.primeCounting' 3396000 = 243274 :=
  wheelStep (c3393000) (by decide)

private theorem c3399000 : Nat.primeCounting' 3399000 = 243474 :=
  wheelStep (c3396000) (by decide)

private theorem c3402000 : Nat.primeCounting' 3402000 = 243674 :=
  wheelStep (c3399000) (by decide)

private theorem c3405000 : Nat.primeCounting' 3405000 = 243892 :=
  wheelStep (c3402000) (by decide)

private theorem c3408000 : Nat.primeCounting' 3408000 = 244077 :=
  wheelStep (c3405000) (by decide)

private theorem c3411000 : Nat.primeCounting' 3411000 = 244287 :=
  wheelStep (c3408000) (by decide)

private theorem c3414000 : Nat.primeCounting' 3414000 = 244493 :=
  wheelStep (c3411000) (by decide)

private theorem c3417000 : Nat.primeCounting' 3417000 = 244688 :=
  wheelStep (c3414000) (by decide)

private theorem c3420000 : Nat.primeCounting' 3420000 = 244882 :=
  wheelStep (c3417000) (by decide)

private theorem c3423000 : Nat.primeCounting' 3423000 = 245082 :=
  wheelStep (c3420000) (by decide)

private theorem c3426000 : Nat.primeCounting' 3426000 = 245285 :=
  wheelStep (c3423000) (by decide)

private theorem c3429000 : Nat.primeCounting' 3429000 = 245490 :=
  wheelStep (c3426000) (by decide)

private theorem c3432000 : Nat.primeCounting' 3432000 = 245684 :=
  wheelStep (c3429000) (by decide)

private theorem c3435000 : Nat.primeCounting' 3435000 = 245886 :=
  wheelStep (c3432000) (by decide)

private theorem c3438000 : Nat.primeCounting' 3438000 = 246102 :=
  wheelStep (c3435000) (by decide)

private theorem c3441000 : Nat.primeCounting' 3441000 = 246301 :=
  wheelStep (c3438000) (by decide)

private theorem c3444000 : Nat.primeCounting' 3444000 = 246509 :=
  wheelStep (c3441000) (by decide)

private theorem c3447000 : Nat.primeCounting' 3447000 = 246706 :=
  wheelStep (c3444000) (by decide)

private theorem c3450000 : Nat.primeCounting' 3450000 = 246909 :=
  wheelStep (c3447000) (by decide)

private theorem c3453000 : Nat.primeCounting' 3453000 = 247099 :=
  wheelStep (c3450000) (by decide)

private theorem c3456000 : Nat.primeCounting' 3456000 = 247302 :=
  wheelStep (c3453000) (by decide)

private theorem c3459000 : Nat.primeCounting' 3459000 = 247498 :=
  wheelStep (c3456000) (by decide)

private theorem c3462000 : Nat.primeCounting' 3462000 = 247685 :=
  wheelStep (c3459000) (by decide)

private theorem c3465000 : Nat.primeCounting' 3465000 = 247872 :=
  wheelStep (c3462000) (by decide)

private theorem c3468000 : Nat.primeCounting' 3468000 = 248073 :=
  wheelStep (c3465000) (by decide)

private theorem c3471000 : Nat.primeCounting' 3471000 = 248270 :=
  wheelStep (c3468000) (by decide)

private theorem c3474000 : Nat.primeCounting' 3474000 = 248471 :=
  wheelStep (c3471000) (by decide)

private theorem c3477000 : Nat.primeCounting' 3477000 = 248652 :=
  wheelStep (c3474000) (by decide)

private theorem c3480000 : Nat.primeCounting' 3480000 = 248846 :=
  wheelStep (c3477000) (by decide)

private theorem c3483000 : Nat.primeCounting' 3483000 = 249033 :=
  wheelStep (c3480000) (by decide)

private theorem c3486000 : Nat.primeCounting' 3486000 = 249224 :=
  wheelStep (c3483000) (by decide)

private theorem c3489000 : Nat.primeCounting' 3489000 = 249417 :=
  wheelStep (c3486000) (by decide)

private theorem c3492000 : Nat.primeCounting' 3492000 = 249620 :=
  wheelStep (c3489000) (by decide)

private theorem c3495000 : Nat.primeCounting' 3495000 = 249827 :=
  wheelStep (c3492000) (by decide)

private theorem c3498000 : Nat.primeCounting' 3498000 = 250010 :=
  wheelStep (c3495000) (by decide)

private theorem c3501000 : Nat.primeCounting' 3501000 = 250206 :=
  wheelStep (c3498000) (by decide)

private theorem c3504000 : Nat.primeCounting' 3504000 = 250411 :=
  wheelStep (c3501000) (by decide)

private theorem c3507000 : Nat.primeCounting' 3507000 = 250603 :=
  wheelStep (c3504000) (by decide)

private theorem c3510000 : Nat.primeCounting' 3510000 = 250801 :=
  wheelStep (c3507000) (by decide)

private theorem c3513000 : Nat.primeCounting' 3513000 = 251009 :=
  wheelStep (c3510000) (by decide)

private theorem c3516000 : Nat.primeCounting' 3516000 = 251207 :=
  wheelStep (c3513000) (by decide)

private theorem c3519000 : Nat.primeCounting' 3519000 = 251391 :=
  wheelStep (c3516000) (by decide)

private theorem c3522000 : Nat.primeCounting' 3522000 = 251592 :=
  wheelStep (c3519000) (by decide)

private theorem c3525000 : Nat.primeCounting' 3525000 = 251783 :=
  wheelStep (c3522000) (by decide)

private theorem c3528000 : Nat.primeCounting' 3528000 = 251964 :=
  wheelStep (c3525000) (by decide)

private theorem c3531000 : Nat.primeCounting' 3531000 = 252159 :=
  wheelStep (c3528000) (by decide)

private theorem c3534000 : Nat.primeCounting' 3534000 = 252370 :=
  wheelStep (c3531000) (by decide)

private theorem c3537000 : Nat.primeCounting' 3537000 = 252572 :=
  wheelStep (c3534000) (by decide)

private theorem c3540000 : Nat.primeCounting' 3540000 = 252757 :=
  wheelStep (c3537000) (by decide)

private theorem c3543000 : Nat.primeCounting' 3543000 = 252950 :=
  wheelStep (c3540000) (by decide)

private theorem c3546000 : Nat.primeCounting' 3546000 = 253145 :=
  wheelStep (c3543000) (by decide)

private theorem c3549000 : Nat.primeCounting' 3549000 = 253351 :=
  wheelStep (c3546000) (by decide)

private theorem c3552000 : Nat.primeCounting' 3552000 = 253541 :=
  wheelStep (c3549000) (by decide)

private theorem c3555000 : Nat.primeCounting' 3555000 = 253732 :=
  wheelStep (c3552000) (by decide)

private theorem c3558000 : Nat.primeCounting' 3558000 = 253941 :=
  wheelStep (c3555000) (by decide)

private theorem c3561000 : Nat.primeCounting' 3561000 = 254142 :=
  wheelStep (c3558000) (by decide)

private theorem c3564000 : Nat.primeCounting' 3564000 = 254340 :=
  wheelStep (c3561000) (by decide)

private theorem c3567000 : Nat.primeCounting' 3567000 = 254541 :=
  wheelStep (c3564000) (by decide)

private theorem c3570000 : Nat.primeCounting' 3570000 = 254750 :=
  wheelStep (c3567000) (by decide)

private theorem c3573000 : Nat.primeCounting' 3573000 = 254940 :=
  wheelStep (c3570000) (by decide)

private theorem c3576000 : Nat.primeCounting' 3576000 = 255136 :=
  wheelStep (c3573000) (by decide)

private theorem c3579000 : Nat.primeCounting' 3579000 = 255333 :=
  wheelStep (c3576000) (by decide)

private theorem c3582000 : Nat.primeCounting' 3582000 = 255527 :=
  wheelStep (c3579000) (by decide)

private theorem c3585000 : Nat.primeCounting' 3585000 = 255726 :=
  wheelStep (c3582000) (by decide)

private theorem c3588000 : Nat.primeCounting' 3588000 = 255937 :=
  wheelStep (c3585000) (by decide)

private theorem c3591000 : Nat.primeCounting' 3591000 = 256131 :=
  wheelStep (c3588000) (by decide)

private theorem c3594000 : Nat.primeCounting' 3594000 = 256314 :=
  wheelStep (c3591000) (by decide)

private theorem c3597000 : Nat.primeCounting' 3597000 = 256518 :=
  wheelStep (c3594000) (by decide)

private theorem c3600000 : Nat.primeCounting' 3600000 = 256726 :=
  wheelStep (c3597000) (by decide)

private theorem c3603000 : Nat.primeCounting' 3603000 = 256932 :=
  wheelStep (c3600000) (by decide)

private theorem c3606000 : Nat.primeCounting' 3606000 = 257134 :=
  wheelStep (c3603000) (by decide)

private theorem c3609000 : Nat.primeCounting' 3609000 = 257342 :=
  wheelStep (c3606000) (by decide)

private theorem c3612000 : Nat.primeCounting' 3612000 = 257545 :=
  wheelStep (c3609000) (by decide)

private theorem c3615000 : Nat.primeCounting' 3615000 = 257765 :=
  wheelStep (c3612000) (by decide)

private theorem c3618000 : Nat.primeCounting' 3618000 = 257964 :=
  wheelStep (c3615000) (by decide)

private theorem c3621000 : Nat.primeCounting' 3621000 = 258154 :=
  wheelStep (c3618000) (by decide)

private theorem c3624000 : Nat.primeCounting' 3624000 = 258369 :=
  wheelStep (c3621000) (by decide)

private theorem c3627000 : Nat.primeCounting' 3627000 = 258573 :=
  wheelStep (c3624000) (by decide)

private theorem c3630000 : Nat.primeCounting' 3630000 = 258774 :=
  wheelStep (c3627000) (by decide)

private theorem c3633000 : Nat.primeCounting' 3633000 = 258973 :=
  wheelStep (c3630000) (by decide)

private theorem c3636000 : Nat.primeCounting' 3636000 = 259165 :=
  wheelStep (c3633000) (by decide)

private theorem c3639000 : Nat.primeCounting' 3639000 = 259355 :=
  wheelStep (c3636000) (by decide)

private theorem c3642000 : Nat.primeCounting' 3642000 = 259564 :=
  wheelStep (c3639000) (by decide)

private theorem c3645000 : Nat.primeCounting' 3645000 = 259745 :=
  wheelStep (c3642000) (by decide)

private theorem c3648000 : Nat.primeCounting' 3648000 = 259943 :=
  wheelStep (c3645000) (by decide)

private theorem c3651000 : Nat.primeCounting' 3651000 = 260132 :=
  wheelStep (c3648000) (by decide)

private theorem c3654000 : Nat.primeCounting' 3654000 = 260307 :=
  wheelStep (c3651000) (by decide)

private theorem c3657000 : Nat.primeCounting' 3657000 = 260516 :=
  wheelStep (c3654000) (by decide)

private theorem c3660000 : Nat.primeCounting' 3660000 = 260714 :=
  wheelStep (c3657000) (by decide)

private theorem c3663000 : Nat.primeCounting' 3663000 = 260909 :=
  wheelStep (c3660000) (by decide)

private theorem c3666000 : Nat.primeCounting' 3666000 = 261111 :=
  wheelStep (c3663000) (by decide)

private theorem c3669000 : Nat.primeCounting' 3669000 = 261307 :=
  wheelStep (c3666000) (by decide)

private theorem c3672000 : Nat.primeCounting' 3672000 = 261507 :=
  wheelStep (c3669000) (by decide)

private theorem c3675000 : Nat.primeCounting' 3675000 = 261714 :=
  wheelStep (c3672000) (by decide)

private theorem c3678000 : Nat.primeCounting' 3678000 = 261928 :=
  wheelStep (c3675000) (by decide)

private theorem c3681000 : Nat.primeCounting' 3681000 = 262134 :=
  wheelStep (c3678000) (by decide)

private theorem c3684000 : Nat.primeCounting' 3684000 = 262320 :=
  wheelStep (c3681000) (by decide)

private theorem c3687000 : Nat.primeCounting' 3687000 = 262522 :=
  wheelStep (c3684000) (by decide)

private theorem c3690000 : Nat.primeCounting' 3690000 = 262716 :=
  wheelStep (c3687000) (by decide)

private theorem c3693000 : Nat.primeCounting' 3693000 = 262917 :=
  wheelStep (c3690000) (by decide)

private theorem c3696000 : Nat.primeCounting' 3696000 = 263125 :=
  wheelStep (c3693000) (by decide)

private theorem c3699000 : Nat.primeCounting' 3699000 = 263327 :=
  wheelStep (c3696000) (by decide)

private theorem c3702000 : Nat.primeCounting' 3702000 = 263531 :=
  wheelStep (c3699000) (by decide)

private theorem c3705000 : Nat.primeCounting' 3705000 = 263730 :=
  wheelStep (c3702000) (by decide)

private theorem c3708000 : Nat.primeCounting' 3708000 = 263921 :=
  wheelStep (c3705000) (by decide)

private theorem c3711000 : Nat.primeCounting' 3711000 = 264106 :=
  wheelStep (c3708000) (by decide)

private theorem c3714000 : Nat.primeCounting' 3714000 = 264317 :=
  wheelStep (c3711000) (by decide)

private theorem c3717000 : Nat.primeCounting' 3717000 = 264512 :=
  wheelStep (c3714000) (by decide)

private theorem c3720000 : Nat.primeCounting' 3720000 = 264723 :=
  wheelStep (c3717000) (by decide)

private theorem c3723000 : Nat.primeCounting' 3723000 = 264917 :=
  wheelStep (c3720000) (by decide)

private theorem c3726000 : Nat.primeCounting' 3726000 = 265122 :=
  wheelStep (c3723000) (by decide)

private theorem c3729000 : Nat.primeCounting' 3729000 = 265332 :=
  wheelStep (c3726000) (by decide)

private theorem c3732000 : Nat.primeCounting' 3732000 = 265548 :=
  wheelStep (c3729000) (by decide)

private theorem c3735000 : Nat.primeCounting' 3735000 = 265734 :=
  wheelStep (c3732000) (by decide)

private theorem c3738000 : Nat.primeCounting' 3738000 = 265943 :=
  wheelStep (c3735000) (by decide)

private theorem c3741000 : Nat.primeCounting' 3741000 = 266126 :=
  wheelStep (c3738000) (by decide)

private theorem c3744000 : Nat.primeCounting' 3744000 = 266321 :=
  wheelStep (c3741000) (by decide)

private theorem c3747000 : Nat.primeCounting' 3747000 = 266515 :=
  wheelStep (c3744000) (by decide)

private theorem c3750000 : Nat.primeCounting' 3750000 = 266717 :=
  wheelStep (c3747000) (by decide)

private theorem c3753000 : Nat.primeCounting' 3753000 = 266925 :=
  wheelStep (c3750000) (by decide)

private theorem c3756000 : Nat.primeCounting' 3756000 = 267118 :=
  wheelStep (c3753000) (by decide)

private theorem c3759000 : Nat.primeCounting' 3759000 = 267322 :=
  wheelStep (c3756000) (by decide)

private theorem c3762000 : Nat.primeCounting' 3762000 = 267497 :=
  wheelStep (c3759000) (by decide)

private theorem c3765000 : Nat.primeCounting' 3765000 = 267682 :=
  wheelStep (c3762000) (by decide)

private theorem c3768000 : Nat.primeCounting' 3768000 = 267889 :=
  wheelStep (c3765000) (by decide)

private theorem c3771000 : Nat.primeCounting' 3771000 = 268078 :=
  wheelStep (c3768000) (by decide)

private theorem c3774000 : Nat.primeCounting' 3774000 = 268268 :=
  wheelStep (c3771000) (by decide)

private theorem c3777000 : Nat.primeCounting' 3777000 = 268466 :=
  wheelStep (c3774000) (by decide)

private theorem c3780000 : Nat.primeCounting' 3780000 = 268671 :=
  wheelStep (c3777000) (by decide)

private theorem c3783000 : Nat.primeCounting' 3783000 = 268870 :=
  wheelStep (c3780000) (by decide)

private theorem c3786000 : Nat.primeCounting' 3786000 = 269068 :=
  wheelStep (c3783000) (by decide)

private theorem c3789000 : Nat.primeCounting' 3789000 = 269263 :=
  wheelStep (c3786000) (by decide)

private theorem c3792000 : Nat.primeCounting' 3792000 = 269457 :=
  wheelStep (c3789000) (by decide)

private theorem c3795000 : Nat.primeCounting' 3795000 = 269645 :=
  wheelStep (c3792000) (by decide)

private theorem c3798000 : Nat.primeCounting' 3798000 = 269845 :=
  wheelStep (c3795000) (by decide)

private theorem c3801000 : Nat.primeCounting' 3801000 = 270048 :=
  wheelStep (c3798000) (by decide)

private theorem c3804000 : Nat.primeCounting' 3804000 = 270246 :=
  wheelStep (c3801000) (by decide)

private theorem c3807000 : Nat.primeCounting' 3807000 = 270453 :=
  wheelStep (c3804000) (by decide)

private theorem c3810000 : Nat.primeCounting' 3810000 = 270643 :=
  wheelStep (c3807000) (by decide)

private theorem c3813000 : Nat.primeCounting' 3813000 = 270850 :=
  wheelStep (c3810000) (by decide)

private theorem c3816000 : Nat.primeCounting' 3816000 = 271058 :=
  wheelStep (c3813000) (by decide)

private theorem c3819000 : Nat.primeCounting' 3819000 = 271263 :=
  wheelStep (c3816000) (by decide)

private theorem c3822000 : Nat.primeCounting' 3822000 = 271467 :=
  wheelStep (c3819000) (by decide)

private theorem c3825000 : Nat.primeCounting' 3825000 = 271664 :=
  wheelStep (c3822000) (by decide)

private theorem c3828000 : Nat.primeCounting' 3828000 = 271853 :=
  wheelStep (c3825000) (by decide)

private theorem c3831000 : Nat.primeCounting' 3831000 = 272070 :=
  wheelStep (c3828000) (by decide)

private theorem c3834000 : Nat.primeCounting' 3834000 = 272253 :=
  wheelStep (c3831000) (by decide)

private theorem c3837000 : Nat.primeCounting' 3837000 = 272445 :=
  wheelStep (c3834000) (by decide)

private theorem c3840000 : Nat.primeCounting' 3840000 = 272645 :=
  wheelStep (c3837000) (by decide)

private theorem c3843000 : Nat.primeCounting' 3843000 = 272858 :=
  wheelStep (c3840000) (by decide)

private theorem c3846000 : Nat.primeCounting' 3846000 = 273052 :=
  wheelStep (c3843000) (by decide)

private theorem c3849000 : Nat.primeCounting' 3849000 = 273256 :=
  wheelStep (c3846000) (by decide)

private theorem c3852000 : Nat.primeCounting' 3852000 = 273443 :=
  wheelStep (c3849000) (by decide)

private theorem c3853305 : Nat.primeCounting' 3853305 = 273529 :=
  pairedStep (c3852000) (by decide)


private theorem block0 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 25) :
    claim n := by
  interval_cases n
  · exact wLower 1 1 0 c2 (by decide)
  · exact wLower 2 1 1 c3 (by decide)
  · exact wLower 3 3 2 c10 (by decide)
  · exact wLower 4 2 2 c9 (by decide)
  · exact wLower 5 2 2 c11 (by decide)
  · exact wLower 6 4 3 c25 (by decide)
  · exact wLower 7 1 2 c8 (by decide)
  · exact wLower 8 1 2 c9 (by decide)
  · exact wLower 9 1 2 c10 (by decide)
  · exact wLower 10 1 2 c11 (by decide)
  · exact wLower 11 5 4 c56 (by decide)
  · exact wLower 12 2 3 c25 (by decide)
  · exact wLower 13 2 3 c27 (by decide)
  · exact wLower 14 2 3 c29 (by decide)
  · exact w 15 28 9 c47 c421 (by decide)
  · exact w 16 34 10 c53 c545 (by decide)
  · exact wLower 17 9 6 c154 (by decide)
  · exact wLower 18 3 4 c55 (by decide)
  · exact wLower 19 3 4 c58 (by decide)
  · exact wLower 20 5 5 c101 (by decide)
  · exact wLower 21 20 9 c421 (by decide)
  · exact wLower 22 7 6 c155 (by decide)
  · exact wLower 23 1 3 c24 (by decide)
  · exact wLower 24 1 3 c25 (by decide)
  · exact wLower 25 1 3 c26 (by decide)

private theorem block1 (n : ℕ) (hl : 26 ≤ n) (hu : n ≤ 50) :
    claim n := by
  interval_cases n
  · exact wLower 26 1 3 c27 (by decide)
  · exact wLower 27 1 3 c28 (by decide)
  · exact wLower 28 1 3 c29 (by decide)
  · exact wLower 29 2 4 c59 (by decide)
  · exact wLower 30 14 9 c421 (by decide)
  · exact wLower 31 5 6 c156 (by decide)
  · exact wLower 32 17 10 c545 (by decide)
  · exact wLower 33 3 5 c100 (by decide)
  · exact wLower 34 16 10 c545 (by decide)
  · exact wLower 35 12 9 c421 (by decide)
  · exact wLower 36 23 12 c829 (by decide)
  · exact wLower 37 18 11 c667 (by decide)
  · exact wLower 38 4 6 c153 (by decide)
  · exact wLower 39 4 6 c157 (by decide)
  · exact wLower 40 30 14 c1201 (by decide)
  · exact w 41 46 17 c179 c1887 (by decide)
  · exact wLower 42 10 9 c421 (by decide)
  · exact w 43 50 18 c191 c2151 (by decide)
  · exact wLower 44 23 13 c1013 (by decide)
  · exact wLower 45 36 16 c1621 (by decide)
  · exact wLower 46 18 12 c829 (by decide)
  · exact wLower 47 40 17 c1881 (by decide)
  · exact wLower 48 14 11 c673 (by decide)
  · exact wLower 49 2 5 c99 (by decide)
  · exact wLower 50 2 5 c101 (by decide)

private theorem block2 (n : ℕ) (hl : 51 ≤ n) (hu : n ≤ 75) :
    claim n := by
  interval_cases n
  · exact wLower 51 3 6 c154 (by decide)
  · exact wLower 52 3 6 c157 (by decide)
  · exact wLower 53 1 4 c54 (by decide)
  · exact wLower 54 1 4 c55 (by decide)
  · exact wLower 55 1 4 c56 (by decide)
  · exact wLower 56 1 4 c57 (by decide)
  · exact wLower 57 1 4 c58 (by decide)
  · exact wLower 58 1 4 c59 (by decide)
  · exact wLower 59 32 17 c1889 (by decide)
  · exact wLower 60 7 9 c421 (by decide)
  · exact wLower 61 11 11 c672 (by decide)
  · exact w 62 68 24 c293 c4217 (by decide)
  · exact wLower 63 19 14 c1198 (by decide)
  · exact w 64 79 26 c311 c5057 (by decide)
  · exact wLower 65 29 17 c1886 (by decide)
  · exact w 66 267 45 c317 c17623 (by decide)
  · exact wLower 67 10 11 c671 (by decide)
  · exact wLower 68 8 10 c545 (by decide)
  · exact wLower 69 12 12 c829 (by decide)
  · exact wLower 70 6 9 c421 (by decide)
  · exact w 71 115 32 c353 c8166 (by decide)
  · exact wLower 72 53 23 c3817 (by decide)
  · exact w 73 185 40 c367 c13506 (by decide)
  · exact wLower 74 9 11 c667 (by decide)
  · exact wLower 75 16 14 c1201 (by decide)

private theorem block3 (n : ℕ) (hl : 76 ≤ n) (hu : n ≤ 100) :
    claim n := by
  interval_cases n
  · exact wLower 76 2 6 c153 (by decide)
  · exact wLower 77 2 6 c155 (by decide)
  · exact wLower 78 2 6 c157 (by decide)
  · exact wLower 79 64 26 c5057 (by decide)
  · exact wLower 80 15 14 c1201 (by decide)
  · exact wLower 81 20 16 c1621 (by decide)
  · exact wLower 82 23 17 c1887 (by decide)
  · exact wLower 83 8 11 c665 (by decide)
  · exact wLower 84 5 9 c421 (by decide)
  · exact w 85 142 38 c439 c12071 (by decide)
  · exact wLower 86 25 18 c2151 (by decide)
  · exact w 87 280 52 c449 c24361 (by decide)
  · exact w 88 137 38 c457 c12057 (by decide)
  · exact w 89 161 41 c461 c14330 (by decide)
  · exact wLower 90 18 16 c1621 (by decide)
  · exact wLower 91 6 10 c547 (by decide)
  · exact wLower 92 9 12 c829 (by decide)
  · exact wLower 93 41 23 c3814 (by decide)
  · exact wLower 94 20 17 c1881 (by decide)
  · exact wLower 95 7 11 c666 (by decide)
  · exact wLower 96 7 11 c673 (by decide)
  · exact wLower 97 1 5 c98 (by decide)
  · exact wLower 98 1 5 c99 (by decide)
  · exact wLower 99 1 5 c100 (by decide)
  · exact wLower 100 1 5 c101 (by decide)

private theorem block4 (n : ℕ) (hl : 101 ≤ n) (hu : n ≤ 125) :
    claim n := by
  interval_cases n
  · exact wLower 101 10 13 c1011 (by decide)
  · exact wLower 102 14 15 c1429 (by decide)
  · exact wLower 103 37 23 c3812 (by decide)
  · exact wLower 104 3 8 c313 (by decide)
  · exact wLower 105 4 9 c421 (by decide)
  · exact wLower 106 23 19 c2439 (by decide)
  · exact w 107 134 41 c587 c14339 (by decide)
  · exact wLower 108 15 16 c1621 (by decide)
  · exact wLower 109 5 10 c546 (by decide)
  · exact wLower 110 59 29 c6491 (by decide)
  · exact wLower 111 6 11 c667 (by decide)
  · exact wLower 112 6 11 c673 (by decide)
  · exact wLower 113 19 18 c2148 (by decide)
  · exact wLower 114 2 7 c229 (by decide)
  · exact wLower 115 48 27 c5521 (by decide)
  · exact wLower 116 104 38 c12065 (by decide)
  · exact wLower 117 36 24 c4213 (by decide)
  · exact wLower 118 16 17 c1889 (by decide)
  · exact wLower 119 12 15 c1429 (by decide)
  · exact wLower 120 10 14 c1201 (by decide)
  · exact w 121 238 56 c661 c28799 (by decide)
  · exact wLower 122 20 19 c2441 (by decide)
  · exact wLower 123 31 23 c3814 (by decide)
  · exact wLower 124 34 24 c4217 (by decide)
  · exact wLower 125 56 30 c7001 (by decide)

private theorem block5 (n : ℕ) (hl : 126 ≤ n) (hu : n ≤ 150) :
    claim n := by
  interval_cases n
  · exact w 126 133 44 c701 c16759 (by decide)
  · exact wLower 127 30 23 c3811 (by decide)
  · exact wLower 128 112 41 c14337 (by decide)
  · exact wLower 129 77 35 c9934 (by decide)
  · exact w 130 354 69 c733 c46021 (by decide)
  · exact wLower 131 92 38 c12053 (by decide)
  · exact w 132 140 46 c743 c18481 (by decide)
  · exact wLower 133 5 11 c666 (by decide)
  · exact wLower 134 5 11 c671 (by decide)
  · exact wLower 135 12 16 c1621 (by decide)
  · exact wLower 136 4 10 c545 (by decide)
  · exact wLower 137 88 38 c12057 (by decide)
  · exact wLower 138 6 12 c829 (by decide)
  · exact w 139 309 67 c797 c42952 (by decide)
  · exact wLower 140 3 9 c421 (by decide)
  · exact wLower 141 27 23 c3808 (by decide)
  · exact wLower 142 70 35 c9941 (by decide)
  · exact wLower 143 15 18 c2146 (by decide)
  · exact wLower 144 69 35 c9937 (by decide)
  · exact wLower 145 13 17 c1886 (by decide)
  · exact w 146 153 50 c839 c22339 (by decide)
  · exact wLower 147 21 21 c3088 (by decide)
  · exact wLower 148 119 45 c17613 (by decide)
  · exact wLower 149 76 37 c11325 (by decide)
  · exact wLower 150 8 14 c1201 (by decide)

private theorem block6 (n : ℕ) (hl : 151 ≤ n) (hu : n ≤ 175) :
    claim n := by
  interval_cases n
  · exact wLower 151 1 6 c152 (by decide)
  · exact wLower 152 1 6 c153 (by decide)
  · exact wLower 153 1 6 c154 (by decide)
  · exact wLower 154 1 6 c155 (by decide)
  · exact wLower 155 1 6 c156 (by decide)
  · exact wLower 156 1 6 c157 (by decide)
  · exact wLower 157 12 17 c1885 (by decide)
  · exact wLower 158 32 26 c5057 (by decide)
  · exact wLower 159 24 23 c3817 (by decide)
  · exact w 160 180 56 c941 c28801 (by decide)
  · exact wLower 161 89 41 c14330 (by decide)
  · exact wLower 162 10 16 c1621 (by decide)
  · exact wLower 163 31 26 c5054 (by decide)
  · exact w 164 570 95 c971 c93481 (by decide)
  · exact wLower 165 13 18 c2146 (by decide)
  · exact wLower 166 4 11 c665 (by decide)
  · exact wLower 167 4 11 c669 (by decide)
  · exact wLower 168 4 11 c673 (by decide)
  · exact wLower 169 67 37 c11324 (by decide)
  · exact wLower 170 71 38 c12071 (by decide)
  · exact wLower 171 7 14 c1198 (by decide)
  · exact w 172 322 75 c1021 c55385 (by decide)
  · exact wLower 173 22 23 c3807 (by decide)
  · exact wLower 174 140 52 c24361 (by decide)
  · exact wLower 175 40 30 c7001 (by decide)

private theorem block7 (n : ℕ) (hl : 176 ≤ n) (hu : n ≤ 200) :
    claim n := by
  interval_cases n
  · exact wLower 176 105 46 c18481 (by decide)
  · exact wLower 177 64 37 c11329 (by decide)
  · exact wLower 178 99 45 c17623 (by decide)
  · exact wLower 179 12 18 c2149 (by decide)
  · exact wLower 180 9 16 c1621 (by decide)
  · exact wLower 181 3 10 c544 (by decide)
  · exact wLower 182 3 10 c547 (by decide)
  · exact wLower 183 15 20 c2746 (by decide)
  · exact wLower 184 30 27 c5521 (by decide)
  · exact wLower 185 73 40 c13506 (by decide)
  · exact wLower 186 120 50 c22321 (by decide)
  · exact wLower 187 154 56 c28799 (by decide)
  · exact wLower 188 10 17 c1881 (by decide)
  · exact wLower 189 159 57 c30052 (by decide)
  · exact wLower 190 46 33 c8741 (by decide)
  · exact wLower 191 20 23 c3821 (by decide)
  · exact wLower 192 59 37 c11329 (by decide)
  · exact wLower 193 16 21 c3089 (by decide)
  · exact wLower 194 115 50 c22311 (by decide)
  · exact wLower 195 11 18 c2146 (by decide)
  · exact wLower 196 14 20 c2745 (by decide)
  · exact wLower 197 177 61 c34870 (by decide)
  · exact wLower 198 89 45 c17623 (by decide)
  · exact wLower 199 6 14 c1195 (by decide)
  · exact wLower 200 6 14 c1201 (by decide)

private theorem block8 (n : ℕ) (hl : 201 ≤ n) (hu : n ≤ 225) :
    claim n := by
  interval_cases n
  · exact wLower 201 19 23 c3820 (by decide)
  · exact wLower 202 5 13 c1011 (by decide)
  · exact wLower 203 91 46 c18474 (by decide)
  · exact wLower 204 7 15 c1429 (by decide)
  · exact wLower 205 95 47 c19476 (by decide)
  · exact wLower 206 99 48 c20395 (by decide)
  · exact wLower 207 4 12 c829 (by decide)
  · exact wLower 208 58 38 c12065 (by decide)
  · exact wLower 209 9 17 c1882 (by decide)
  · exact wLower 210 2 9 c421 (by decide)
  · exact wLower 211 13 20 c2744 (by decide)
  · exact wLower 212 18 23 c3817 (by decide)
  · exact w 213 216 69 c1303 c46009 (by decide)
  · exact wLower 214 67 41 c14339 (by decide)
  · exact wLower 215 10 18 c2151 (by decide)
  · exact wLower 216 46 35 c9937 (by decide)
  · exact wLower 217 94 48 c20399 (by decide)
  · exact wLower 218 197 67 c42947 (by decide)
  · exact wLower 219 102 50 c22339 (by decide)
  · exact wLower 220 84 46 c18481 (by decide)
  · exact wLower 221 3 11 c664 (by decide)
  · exact wLower 222 3 11 c667 (by decide)
  · exact wLower 223 3 11 c670 (by decide)
  · exact wLower 224 3 11 c673 (by decide)
  · exact wLower 225 60 40 c13501 (by decide)

private theorem block9 (n : ℕ) (hl : 226 ≤ n) (hu : n ≤ 250) :
    claim n := by
  interval_cases n
  · exact wLower 226 133 57 c30059 (by decide)
  · exact wLower 227 1 7 c228 (by decide)
  · exact wLower 228 1 7 c229 (by decide)
  · exact wLower 229 12 20 c2749 (by decide)
  · exact wLower 230 24 27 c5521 (by decide)
  · exact wLower 231 43 35 c9934 (by decide)
  · exact wLower 232 52 38 c12065 (by decide)
  · exact wLower 233 129 57 c30058 (by decide)
  · exact wLower 234 18 24 c4213 (by decide)
  · exact wLower 235 8 17 c1881 (by decide)
  · exact wLower 236 8 17 c1889 (by decide)
  · exact wLower 237 57 40 c13510 (by decide)
  · exact wLower 238 6 15 c1429 (by decide)
  · exact wLower 239 5 14 c1196 (by decide)
  · exact wLower 240 5 14 c1201 (by decide)
  · exact wLower 241 47 37 c11328 (by decide)
  · exact wLower 242 119 56 c28799 (by decide)
  · exact wLower 243 59 41 c14338 (by decide)
  · exact wLower 244 10 19 c2441 (by decide)
  · exact wLower 245 194 70 c47531 (by decide)
  · exact wLower 246 49 38 c12055 (by decide)
  · exact w 247 634 120 c1567 c156599 (by decide)
  · exact wLower 248 17 24 c4217 (by decide)
  · exact wLower 249 135 60 c33616 (by decide)
  · exact wLower 250 28 30 c7001 (by decide)

private theorem block10 (n : ℕ) (hl : 251 ≤ n) (hu : n ≤ 275) :
    claim n := by
  interval_cases n
  · exact wLower 251 89 50 c22340 (by decide)
  · exact wLower 252 226 76 c56953 (by decide)
  · exact wLower 253 4 13 c1013 (by decide)
  · exact wLower 254 15 23 c3811 (by decide)
  · exact wLower 255 50 39 c12751 (by decide)
  · exact wLower 256 56 41 c14337 (by decide)
  · exact wLower 257 12 21 c3085 (by decide)
  · exact wLower 258 103 54 c26575 (by decide)
  · exact wLower 259 68 45 c17613 (by decide)
  · exact wLower 260 177 69 c46021 (by decide)
  · exact wLower 261 149 64 c38890 (by decide)
  · exact wLower 262 46 38 c12053 (by decide)
  · exact wLower 263 67 45 c17622 (by decide)
  · exact wLower 264 70 46 c18481 (by decide)
  · exact wLower 265 57 42 c15106 (by decide)
  · exact wLower 266 19 26 c5055 (by decide)
  · exact wLower 267 66 45 c17623 (by decide)
  · exact wLower 268 8 18 c2145 (by decide)
  · exact wLower 269 7 17 c1884 (by decide)
  · exact wLower 270 6 16 c1621 (by decide)
  · exact wLower 271 2 10 c543 (by decide)
  · exact wLower 272 2 10 c545 (by decide)
  · exact wLower 273 2 10 c547 (by decide)
  · exact wLower 274 44 38 c12057 (by decide)
  · exact w 275 317 92 c1777 c87176 (by decide)

private theorem block11 (n : ℕ) (hl : 276 ≤ n) (hu : n ≤ 300) :
    claim n := by
  interval_cases n
  · exact wLower 276 3 12 c829 (by decide)
  · exact wLower 277 194 74 c53739 (by decide)
  · exact w 278 1355 179 c1789 c376691 (by decide)
  · exact wLower 279 80 50 c22321 (by decide)
  · exact wLower 280 25 30 c7001 (by decide)
  · exact wLower 281 15 24 c4216 (by decide)
  · exact wLower 282 23 29 c6487 (by decide)
  · exact wLower 283 90 53 c25471 (by decide)
  · exact wLower 284 35 35 c9941 (by decide)
  · exact wLower 285 53 42 c15106 (by decide)
  · exact wLower 286 78 50 c22309 (by decide)
  · exact wLower 287 42 38 c12055 (by decide)
  · exact wLower 288 81 51 c23329 (by decide)
  · exact wLower 289 92 54 c26589 (by decide)
  · exact wLower 290 77 50 c22331 (by decide)
  · exact w 291 709 136 c1901 c206320 (by decide)
  · exact wLower 292 95 55 c27741 (by decide)
  · exact wLower 293 13 23 c3810 (by decide)
  · exact wLower 294 41 38 c12055 (by decide)
  · exact wLower 295 22 29 c6491 (by decide)
  · exact w 296 323 96 c1949 c95609 (by decide)
  · exact wLower 297 181 74 c53758 (by decide)
  · exact wLower 298 38 37 c11325 (by decide)
  · exact wLower 299 4 14 c1197 (by decide)
  · exact wLower 300 4 14 c1201 (by decide)

private theorem block12 (n : ℕ) (hl : 301 ≤ n) (hu : n ≤ 325) :
    claim n := by
  interval_cases n
  · exact wLower 301 14 24 c4215 (by decide)
  · exact wLower 302 88 54 c26577 (by decide)
  · exact wLower 303 25 31 c7576 (by decide)
  · exact w 304 376 104 c2003 c114305 (by decide)
  · exact wLower 305 8 19 c2441 (by decide)
  · exact wLower 306 37 37 c11323 (by decide)
  · exact wLower 307 7 18 c2150 (by decide)
  · exact wLower 308 60 46 c18481 (by decide)
  · exact wLower 309 21 29 c6490 (by decide)
  · exact wLower 310 72 50 c22321 (by decide)
  · exact wLower 311 1 8 c312 (by decide)
  · exact wLower 312 1 8 c313 (by decide)
  · exact wLower 313 59 46 c18468 (by decide)
  · exact wLower 314 6 17 c1885 (by decide)
  · exact wLower 315 115 62 c36226 (by decide)
  · exact wLower 316 16 26 c5057 (by decide)
  · exact wLower 317 12 23 c3805 (by decide)
  · exact wLower 318 12 23 c3817 (by decide)
  · exact wLower 319 70 50 c22331 (by decide)
  · exact wLower 320 90 56 c28801 (by decide)
  · exact w 321 411 111 c2131 c131932 (by decide)
  · exact wLower 322 172 75 c55385 (by decide)
  · exact wLower 323 296 96 c95609 (by decide)
  · exact wLower 324 5 16 c1621 (by decide)
  · exact w 325 764 148 c2153 c248301 (by decide)

private theorem block13 (n : ℕ) (hl : 326 ≤ n) (hu : n ≤ 350) :
    claim n := by
  interval_cases n
  · exact wLower 326 37 38 c12063 (by decide)
  · exact wLower 327 39 39 c12754 (by decide)
  · exact wLower 328 285 95 c93481 (by decide)
  · exact wLower 329 62 48 c20399 (by decide)
  · exact wLower 330 56 46 c18481 (by decide)
  · exact wLower 331 2 11 c663 (by decide)
  · exact wLower 332 2 11 c665 (by decide)
  · exact wLower 333 2 11 c667 (by decide)
  · exact wLower 334 2 11 c669 (by decide)
  · exact wLower 335 2 11 c671 (by decide)
  · exact wLower 336 2 11 c673 (by decide)
  · exact wLower 337 3 13 c1012 (by decide)
  · exact wLower 338 66 50 c22309 (by decide)
  · exact wLower 339 168 76 c56953 (by decide)
  · exact w 340 568 132 c2287 c193121 (by decide)
  · exact wLower 341 114 64 c38875 (by decide)
  · exact wLower 342 49 44 c16759 (by decide)
  · exact wLower 343 8 20 c2745 (by decide)
  · exact wLower 344 161 75 c55385 (by decide)
  · exact wLower 345 16 27 c5521 (by decide)
  · exact wLower 346 11 23 c3807 (by decide)
  · exact wLower 347 11 23 c3818 (by decide)
  · exact wLower 348 70 52 c24361 (by decide)
  · exact wLower 349 48 44 c16753 (by decide)
  · exact wLower 350 20 30 c7001 (by decide)

private theorem block14 (n : ℕ) (hl : 351 ≤ n) (hu : n ≤ 375) :
    claim n := by
  interval_cases n
  · exact wLower 351 12 24 c4213 (by decide)
  · exact wLower 352 122 67 c42945 (by decide)
  · exact wLower 353 166 77 c58599 (by decide)
  · exact wLower 354 32 37 c11329 (by decide)
  · exact wLower 355 23 32 c8166 (by decide)
  · exact wLower 356 125 68 c44501 (by decide)
  · exact wLower 357 4 15 c1429 (by decide)
  · exact wLower 358 6 18 c2149 (by decide)
  · exact wLower 359 116 66 c41645 (by decide)
  · exact wLower 360 62 50 c22321 (by decide)
  · exact wLower 361 14 26 c5055 (by decide)
  · exact wLower 362 51 46 c18463 (by decide)
  · exact w 363 532 132 c2447 c193117 (by decide)
  · exact wLower 364 118 67 c42953 (by decide)
  · exact wLower 365 37 40 c13506 (by decide)
  · exact wLower 366 61 50 c22327 (by decide)
  · exact wLower 367 48 45 c17617 (by decide)
  · exact wLower 368 15 27 c5521 (by decide)
  · exact wLower 369 198 85 c73063 (by decide)
  · exact w 370 480 127 c2531 c177601 (by decide)
  · exact wLower 371 22 32 c8163 (by decide)
  · exact wLower 372 60 50 c22321 (by decide)
  · exact wLower 373 228 91 c85045 (by decide)
  · exact wLower 374 77 56 c28799 (by decide)
  · exact wLower 375 34 39 c12751 (by decide)

private theorem block15 (n : ℕ) (hl : 376 ≤ n) (hu : n ≤ 400) :
    claim n := by
  interval_cases n
  · exact wLower 376 5 17 c1881 (by decide)
  · exact wLower 377 5 17 c1886 (by decide)
  · exact wLower 378 155 77 c58591 (by decide)
  · exact wLower 379 76 56 c28805 (by decide)
  · exact wLower 380 23 33 c8741 (by decide)
  · exact wLower 381 10 23 c3811 (by decide)
  · exact wLower 382 10 23 c3821 (by decide)
  · exact wLower 383 11 24 c4214 (by decide)
  · exact wLower 384 75 56 c28801 (by decide)
  · exact wLower 385 48 46 c18481 (by decide)
  · exact wLower 386 8 21 c3089 (by decide)
  · exact w 387 499 132 c2671 c193114 (by decide)
  · exact wLower 388 151 77 c58589 (by decide)
  · exact wLower 389 13 26 c5058 (by decide)
  · exact wLower 390 118 69 c46021 (by decide)
  · exact wLower 391 68 54 c26589 (by decide)
  · exact wLower 392 7 20 c2745 (by decide)
  · exact wLower 393 47 46 c18472 (by decide)
  · exact wLower 394 109 67 c42947 (by decide)
  · exact wLower 395 334 111 c131931 (by decide)
  · exact wLower 396 180 84 c71281 (by decide)
  · exact wLower 397 40 43 c15881 (by decide)
  · exact wLower 398 3 14 c1195 (by decide)
  · exact wLower 399 3 14 c1198 (by decide)
  · exact wLower 400 3 14 c1201 (by decide)

private theorem block16 (n : ℕ) (hl : 401 ≤ n) (hu : n ≤ 425) :
    claim n := by
  interval_cases n
  · exact wLower 401 134 74 c53735 (by decide)
  · exact wLower 402 30 38 c12061 (by decide)
  · exact wLower 403 163 81 c65690 (by decide)
  · exact wLower 404 133 74 c53733 (by decide)
  · exact wLower 405 4 16 c1621 (by decide)
  · exact wLower 406 55 50 c22331 (by decide)
  · exact wLower 407 89 62 c36224 (by decide)
  · exact wLower 408 161 81 c65689 (by decide)
  · exact wLower 409 65 54 c26586 (by decide)
  · exact wLower 410 85 61 c34851 (by decide)
  · exact wLower 411 321 111 c131932 (by decide)
  · exact wLower 412 173 84 c71277 (by decide)
  · exact wLower 413 59 52 c24368 (by decide)
  · exact wLower 414 2 12 c829 (by decide)
  · exact wLower 415 81 60 c33616 (by decide)
  · exact wLower 416 29 38 c12065 (by decide)
  · exact wLower 417 103 67 c42952 (by decide)
  · exact wLower 418 93 64 c38875 (by decide)
  · exact wLower 419 1 9 c420 (by decide)
  · exact wLower 420 1 9 c421 (by decide)
  · exact wLower 421 12 26 c5053 (by decide)
  · exact wLower 422 32 40 c13505 (by decide)
  · exact wLower 423 9 23 c3808 (by decide)
  · exact wLower 424 9 23 c3817 (by decide)
  · exact wLower 425 30 39 c12751 (by decide)

private theorem block17 (n : ℕ) (hl : 426 ≤ n) (hu : n ≤ 450) :
    claim n := by
  interval_cases n
  · exact wLower 426 108 69 c46009 (by decide)
  · exact w 427 507 139 c2963 c216490 (by decide)
  · exact wLower 428 94 65 c40233 (by decide)
  · exact wLower 429 5 18 c2146 (by decide)
  · exact wLower 430 5 18 c2151 (by decide)
  · exact wLower 431 28 38 c12069 (by decide)
  · exact wLower 432 23 35 c9937 (by decide)
  · exact w 433 446 132 c3019 c193119 (by decide)
  · exact wLower 434 47 48 c20399 (by decide)
  · exact wLower 435 56 52 c24361 (by decide)
  · exact wLower 436 414 128 c180505 (by decide)
  · exact wLower 437 20 33 c8741 (by decide)
  · exact wLower 438 51 50 c22339 (by decide)
  · exact w 439 470 136 c3067 c206331 (by decide)
  · exact wLower 440 42 46 c18481 (by decide)
  · exact wLower 441 7 21 c3088 (by decide)
  · exact wLower 442 68 57 c30057 (by decide)
  · exact wLower 443 55 52 c24366 (by decide)
  · exact wLower 444 400 127 c177601 (by decide)
  · exact wLower 445 100 68 c44501 (by decide)
  · exact wLower 446 433 132 c193119 (by decide)
  · exact wLower 447 27 38 c12070 (by decide)
  · exact wLower 448 32 41 c14337 (by decide)
  · exact wLower 449 218 97 c97883 (by decide)
  · exact wLower 450 30 40 c13501 (by decide)

private theorem block18 (n : ℕ) (hl : 451 ≤ n) (hu : n ≤ 475) :
    claim n := by
  interval_cases n
  · exact wLower 451 102 69 c46003 (by decide)
  · exact wLower 452 126 76 c56953 (by decide)
  · exact wLower 453 25 37 c11326 (by decide)
  · exact wLower 454 122 75 c55389 (by decide)
  · exact wLower 455 377 125 c171536 (by decide)
  · exact wLower 456 205 95 c93481 (by decide)
  · exact wLower 457 6 20 c2743 (by decide)
  · exact wLower 458 6 20 c2749 (by decide)
  · exact w 459 2544 301 c3253 c1167697 (by decide)
  · exact wLower 460 12 27 c5521 (by decide)
  · exact w 461 462 138 c3259 c212983 (by decide)
  · exact wLower 462 40 46 c18481 (by decide)
  · exact wLower 463 14 29 c6483 (by decide)
  · exact wLower 464 26 38 c12065 (by decide)
  · exact wLower 465 48 50 c22321 (by decide)
  · exact wLower 466 102 70 c47533 (by decide)
  · exact wLower 467 34 43 c15879 (by decide)
  · exact wLower 468 9 24 c4213 (by decide)
  · exact w 469 745 173 c3329 c349406 (by decide)
  · exact wLower 470 4 17 c1881 (by decide)
  · exact wLower 471 4 17 c1885 (by decide)
  · exact wLower 472 4 17 c1889 (by decide)
  · exact wLower 473 21 35 c9934 (by decide)
  · exact wLower 474 131 79 c62095 (by decide)
  · exact wLower 475 41 47 c19476 (by decide)

private theorem block19 (n : ℕ) (hl : 476 ≤ n) (hu : n ≤ 500) :
    claim n := by
  interval_cases n
  · exact wLower 476 3 15 c1429 (by decide)
  · exact wLower 477 8 23 c3817 (by decide)
  · exact wLower 478 30 41 c14341 (by decide)
  · exact wLower 479 84 65 c40237 (by decide)
  · exact wLower 480 60 56 c28801 (by decide)
  · exact w 481 494 145 c3433 c237615 (by decide)
  · exact wLower 482 25 38 c12051 (by decide)
  · exact wLower 483 75 62 c36226 (by decide)
  · exact wLower 484 155 86 c75021 (by decide)
  · exact wLower 485 46 50 c22311 (by decide)
  · exact wLower 486 38 46 c18469 (by decide)
  · exact wLower 487 179 92 c87174 (by decide)
  · exact wLower 488 5 19 c2441 (by decide)
  · exact wLower 489 91 68 c44500 (by decide)
  · exact wLower 490 97 70 c47531 (by decide)
  · exact wLower 491 71 61 c34862 (by decide)
  · exact wLower 492 190 95 c93481 (by decide)
  · exact wLower 493 109 74 c53738 (by decide)
  · exact wLower 494 317 120 c156599 (by decide)
  · exact wLower 495 144 84 c71281 (by decide)
  · exact wLower 496 45 50 c22321 (by decide)
  · exact wLower 497 20 35 c9941 (by decide)
  · exact wLower 498 70 61 c34861 (by decide)
  · exact wLower 499 13 29 c6488 (by decide)
  · exact wLower 500 14 30 c7001 (by decide)

private theorem block20 (n : ℕ) (hl : 501 ≤ n) (hu : n ≤ 525) :
    claim n := by
  interval_cases n
  · exact wLower 501 174 92 c87175 (by decide)
  · exact wLower 502 142 84 c71285 (by decide)
  · exact w 503 516 151 c3593 c259549 (by decide)
  · exact wLower 504 113 76 c56953 (by decide)
  · exact wLower 505 2 13 c1011 (by decide)
  · exact wLower 506 2 13 c1013 (by decide)
  · exact wLower 507 44 50 c22309 (by decide)
  · exact wLower 508 225 104 c114301 (by decide)
  · exact wLower 509 122 79 c62099 (by decide)
  · exact wLower 510 25 39 c12751 (by decide)
  · exact wLower 511 90 69 c45991 (by decide)
  · exact wLower 512 28 41 c14337 (by decide)
  · exact wLower 513 36 46 c18469 (by decide)
  · exact wLower 514 6 21 c3085 (by decide)
  · exact wLower 515 375 132 c193126 (by decide)
  · exact wLower 516 446 143 c230137 (by decide)
  · exact wLower 517 89 69 c46014 (by decide)
  · exact wLower 518 34 45 c17613 (by decide)
  · exact wLower 519 18 34 c9343 (by decide)
  · exact w 520 698 176 c3727 c362961 (by decide)
  · exact wLower 521 144 86 c75025 (by decide)
  · exact wLower 522 167 92 c87175 (by decide)
  · exact wLower 523 19 35 c9938 (by decide)
  · exact wLower 524 23 38 c12053 (by decide)
  · exact wLower 525 69 62 c36226 (by decide)

private theorem block21 (n : ℕ) (hl : 526 ≤ n) (hu : n ≤ 550) :
    claim n := by
  interval_cases n
  · exact w 526 623 168 c3779 c327699 (by decide)
  · exact wLower 527 8 24 c4217 (by decide)
  · exact wLower 528 35 46 c18481 (by decide)
  · exact wLower 529 198 100 c104743 (by decide)
  · exact wLower 530 189 98 c100171 (by decide)
  · exact wLower 531 24 39 c12745 (by decide)
  · exact wLower 532 101 74 c53733 (by decide)
  · exact wLower 533 192 99 c102337 (by decide)
  · exact wLower 534 33 45 c17623 (by decide)
  · exact wLower 535 86 69 c46011 (by decide)
  · exact wLower 536 4 18 c2145 (by decide)
  · exact wLower 537 4 18 c2149 (by decide)
  · exact wLower 538 4 18 c2153 (by decide)
  · exact wLower 539 285 119 c153616 (by decide)
  · exact wLower 540 3 16 c1621 (by decide)
  · exact wLower 541 1 10 c542 (by decide)
  · exact wLower 542 1 10 c543 (by decide)
  · exact wLower 543 1 10 c544 (by decide)
  · exact wLower 544 1 10 c545 (by decide)
  · exact wLower 545 1 10 c546 (by decide)
  · exact wLower 546 1 10 c547 (by decide)
  · exact wLower 547 330 128 c180511 (by decide)
  · exact wLower 548 22 38 c12057 (by decide)
  · exact wLower 549 5 20 c2746 (by decide)
  · exact wLower 550 199 102 c109451 (by decide)

private theorem block22 (n : ℕ) (hl : 551 ≤ n) (hu : n ≤ 575) :
    claim n := by
  interval_cases n
  · exact wLower 551 89 71 c49040 (by decide)
  · exact wLower 552 10 27 c5521 (by decide)
  · exact wLower 553 177 97 c97882 (by decide)
  · exact wLower 554 97 74 c53739 (by decide)
  · exact wLower 555 320 127 c177601 (by decide)
  · exact w 556 1011 215 c4021 c562117 (by decide)
  · exact wLower 557 433 146 c241182 (by decide)
  · exact wLower 558 40 50 c22321 (by decide)
  · exact w 559 794 193 c4051 c443847 (by decide)
  · exact wLower 560 33 46 c18481 (by decide)
  · exact wLower 561 82 69 c46003 (by decide)
  · exact wLower 562 9 26 c5059 (by decide)
  · exact wLower 563 24 40 c13513 (by decide)
  · exact w 564 660 178 c4093 c372241 (by decide)
  · exact w 565 580 168 c4099 c327701 (by decide)
  · exact wLower 566 45 53 c25471 (by decide)
  · exact wLower 567 53 57 c30052 (by decide)
  · exact wLower 568 81 69 c46009 (by decide)
  · exact wLower 569 41 51 c23330 (by decide)
  · exact wLower 570 164 95 c93481 (by decide)
  · exact wLower 571 97 75 c55388 (by decide)
  · exact wLower 572 39 50 c22309 (by decide)
  · exact wLower 573 191 102 c109444 (by decide)
  · exact wLower 574 21 38 c12055 (by decide)
  · exact wLower 575 63 62 c36226 (by decide)

private theorem block23 (n : ℕ) (hl : 576 ≤ n) (hu : n ≤ 600) :
    claim n := by
  interval_cases n
  · exact wLower 576 50 56 c28801 (by decide)
  · exact wLower 577 6 22 c3463 (by decide)
  · exact wLower 578 46 54 c26589 (by decide)
  · exact w 579 820 199 c4229 c474781 (by decide)
  · exact wLower 580 42 52 c24361 (by decide)
  · exact wLower 581 26 42 c15107 (by decide)
  · exact wLower 582 446 151 c259573 (by decide)
  · exact wLower 583 14 32 c8163 (by decide)
  · exact wLower 584 217 109 c126729 (by decide)
  · exact wLower 585 149 92 c87166 (by decide)
  · exact wLower 586 64 63 c37505 (by decide)
  · exact wLower 587 23 40 c13502 (by decide)
  · exact wLower 588 323 131 c189925 (by decide)
  · exact wLower 589 66 64 c38875 (by decide)
  · exact wLower 590 11 29 c6491 (by decide)
  · exact wLower 591 59 61 c34870 (by decide)
  · exact wLower 592 300 127 c177601 (by decide)
  · exact wLower 593 147 92 c87172 (by decide)
  · exact wLower 594 120 84 c71281 (by decide)
  · exact w 595 1063 227 c4357 c632486 (by decide)
  · exact wLower 596 19 37 c11325 (by decide)
  · exact wLower 597 2 14 c1195 (by decide)
  · exact wLower 598 2 14 c1197 (by decide)
  · exact wLower 599 2 14 c1199 (by decide)
  · exact wLower 600 2 14 c1201 (by decide)

private theorem block24 (n : ℕ) (hl : 601 ≤ n) (hu : n ≤ 625) :
    claim n := by
  interval_cases n
  · exact wLower 601 10 28 c6011 (by decide)
  · exact wLower 602 7 24 c4215 (by decide)
  · exact wLower 603 20 38 c12061 (by decide)
  · exact wLower 604 44 54 c26577 (by decide)
  · exact wLower 605 124 86 c75021 (by decide)
  · exact wLower 606 555 170 c336331 (by decide)
  · exact wLower 607 21 39 c12748 (by decide)
  · exact wLower 608 188 104 c114305 (by decide)
  · exact wLower 609 40 52 c24361 (by decide)
  · exact wLower 610 4 19 c2441 (by decide)
  · exact wLower 611 343 137 c209574 (by decide)
  · exact wLower 612 53 59 c32437 (by decide)
  · exact wLower 613 80 71 c49041 (by decide)
  · exact wLower 614 22 40 c13509 (by decide)
  · exact wLower 615 152 95 c93481 (by decide)
  · exact wLower 616 30 46 c18481 (by decide)
  · exact wLower 617 5 21 c3086 (by decide)
  · exact wLower 618 33 48 c20395 (by decide)
  · exact wLower 619 65 65 c40236 (by decide)
  · exact wLower 620 36 50 c22321 (by decide)
  · exact wLower 621 16 35 c9937 (by decide)
  · exact w 622 643 184 c4597 c399947 (by decide)
  · exact wLower 623 23 41 c14330 (by decide)
  · exact wLower 624 81 72 c50545 (by decide)
  · exact wLower 625 86 74 c53751 (by decide)

private theorem block25 (n : ℕ) (hl : 626 ≤ n) (hu : n ≤ 650) :
    claim n := by
  interval_cases n
  · exact wLower 626 46 56 c28797 (by decide)
  · exact wLower 627 3 17 c1882 (by decide)
  · exact wLower 628 3 17 c1885 (by decide)
  · exact wLower 629 3 17 c1888 (by decide)
  · exact wLower 630 73 69 c45991 (by decide)
  · exact wLower 631 66 66 c41647 (by decide)
  · exact wLower 632 8 26 c5057 (by decide)
  · exact wLower 633 42 54 c26587 (by decide)
  · exact wLower 634 6 23 c3805 (by decide)
  · exact wLower 635 6 23 c3811 (by decide)
  · exact wLower 636 6 23 c3817 (by decide)
  · exact wLower 637 29 46 c18474 (by decide)
  · exact wLower 638 35 50 c22331 (by decide)
  · exact wLower 639 72 69 c46009 (by decide)
  · exact wLower 640 45 56 c28801 (by decide)
  · exact wLower 641 67 67 c42948 (by decide)
  · exact wLower 642 504 167 c323569 (by decide)
  · exact wLower 643 21 40 c13504 (by decide)
  · exact wLower 644 86 75 c55385 (by decide)
  · exact w 645 898 218 c4793 c579211 (by decide)
  · exact wLower 646 148 96 c95609 (by decide)
  · exact wLower 647 561 176 c362968 (by decide)
  · exact wLower 648 36 51 c23329 (by decide)
  · exact wLower 649 10 29 c6491 (by decide)
  · exact wLower 650 382 148 c248301 (by decide)

private theorem block26 (n : ℕ) (hl : 651 ≤ n) (hu : n ≤ 675) :
    claim n := by
  interval_cases n
  · exact wLower 651 90 77 c58591 (by decide)
  · exact w 652 1591 285 c4871 c1037333 (by decide)
  · exact wLower 653 286 130 c186759 (by decide)
  · exact wLower 654 109 84 c71287 (by decide)
  · exact wLower 655 315 136 c206326 (by decide)
  · exact wLower 656 156 99 c102337 (by decide)
  · exact wLower 657 34 50 c22339 (by decide)
  · exact wLower 658 31 48 c20399 (by decide)
  · exact wLower 659 59 64 c38882 (by decide)
  · exact wLower 660 28 46 c18481 (by decide)
  · exact wLower 661 1 11 c662 (by decide)
  · exact wLower 662 1 11 c663 (by decide)
  · exact wLower 663 1 11 c664 (by decide)
  · exact wLower 664 1 11 c665 (by decide)
  · exact wLower 665 1 11 c666 (by decide)
  · exact wLower 666 1 11 c667 (by decide)
  · exact wLower 667 1 11 c668 (by decide)
  · exact wLower 668 1 11 c669 (by decide)
  · exact wLower 669 1 11 c670 (by decide)
  · exact wLower 670 1 11 c671 (by decide)
  · exact wLower 671 1 11 c672 (by decide)
  · exact wLower 672 1 11 c673 (by decide)
  · exact w 673 698 198 c5021 c469755 (by decide)
  · exact wLower 674 123 90 c82903 (by decide)
  · exact wLower 675 20 40 c13501 (by decide)

private theorem block27 (n : ℕ) (hl : 676 ≤ n) (hu : n ≤ 700) :
    claim n := by
  interval_cases n
  · exact wLower 676 33 50 c22309 (by decide)
  · exact wLower 677 33 50 c22342 (by decide)
  · exact wLower 678 84 76 c56953 (by decide)
  · exact wLower 679 70 70 c47531 (by decide)
  · exact wLower 680 284 132 c193121 (by decide)
  · exact wLower 681 128 92 c87169 (by decide)
  · exact wLower 682 57 64 c38875 (by decide)
  · exact wLower 683 44 57 c30053 (by decide)
  · exact wLower 684 27 46 c18469 (by decide)
  · exact wLower 685 185 109 c126726 (by decide)
  · exact wLower 686 4 20 c2745 (by decide)
  · exact wLower 687 4 20 c2749 (by decide)
  · exact w 688 2018 326 c5167 c1388385 (by decide)
  · exact wLower 689 78 74 c53743 (by decide)
  · exact wLower 690 8 27 c5521 (by decide)
  · exact wLower 691 607 188 c419438 (by decide)
  · exact wLower 692 103 84 c71277 (by decide)
  · exact wLower 693 87 78 c60292 (by decide)
  · exact wLower 694 45 58 c31231 (by decide)
  · exact wLower 695 75 73 c52126 (by decide)
  · exact wLower 696 35 52 c24361 (by decide)
  · exact wLower 697 50 61 c34851 (by decide)
  · exact wLower 698 24 44 c16753 (by decide)
  · exact wLower 699 43 57 c30058 (by decide)
  · exact wLower 700 10 30 c7001 (by decide)

private theorem block28 (n : ℕ) (hl : 701 ≤ n) (hu : n ≤ 725) :
    claim n := by
  interval_cases n
  · exact wLower 701 444 164 c311245 (by decide)
  · exact wLower 702 6 24 c4213 (by decide)
  · exact wLower 703 124 92 c87173 (by decide)
  · exact wLower 704 61 67 c42945 (by decide)
  · exact wLower 705 46 59 c32431 (by decide)
  · exact wLower 706 83 77 c58599 (by decide)
  · exact wLower 707 33 51 c23332 (by decide)
  · exact wLower 708 16 37 c11329 (by decide)
  · exact wLower 709 17 38 c12054 (by decide)
  · exact wLower 710 14 35 c9941 (by decide)
  · exact wLower 711 19 40 c13510 (by decide)
  · exact wLower 712 370 152 c263441 (by decide)
  · exact w 713 733 208 c5407 c522630 (by decide)
  · exact wLower 714 2 15 c1429 (by decide)
  · exact wLower 715 3 18 c2146 (by decide)
  · exact wLower 716 3 18 c2149 (by decide)
  · exact wLower 717 3 18 c2152 (by decide)
  · exact wLower 718 58 66 c41645 (by decide)
  · exact wLower 719 64 69 c46017 (by decide)
  · exact wLower 720 31 50 c22321 (by decide)
  · exact wLower 721 9 29 c6490 (by decide)
  · exact wLower 722 7 26 c5055 (by decide)
  · exact wLower 723 359 151 c259558 (by decide)
  · exact wLower 724 168 107 c121633 (by decide)
  · exact wLower 725 216 120 c156601 (by decide)

private theorem block29 (n : ℕ) (hl : 726 ≤ n) (hu : n ≤ 750) :
    claim n := by
  interval_cases n
  · exact wLower 726 266 132 c193117 (by decide)
  · exact wLower 727 512 178 c372225 (by decide)
  · exact wLower 728 59 67 c42953 (by decide)
  · exact wLower 729 32 51 c23329 (by decide)
  · exact wLower 730 38 55 c27741 (by decide)
  · exact wLower 731 472 172 c345033 (by decide)
  · exact wLower 732 122 93 c89305 (by decide)
  · exact wLower 733 41 57 c30054 (by decide)
  · exact wLower 734 24 45 c17617 (by decide)
  · exact wLower 735 209 119 c153616 (by decide)
  · exact wLower 736 368 154 c270849 (by decide)
  · exact wLower 737 262 132 c193095 (by decide)
  · exact wLower 738 99 85 c73063 (by decide)
  · exact wLower 739 25 46 c18476 (by decide)
  · exact wLower 740 240 127 c177601 (by decide)
  · exact wLower 741 409 162 c303070 (by decide)
  · exact wLower 742 11 32 c8163 (by decide)
  · exact wLower 743 66 71 c49039 (by decide)
  · exact wLower 744 30 50 c22321 (by decide)
  · exact wLower 745 117 92 c87166 (by decide)
  · exact wLower 746 114 91 c85045 (by decide)
  · exact wLower 747 45 60 c33616 (by decide)
  · exact wLower 748 83 79 c62085 (by decide)
  · exact wLower 749 26 47 c19475 (by decide)
  · exact wLower 750 17 39 c12751 (by decide)

private theorem block30 (n : ℕ) (hl : 751 ≤ n) (hu : n ≤ 775) :
    claim n := by
  interval_cases n
  · exact wLower 751 8 28 c6009 (by decide)
  · exact wLower 752 152 104 c114305 (by decide)
  · exact wLower 753 204 119 c153613 (by decide)
  · exact wLower 754 16 38 c12065 (by decide)
  · exact wLower 755 15 37 c11326 (by decide)
  · exact wLower 756 428 167 c323569 (by decide)
  · exact wLower 757 71 74 c53748 (by decide)
  · exact wLower 758 38 56 c28805 (by decide)
  · exact wLower 759 138 100 c104743 (by decide)
  · exact wLower 760 123 95 c93481 (by decide)
  · exact wLower 761 5 23 c3806 (by decide)
  · exact wLower 762 5 23 c3811 (by decide)
  · exact wLower 763 5 23 c3816 (by decide)
  · exact wLower 764 5 23 c3821 (by decide)
  · exact wLower 765 169 110 c129286 (by decide)
  · exact wLower 766 23 45 c17619 (by decide)
  · exact wLower 767 56 67 c42953 (by decide)
  · exact wLower 768 165 109 c126721 (by decide)
  · exact wLower 769 472 176 c362969 (by decide)
  · exact wLower 770 24 46 c18481 (by decide)
  · exact wLower 771 4 21 c3085 (by decide)
  · exact wLower 772 4 21 c3089 (by decide)
  · exact wLower 773 6 25 c4639 (by decide)
  · exact wLower 774 293 142 c226783 (by decide)
  · exact wLower 775 434 170 c336351 (by decide)

private theorem block31 (n : ℕ) (hl : 776 ≤ n) (hu : n ≤ 800) :
    claim n := by
  interval_cases n
  · exact w 776 847 231 c5897 c657273 (by decide)
  · exact wLower 777 694 211 c539239 (by decide)
  · exact wLower 778 67 73 c52127 (by decide)
  · exact wLower 779 25 47 c19476 (by decide)
  · exact wLower 780 59 69 c46021 (by decide)
  · exact w 781 1719 321 c5953 c1342540 (by decide)
  · exact wLower 782 34 54 c26589 (by decide)
  · exact wLower 783 77 78 c60292 (by decide)
  · exact wLower 784 397 164 c311249 (by decide)
  · exact wLower 785 207 122 c162496 (by decide)
  · exact wLower 786 31 52 c24367 (by decide)
  · exact wLower 787 736 218 c579233 (by decide)
  · exact wLower 788 395 164 c311261 (by decide)
  · exact w 789 1077 260 c6047 c849754 (by decide)
  · exact wLower 790 167 111 c131931 (by decide)
  · exact wLower 791 38 57 c30059 (by decide)
  · exact wLower 792 90 84 c71281 (by decide)
  · exact wLower 793 58 69 c45995 (by decide)
  · exact wLower 794 20 43 c15881 (by decide)
  · exact wLower 795 19 42 c15106 (by decide)
  · exact wLower 796 18 41 c14329 (by decide)
  · exact wLower 797 16 39 c12753 (by decide)
  · exact wLower 798 21 44 c16759 (by decide)
  · exact wLower 799 489 182 c390712 (by decide)
  · exact wLower 800 36 56 c28801 (by decide)

private theorem block32 (n : ℕ) (hl : 801 ≤ n) (hu : n ≤ 825) :
    claim n := by
  interval_cases n
  · exact wLower 801 22 45 c17623 (by decide)
  · exact wLower 802 67 74 c53735 (by decide)
  · exact wLower 803 23 46 c18470 (by decide)
  · exact wLower 804 15 38 c12061 (by decide)
  · exact wLower 805 45 62 c36226 (by decide)
  · exact wLower 806 256 136 c206337 (by decide)
  · exact wLower 807 57 69 c46000 (by decide)
  · exact wLower 808 239 132 c193113 (by decide)
  · exact wLower 809 14 37 c11327 (by decide)
  · exact wLower 810 2 16 c1621 (by decide)
  · exact wLower 811 8 29 c6489 (by decide)
  · exact wLower 812 30 52 c24361 (by decide)
  · exact wLower 813 3 19 c2440 (by decide)
  · exact wLower 814 480 182 c390721 (by decide)
  · exact wLower 815 245 134 c199676 (by decide)
  · exact w 816 899 243 c6271 c733585 (by decide)
  · exact wLower 817 76 79 c62093 (by decide)
  · exact wLower 818 336 155 c274849 (by decide)
  · exact wLower 819 432 174 c353809 (by decide)
  · exact wLower 820 114 95 c93481 (by decide)
  · exact wLower 821 566 197 c464687 (by decide)
  · exact wLower 822 251 136 c206323 (by decide)
  · exact wLower 823 35 56 c28806 (by decide)
  · exact wLower 824 315 151 c259561 (by decide)
  · exact wLower 825 413 171 c340726 (by decide)

private theorem block33 (n : ℕ) (hl : 826 ≤ n) (hu : n ≤ 850) :
    claim n := by
  interval_cases n
  · exact wLower 826 52 67 c42953 (by decide)
  · exact wLower 827 1 12 c828 (by decide)
  · exact wLower 828 1 12 c829 (by decide)
  · exact wLower 829 100 90 c82901 (by decide)
  · exact wLower 830 42 61 c34861 (by decide)
  · exact wLower 831 442 177 c367303 (by decide)
  · exact wLower 832 123 99 c102337 (by decide)
  · exact wLower 833 228 131 c189925 (by decide)
  · exact wLower 834 674 215 c562117 (by decide)
  · exact wLower 835 158 111 c131931 (by decide)
  · exact wLower 836 231 132 c193117 (by decide)
  · exact wLower 837 70 77 c58591 (by decide)
  · exact wLower 838 104 92 c87153 (by decide)
  · exact wLower 839 18 42 c15103 (by decide)
  · exact wLower 840 22 46 c18481 (by decide)
  · exact w 841 985 257 c6481 c828386 (by decide)
  · exact wLower 842 6 26 c5053 (by decide)
  · exact wLower 843 5 24 c4216 (by decide)
  · exact wLower 844 16 40 c13505 (by decide)
  · exact wLower 845 153 110 c129286 (by decide)
  · exact wLower 846 440 178 c372241 (by decide)
  · exact wLower 847 34 56 c28799 (by decide)
  · exact wLower 848 610 207 c517281 (by decide)
  · exact wLower 849 30 53 c25471 (by decide)
  · exact wLower 850 15 39 c12751 (by decide)

private theorem block34 (n : ℕ) (hl : 851 ≤ n) (hu : n ≤ 875) :
    claim n := by
  interval_cases n
  · exact wLower 851 305 151 c259556 (by decide)
  · exact wLower 852 54 69 c46009 (by decide)
  · exact wLower 853 63 74 c53740 (by decide)
  · exact wLower 854 374 166 c319397 (by decide)
  · exact wLower 855 747 228 c638686 (by decide)
  · exact wLower 856 47 65 c40233 (by decide)
  · exact wLower 857 560 200 c479921 (by decide)
  · exact wLower 858 26 50 c22309 (by decide)
  · exact wLower 859 26 50 c22335 (by decide)
  · exact wLower 860 853 243 c733581 (by decide)
  · exact wLower 861 14 38 c12055 (by decide)
  · exact wLower 862 14 38 c12069 (by decide)
  · exact wLower 863 101 92 c87164 (by decide)
  · exact wLower 864 27 51 c23329 (by decide)
  · exact wLower 865 561 201 c485266 (by decide)
  · exact wLower 866 223 132 c193119 (by decide)
  · exact wLower 867 62 74 c53755 (by decide)
  · exact wLower 868 53 69 c46005 (by decide)
  · exact w 869 1019 265 c6737 c885512 (by decide)
  · exact wLower 870 28 52 c24361 (by decide)
  · exact wLower 871 13 37 c11324 (by decide)
  · exact wLower 872 207 128 c180505 (by decide)
  · exact w 873 957 258 c6781 c835462 (by decide)
  · exact wLower 874 10 33 c8741 (by decide)
  · exact wLower 875 8 30 c7001 (by decide)

private theorem block35 (n : ℕ) (hl : 876 ≤ n) (hu : n ≤ 900) :
    claim n := by
  interval_cases n
  · exact wLower 876 554 201 c485305 (by decide)
  · exact wLower 877 350 163 c306951 (by decide)
  · exact wLower 878 235 136 c206331 (by decide)
  · exact wLower 879 254 141 c223267 (by decide)
  · exact wLower 880 21 46 c18481 (by decide)
  · exact wLower 881 20 45 c17621 (by decide)
  · exact wLower 882 19 44 c16759 (by decide)
  · exact wLower 883 532 198 c469757 (by decide)
  · exact wLower 884 34 57 c30057 (by decide)
  · exact wLower 885 52 69 c46021 (by decide)
  · exact wLower 886 30 54 c26581 (by decide)
  · exact wLower 887 70 79 c62091 (by decide)
  · exact wLower 888 200 127 c177601 (by decide)
  · exact wLower 889 461 186 c409830 (by decide)
  · exact wLower 890 50 68 c44501 (by decide)
  · exact wLower 891 80 84 c71281 (by decide)
  · exact wLower 892 258 143 c230137 (by decide)
  · exact wLower 893 25 50 c22326 (by decide)
  · exact wLower 894 39 61 c34867 (by decide)
  · exact wLower 895 290 151 c259551 (by decide)
  · exact wLower 896 16 41 c14337 (by decide)
  · exact wLower 897 230 136 c206311 (by decide)
  · exact wLower 898 109 97 c97883 (by decide)
  · exact wLower 899 745 233 c669756 (by decide)
  · exact wLower 900 15 40 c13501 (by decide)

private theorem block36 (n : ℕ) (hl : 901 ≤ n) (hu : n ≤ 925) :
    claim n := by
  interval_cases n
  · exact wLower 901 36 59 c32437 (by decide)
  · exact wLower 902 51 69 c46003 (by decide)
  · exact wLower 903 11 35 c9934 (by decide)
  · exact wLower 904 63 76 c56953 (by decide)
  · exact wLower 905 228 136 c206341 (by decide)
  · exact wLower 906 254 143 c230125 (by decide)
  · exact wLower 907 9 32 c8164 (by decide)
  · exact wLower 908 61 75 c55389 (by decide)
  · exact wLower 909 169 119 c153622 (by decide)
  · exact wLower 910 281 150 c255711 (by decide)
  · exact wLower 911 14 39 c12755 (by decide)
  · exact wLower 912 579 209 c528049 (by decide)
  · exact wLower 913 68 79 c62085 (by decide)
  · exact wLower 914 3 20 c2743 (by decide)
  · exact wLower 915 3 20 c2746 (by decide)
  · exact wLower 916 3 20 c2749 (by decide)
  · exact wLower 917 225 136 c206326 (by decide)
  · exact w 918 1272 301 c7187 c1167697 (by decide)
  · exact wLower 919 55 72 c50546 (by decide)
  · exact wLower 920 6 27 c5521 (by decide)
  · exact wLower 921 224 136 c206305 (by decide)
  · exact wLower 922 231 138 c212983 (by decide)
  · exact wLower 923 609 215 c562108 (by decide)
  · exact wLower 924 20 46 c18481 (by decide)
  · exact wLower 925 137 109 c126726 (by decide)

private theorem block37 (n : ℕ) (hl : 926 ≤ n) (hu : n ≤ 950) :
    claim n := by
  interval_cases n
  · exact wLower 926 7 29 c6483 (by decide)
  · exact wLower 927 7 29 c6490 (by decide)
  · exact wLower 928 13 38 c12065 (by decide)
  · exact wLower 929 31 56 c28800 (by decide)
  · exact wLower 930 24 50 c22321 (by decide)
  · exact wLower 931 18 44 c16759 (by decide)
  · exact wLower 932 51 70 c47533 (by decide)
  · exact wLower 933 207 132 c193132 (by decide)
  · exact wLower 934 17 43 c15879 (by decide)
  · exact wLower 935 519 201 c485266 (by decide)
  · exact wLower 936 54 72 c50545 (by decide)
  · exact wLower 937 26 52 c24363 (by decide)
  · exact w 938 4108 523 c7369 c3853305 (by decide)
  · exact wLower 939 32 57 c30049 (by decide)
  · exact wLower 940 2 17 c1881 (by decide)
  · exact wLower 941 2 17 c1883 (by decide)
  · exact wLower 942 2 17 c1885 (by decide)
  · exact wLower 943 2 17 c1887 (by decide)
  · exact wLower 944 2 17 c1889 (by decide)
  · exact wLower 945 62 77 c58591 (by decide)
  · exact wLower 946 513 201 c485299 (by decide)
  · exact wLower 947 8 31 c7577 (by decide)
  · exact wLower 948 118 103 c111865 (by decide)
  · exact wLower 949 328 164 c311273 (by decide)
  · exact wLower 950 421 184 c399951 (by decide)

private theorem block38 (n : ℕ) (hl : 951 ≤ n) (hu : n ≤ 975) :
    claim n := by
  interval_cases n
  · exact wLower 951 4 23 c3805 (by decide)
  · exact wLower 952 4 23 c3809 (by decide)
  · exact wLower 953 4 23 c3813 (by decide)
  · exact wLower 954 4 23 c3817 (by decide)
  · exact wLower 955 4 23 c3821 (by decide)
  · exact wLower 956 15 41 c14341 (by decide)
  · exact wLower 957 63 78 c60292 (by decide)
  · exact wLower 958 42 65 c40237 (by decide)
  · exact wLower 959 383 177 c367298 (by decide)
  · exact wLower 960 30 56 c28801 (by decide)
  · exact wLower 961 166 121 c159527 (by decide)
  · exact wLower 962 247 145 c237615 (by decide)
  · exact wLower 963 137 111 c131932 (by decide)
  · exact wLower 964 381 177 c367285 (by decide)
  · exact wLower 965 14 40 c13511 (by decide)
  · exact wLower 966 68 81 c65689 (by decide)
  · exact wLower 967 66 80 c63823 (by decide)
  · exact wLower 968 352 171 c340737 (by decide)
  · exact wLower 969 196 131 c189925 (by decide)
  · exact wLower 970 23 50 c22311 (by decide)
  · exact wLower 971 9 33 c8740 (by decide)
  · exact wLower 972 19 46 c18469 (by decide)
  · exact wLower 973 303 160 c294820 (by decide)
  · exact wLower 974 307 161 c299019 (by decide)
  · exact wLower 975 525 206 c511876 (by decide)

private theorem block39 (n : ℕ) (hl : 976 ≤ n) (hu : n ≤ 1000) :
    claim n := by
  interval_cases n
  · exact wLower 976 44 67 c42945 (by decide)
  · exact wLower 977 55 74 c53736 (by decide)
  · exact w 978 1246 307 c7703 c1218589 (by decide)
  · exact wLower 979 18 45 c17623 (by decide)
  · exact wLower 980 428 188 c419441 (by decide)
  · exact wLower 981 13 39 c12754 (by decide)
  · exact wLower 982 58 76 c56957 (by decide)
  · exact wLower 983 33 59 c32440 (by decide)
  · exact wLower 984 95 95 c93481 (by decide)
  · exact wLower 985 142 114 c139871 (by decide)
  · exact wLower 986 111 102 c109447 (by decide)
  · exact wLower 987 38 63 c37507 (by decide)
  · exact wLower 988 926 269 c914889 (by decide)
  · exact wLower 989 56 75 c55385 (by decide)
  · exact wLower 990 72 84 c71281 (by decide)
  · exact w 991 1401 326 c7841 c1388392 (by decide)
  · exact wLower 992 208 136 c206337 (by decide)
  · exact wLower 993 29 56 c28798 (by decide)
  · exact wLower 994 10 35 c9941 (by decide)
  · exact wLower 995 110 102 c109451 (by decide)
  · exact wLower 996 35 61 c34861 (by decide)
  · exact wLower 997 39 64 c38884 (by decide)
  · exact wLower 998 337 170 c336327 (by decide)
  · exact wLower 999 491 202 c490510 (by decide)
  · exact wLower 1000 7 30 c7001 (by decide)
end
end


private theorem g0 (n b : ℕ) (hb : 0 ≤ b) (hu : b ≤ 9)
    (hl : 25 * b + 1 ≤ n) (hh : n ≤ 25 * b + 25) :
    claim n := by
  interval_cases b
  · exact block0 n (by omega) (by omega)
  · exact block1 n (by omega) (by omega)
  · exact block2 n (by omega) (by omega)
  · exact block3 n (by omega) (by omega)
  · exact block4 n (by omega) (by omega)
  · exact block5 n (by omega) (by omega)
  · exact block6 n (by omega) (by omega)
  · exact block7 n (by omega) (by omega)
  · exact block8 n (by omega) (by omega)
  · exact block9 n (by omega) (by omega)

private theorem g1 (n b : ℕ) (hb : 10 ≤ b) (hu : b ≤ 19)
    (hl : 25 * b + 1 ≤ n) (hh : n ≤ 25 * b + 25) :
    claim n := by
  interval_cases b
  · exact block10 n (by omega) (by omega)
  · exact block11 n (by omega) (by omega)
  · exact block12 n (by omega) (by omega)
  · exact block13 n (by omega) (by omega)
  · exact block14 n (by omega) (by omega)
  · exact block15 n (by omega) (by omega)
  · exact block16 n (by omega) (by omega)
  · exact block17 n (by omega) (by omega)
  · exact block18 n (by omega) (by omega)
  · exact block19 n (by omega) (by omega)

private theorem g2 (n b : ℕ) (hb : 20 ≤ b) (hu : b ≤ 29)
    (hl : 25 * b + 1 ≤ n) (hh : n ≤ 25 * b + 25) :
    claim n := by
  interval_cases b
  · exact block20 n (by omega) (by omega)
  · exact block21 n (by omega) (by omega)
  · exact block22 n (by omega) (by omega)
  · exact block23 n (by omega) (by omega)
  · exact block24 n (by omega) (by omega)
  · exact block25 n (by omega) (by omega)
  · exact block26 n (by omega) (by omega)
  · exact block27 n (by omega) (by omega)
  · exact block28 n (by omega) (by omega)
  · exact block29 n (by omega) (by omega)

private theorem g3 (n b : ℕ) (hb : 30 ≤ b) (hu : b ≤ 39)
    (hl : 25 * b + 1 ≤ n) (hh : n ≤ 25 * b + 25) :
    claim n := by
  interval_cases b
  · exact block30 n (by omega) (by omega)
  · exact block31 n (by omega) (by omega)
  · exact block32 n (by omega) (by omega)
  · exact block33 n (by omega) (by omega)
  · exact block34 n (by omega) (by omega)
  · exact block35 n (by omega) (by omega)
  · exact block36 n (by omega) (by omega)
  · exact block37 n (by omega) (by omega)
  · exact block38 n (by omega) (by omega)
  · exact block39 n (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a237612_R1.H1 := by
  intro n hn hmax
  change claim n
  let b := (n - 1) / 25
  let g := b / 10
  have hlo : 25 * b + 1 ≤ n := by dsimp [b]; omega
  have hhi : n ≤ 25 * b + 25 := by dsimp [b]; omega
  have hb₁ : 10 * g ≤ b := by dsimp [g]; omega
  have hb₂ : b ≤ 10 * g + 9 := by dsimp [g]; omega
  have hb₃ : b < 40 := by dsimp [b]; omega
  have hg : g < 4 := by dsimp [g]; omega
  clear_value g b
  interval_cases g
  · exact g0 n b (by omega) (by omega) hlo hhi
  · exact g1 n b (by omega) (by omega) hlo hhi
  · exact g2 n b (by omega) (by omega) hlo hhi
  · exact g3 n b (by omega) (by omega) hlo hhi

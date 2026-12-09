import OMAStatements.S_mo_457091

namespace OMA.P_mo_457091

open scoped BigOperators

private def D : ℤ := 10000000000000

private inductive BTree : Type
  | leaf (v : ℕ) (lo hi : ℤ)
  | node (l r : BTree)

private def BTree.get : BTree → ℕ → ℕ → ℕ × ℤ × ℤ
  | .leaf v lo hi, _, _ => (v, lo, hi)
  | .node l r, d, n => if n < d then l.get (d / 2) n else r.get (d / 2) (n - d)

private def tree : BTree :=
  BTree.node
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 1 (10000000000000) (10000000000000))) (BTree.node (BTree.leaf 2 (-10000000000000) (-10000000000000)) (BTree.leaf 1 (3333333333333) (3333333333334))))
            (BTree.node (BTree.node (BTree.leaf 2 (-5000000000000) (-5000000000000)) (BTree.leaf 1 (2000000000000) (2000000000000))) (BTree.node (BTree.leaf 1 (-1666666666667) (-1666666666666)) (BTree.leaf 1 (1428571428571) (1428571428572)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 1 (-1250000000000) (-1250000000000)) (BTree.leaf 2 (2222222222222) (2222222222223))) (BTree.node (BTree.leaf 2 (-2000000000000) (-2000000000000)) (BTree.leaf 2 (1818181818181) (1818181818182))))
            (BTree.node (BTree.node (BTree.leaf 2 (-1666666666667) (-1666666666666)) (BTree.leaf 2 (1538461538461) (1538461538462))) (BTree.node (BTree.leaf 2 (-1428571428572) (-1428571428571)) (BTree.leaf 2 (1333333333333) (1333333333334))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-1250000000000) (-1250000000000)) (BTree.leaf 1 (588235294117) (588235294118))) (BTree.node (BTree.leaf 1 (-555555555556) (-555555555555)) (BTree.leaf 2 (1052631578947) (1052631578948))))
            (BTree.node (BTree.node (BTree.leaf 1 (-500000000000) (-500000000000)) (BTree.leaf 1 (476190476190) (476190476191))) (BTree.node (BTree.leaf 2 (-909090909091) (-909090909090)) (BTree.leaf 2 (869565217391) (869565217392)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-833333333334) (-833333333333)) (BTree.leaf 1 (400000000000) (400000000000))) (BTree.node (BTree.leaf 1 (-384615384616) (-384615384615)) (BTree.leaf 2 (740740740740) (740740740741))))
            (BTree.node (BTree.node (BTree.leaf 1 (-357142857143) (-357142857142)) (BTree.leaf 1 (344827586206) (344827586207))) (BTree.node (BTree.leaf 2 (-666666666667) (-666666666666)) (BTree.leaf 1 (322580645161) (322580645162)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 1 (-312500000000) (-312500000000)) (BTree.leaf 2 (606060606060) (606060606061))) (BTree.node (BTree.leaf 2 (-588235294118) (-588235294117)) (BTree.leaf 2 (571428571428) (571428571429))))
            (BTree.node (BTree.node (BTree.leaf 1 (-277777777778) (-277777777777)) (BTree.leaf 1 (270270270270) (270270270271))) (BTree.node (BTree.leaf 2 (-526315789474) (-526315789473)) (BTree.leaf 2 (512820512820) (512820512821)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-500000000000) (-500000000000)) (BTree.leaf 1 (243902439024) (243902439025))) (BTree.node (BTree.leaf 1 (-238095238096) (-238095238095)) (BTree.leaf 2 (465116279069) (465116279070))))
            (BTree.node (BTree.node (BTree.leaf 1 (-227272727273) (-227272727272)) (BTree.leaf 1 (222222222222) (222222222223))) (BTree.node (BTree.leaf 2 (-434782608696) (-434782608695)) (BTree.leaf 1 (212765957446) (212765957447))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 1 (-208333333334) (-208333333333)) (BTree.leaf 2 (408163265306) (408163265307))) (BTree.node (BTree.leaf 2 (-400000000000) (-400000000000)) (BTree.leaf 2 (392156862745) (392156862746))))
            (BTree.node (BTree.node (BTree.leaf 1 (-192307692308) (-192307692307)) (BTree.leaf 1 (188679245283) (188679245284))) (BTree.node (BTree.leaf 2 (-370370370371) (-370370370370)) (BTree.leaf 2 (363636363636) (363636363637)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-357142857143) (-357142857142)) (BTree.leaf 1 (175438596491) (175438596492))) (BTree.node (BTree.leaf 1 (-172413793104) (-172413793103)) (BTree.leaf 2 (338983050847) (338983050848))))
            (BTree.node (BTree.node (BTree.leaf 1 (-166666666667) (-166666666666)) (BTree.leaf 1 (163934426229) (163934426230))) (BTree.node (BTree.leaf 2 (-322580645162) (-322580645161)) (BTree.leaf 1 (158730158730) (158730158731))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 1 (-156250000000) (-156250000000)) (BTree.leaf 2 (307692307692) (307692307693))) (BTree.node (BTree.leaf 2 (-303030303031) (-303030303030)) (BTree.leaf 2 (298507462686) (298507462687))))
            (BTree.node (BTree.node (BTree.leaf 1 (-147058823530) (-147058823529)) (BTree.leaf 1 (144927536231) (144927536232))) (BTree.node (BTree.leaf 2 (-285714285715) (-285714285714)) (BTree.leaf 2 (281690140845) (281690140846)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-277777777778) (-277777777777)) (BTree.leaf 1 (136986301369) (136986301370))) (BTree.node (BTree.leaf 1 (-135135135136) (-135135135135)) (BTree.leaf 2 (266666666666) (266666666667))))
            (BTree.node (BTree.node (BTree.leaf 2 (-263157894737) (-263157894736)) (BTree.leaf 2 (259740259740) (259740259741))) (BTree.node (BTree.leaf 1 (-128205128206) (-128205128205)) (BTree.leaf 1 (126582278481) (126582278482))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-250000000000) (-250000000000)) (BTree.leaf 1 (123456790123) (123456790124))) (BTree.node (BTree.leaf 1 (-121951219513) (-121951219512)) (BTree.leaf 2 (240963855421) (240963855422))))
            (BTree.node (BTree.node (BTree.leaf 1 (-119047619048) (-119047619047)) (BTree.leaf 1 (117647058823) (117647058824))) (BTree.node (BTree.leaf 2 (-232558139535) (-232558139534)) (BTree.leaf 2 (229885057471) (229885057472)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-227272727273) (-227272727272)) (BTree.leaf 1 (112359550561) (112359550562))) (BTree.node (BTree.leaf 1 (-111111111112) (-111111111111)) (BTree.leaf 2 (219780219780) (219780219781))))
            (BTree.node (BTree.node (BTree.leaf 1 (-108695652174) (-108695652173)) (BTree.leaf 1 (107526881720) (107526881721))) (BTree.node (BTree.leaf 2 (-212765957447) (-212765957446)) (BTree.leaf 1 (105263157894) (105263157895)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 1 (-104166666667) (-104166666666)) (BTree.leaf 2 (206185567010) (206185567011))) (BTree.node (BTree.leaf 2 (-204081632654) (-204081632653)) (BTree.leaf 2 (202020202020) (202020202021))))
            (BTree.node (BTree.node (BTree.leaf 1 (-100000000000) (-100000000000)) (BTree.leaf 1 (99009900990) (99009900991))) (BTree.node (BTree.leaf 2 (-196078431373) (-196078431372)) (BTree.leaf 2 (194174757281) (194174757282)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-192307692308) (-192307692307)) (BTree.leaf 1 (95238095238) (95238095239))) (BTree.node (BTree.leaf 1 (-94339622642) (-94339622641)) (BTree.leaf 2 (186915887850) (186915887851))))
            (BTree.node (BTree.node (BTree.leaf 2 (-185185185186) (-185185185185)) (BTree.leaf 2 (183486238532) (183486238533))) (BTree.node (BTree.leaf 1 (-90909090910) (-90909090909)) (BTree.leaf 1 (90090090090) (90090090091))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-178571428572) (-178571428571)) (BTree.leaf 1 (88495575221) (88495575222))) (BTree.node (BTree.leaf 1 (-87719298246) (-87719298245)) (BTree.leaf 2 (173913043478) (173913043479))))
            (BTree.node (BTree.node (BTree.leaf 1 (-86206896552) (-86206896551)) (BTree.leaf 1 (85470085470) (85470085471))) (BTree.node (BTree.leaf 2 (-169491525424) (-169491525423)) (BTree.leaf 2 (168067226890) (168067226891)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-166666666667) (-166666666666)) (BTree.leaf 1 (82644628099) (82644628100))) (BTree.node (BTree.leaf 1 (-81967213115) (-81967213114)) (BTree.leaf 2 (162601626016) (162601626017))))
            (BTree.node (BTree.node (BTree.leaf 1 (-80645161291) (-80645161290)) (BTree.leaf 1 (80000000000) (80000000000))) (BTree.node (BTree.leaf 2 (-158730158731) (-158730158730)) (BTree.leaf 1 (78740157480) (78740157481)))))))))
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 1 (-78125000000) (-78125000000)) (BTree.leaf 2 (155038759689) (155038759690))) (BTree.node (BTree.leaf 2 (-153846153847) (-153846153846)) (BTree.leaf 2 (152671755725) (152671755726))))
            (BTree.node (BTree.node (BTree.leaf 1 (-75757575758) (-75757575757)) (BTree.leaf 1 (75187969924) (75187969925))) (BTree.node (BTree.leaf 2 (-149253731344) (-149253731343)) (BTree.leaf 1 (74074074074) (74074074075)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 1 (-73529411765) (-73529411764)) (BTree.leaf 2 (145985401459) (145985401460))) (BTree.node (BTree.leaf 1 (-72463768116) (-72463768115)) (BTree.leaf 1 (71942446043) (71942446044))))
            (BTree.node (BTree.node (BTree.leaf 2 (-142857142858) (-142857142857)) (BTree.leaf 2 (141843971631) (141843971632))) (BTree.node (BTree.leaf 2 (-140845070423) (-140845070422)) (BTree.leaf 1 (69930069930) (69930069931))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 1 (-69444444445) (-69444444444)) (BTree.leaf 2 (137931034482) (137931034483))) (BTree.node (BTree.leaf 1 (-68493150685) (-68493150684)) (BTree.leaf 1 (68027210884) (68027210885))))
            (BTree.node (BTree.node (BTree.leaf 2 (-135135135136) (-135135135135)) (BTree.leaf 1 (67114093959) (67114093960))) (BTree.node (BTree.leaf 1 (-66666666667) (-66666666666)) (BTree.leaf 2 (132450331125) (132450331126)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-131578947369) (-131578947368)) (BTree.leaf 2 (130718954248) (130718954249))) (BTree.node (BTree.leaf 1 (-64935064936) (-64935064935)) (BTree.leaf 1 (64516129032) (64516129033))))
            (BTree.node (BTree.node (BTree.leaf 2 (-128205128206) (-128205128205)) (BTree.leaf 1 (63694267515) (63694267516))) (BTree.node (BTree.leaf 1 (-63291139241) (-63291139240)) (BTree.leaf 2 (125786163522) (125786163523)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 1 (-62500000000) (-62500000000)) (BTree.leaf 1 (62111801242) (62111801243))) (BTree.node (BTree.leaf 2 (-123456790124) (-123456790123)) (BTree.leaf 2 (122699386503) (122699386504))))
            (BTree.node (BTree.node (BTree.leaf 2 (-121951219513) (-121951219512)) (BTree.leaf 1 (60606060606) (60606060607))) (BTree.node (BTree.leaf 1 (-60240963856) (-60240963855)) (BTree.leaf 2 (119760479041) (119760479042)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 1 (-59523809524) (-59523809523)) (BTree.leaf 1 (59171597633) (59171597634))) (BTree.node (BTree.leaf 2 (-117647058824) (-117647058823)) (BTree.leaf 1 (58479532163) (58479532164))))
            (BTree.node (BTree.node (BTree.leaf 1 (-58139534884) (-58139534883)) (BTree.leaf 2 (115606936416) (115606936417))) (BTree.node (BTree.leaf 2 (-114942528736) (-114942528735)) (BTree.leaf 2 (114285714285) (114285714286))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 1 (-56818181819) (-56818181818)) (BTree.leaf 1 (56497175141) (56497175142))) (BTree.node (BTree.leaf 2 (-112359550562) (-112359550561)) (BTree.leaf 1 (55865921787) (55865921788))))
            (BTree.node (BTree.node (BTree.leaf 1 (-55555555556) (-55555555555)) (BTree.leaf 2 (110497237569) (110497237570))) (BTree.node (BTree.leaf 1 (-54945054946) (-54945054945)) (BTree.leaf 1 (54644808743) (54644808744)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-108695652174) (-108695652173)) (BTree.leaf 2 (108108108108) (108108108109))) (BTree.node (BTree.leaf 2 (-107526881721) (-107526881720)) (BTree.leaf 1 (53475935828) (53475935829))))
            (BTree.node (BTree.node (BTree.leaf 1 (-53191489362) (-53191489361)) (BTree.leaf 2 (105820105820) (105820105821))) (BTree.node (BTree.leaf 1 (-52631578948) (-52631578947)) (BTree.leaf 1 (52356020942) (52356020943))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-104166666667) (-104166666666)) (BTree.leaf 1 (51813471502) (51813471503))) (BTree.node (BTree.leaf 1 (-51546391753) (-51546391752)) (BTree.leaf 2 (102564102564) (102564102565))))
            (BTree.node (BTree.node (BTree.leaf 2 (-102040816327) (-102040816326)) (BTree.leaf 2 (101522842639) (101522842640))) (BTree.node (BTree.leaf 1 (-50505050506) (-50505050505)) (BTree.leaf 1 (50251256281) (50251256282)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 2 (-100000000000) (-100000000000)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))))
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))))
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))))
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))))
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))))
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))))
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))))
            (BTree.node (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0))) (BTree.node (BTree.leaf 0 (0) (0)) (BTree.leaf 0 (0) (0)))))))))

private def v (n : ℕ) : ℕ := (BTree.get tree 128 n).1
private def loTerm (n : ℕ) : ℤ := (BTree.get tree 128 n).2.1
private def hiTerm (n : ℕ) : ℤ := (BTree.get tree 128 n).2.2

private def stepOk (k : ℕ) (lo hi : ℤ) : Bool :=
  let t := BTree.get tree 128 k
  let vn := t.1
  let lok := t.2.1
  let hik := t.2.2
  let sgn : ℤ := if k % 2 = 1 then 1 else -1
  let slo := if k % 2 = 1 then lo else -hi
  let shi := if k % 2 = 1 then hi else -lo
  decide (0 < vn) &&
  decide ((k : ℤ) * lok ≤ sgn * D * (vn : ℤ)) &&
  decide (sgn * D * (vn : ℤ) ≤ (k : ℤ) * hik) &&
  decide (0 ≤ (k : ℤ) * slo + D * (vn : ℤ)) &&
  (decide (vn = 1) || decide ((k : ℤ) * shi + D * ((vn : ℤ) - 1) < 0))

private def stepCheck (k : ℕ) (acc : Option (ℤ × ℤ)) : Option (ℤ × ℤ) :=
  match acc with
  | none => none
  | some (lo, hi) =>
    if stepOk k lo hi then some (lo + loTerm k, hi + hiTerm k) else none

private def foldSteps : ℕ → ℕ → ℕ → Option (ℤ × ℤ) → Option (ℤ × ℤ)
  | 0, start, len, acc => if len = 1 then stepCheck start acc else acc
  | fuel + 1, start, len, acc =>
    if len = 0 then acc
    else if len = 1 then stepCheck start acc
    else
      let half := len / 2
      foldSteps fuel (start + half) (len - half) (foldSteps fuel start half acc)

private lemma foldSteps_none (fuel start len : ℕ) :
    foldSteps fuel start len none = none := by
  induction fuel generalizing start len with
  | zero =>
    dsimp only [foldSteps]
    split_ifs <;> rfl
  | succ fuel ih =>
    dsimp only [foldSteps]
    split_ifs with h0 h1
    · rfl
    · rfl
    · rw [ih, ih]

private lemma stepCheck_eq (start : ℕ) (lo hi loEnd hiEnd : ℤ)
    (hstep : stepCheck start (some (lo, hi)) = some (loEnd, hiEnd)) :
    loEnd = lo + ∑ i ∈ Finset.Ico start (start + 1), loTerm i ∧
    hiEnd = hi + ∑ i ∈ Finset.Ico start (start + 1), hiTerm i ∧
    ∀ k ∈ Finset.Ico start (start + 1),
      let slo := if k % 2 = 1 then lo + ∑ i ∈ Finset.Ico start k, loTerm i
        else -(hi + ∑ i ∈ Finset.Ico start k, hiTerm i)
      let shi := if k % 2 = 1 then hi + ∑ i ∈ Finset.Ico start k, hiTerm i
        else -(lo + ∑ i ∈ Finset.Ico start k, loTerm i)
      0 < v k ∧
      (k : ℤ) * loTerm k ≤ (if k % 2 = 1 then 1 else -1) * D * (v k : ℤ) ∧
      (if k % 2 = 1 then 1 else -1) * D * (v k : ℤ) ≤ (k : ℤ) * hiTerm k ∧
      0 ≤ (k : ℤ) * slo + D * (v k : ℤ) ∧
      (v k = 1 ∨ (k : ℤ) * shi + D * ((v k : ℤ) - 1) < 0) := by
  dsimp only [stepCheck] at hstep
  cases hok : stepOk start lo hi with
  | false =>
    simp [hok] at hstep
  | true =>
    simp only [hok, ↓reduceIte, Option.some.injEq, Prod.ext_iff] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    simp only [stepOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨hv, h1⟩, h2⟩, h3⟩, h4⟩
    have hIco : Finset.Ico start (start + 1) = {start} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    refine ⟨?_, ?_, ?_⟩
    · simp [hIco]
    · simp [hIco]
    · intro k hk
      rw [hIco, Finset.mem_singleton] at hk
      subst hk
      simpa [v, loTerm, hiTerm] using And.intro hv (And.intro h1 (And.intro h2 (And.intro h3 h4)))

private lemma foldSteps_eq (fuel start len : ℕ) (hlen : len ≤ 2 ^ fuel) (lo hi loEnd hiEnd : ℤ)
    (hfold : foldSteps fuel start len (some (lo, hi)) = some (loEnd, hiEnd)) :
    loEnd = lo + ∑ i ∈ Finset.Ico start (start + len), loTerm i ∧
    hiEnd = hi + ∑ i ∈ Finset.Ico start (start + len), hiTerm i ∧
    ∀ k ∈ Finset.Ico start (start + len),
      let slo := if k % 2 = 1 then lo + ∑ i ∈ Finset.Ico start k, loTerm i
        else -(hi + ∑ i ∈ Finset.Ico start k, hiTerm i)
      let shi := if k % 2 = 1 then hi + ∑ i ∈ Finset.Ico start k, hiTerm i
        else -(lo + ∑ i ∈ Finset.Ico start k, loTerm i)
      0 < v k ∧
      (k : ℤ) * loTerm k ≤ (if k % 2 = 1 then 1 else -1) * D * (v k : ℤ) ∧
      (if k % 2 = 1 then 1 else -1) * D * (v k : ℤ) ≤ (k : ℤ) * hiTerm k ∧
      0 ≤ (k : ℤ) * slo + D * (v k : ℤ) ∧
      (v k = 1 ∨ (k : ℤ) * shi + D * ((v k : ℤ) - 1) < 0) := by
  induction fuel generalizing start len lo hi loEnd hiEnd with
  | zero =>
    have hlen_le : len ≤ 1 := by simpa using hlen
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlen_le with rfl | rfl
    · simp [foldSteps] at hfold
      rcases hfold with ⟨rfl, rfl⟩
      simp
    · exact stepCheck_eq start lo hi loEnd hiEnd hfold
  | succ fuel ih =>
    dsimp only [foldSteps] at hfold
    split_ifs at hfold with h0 h1
    · subst h0
      simp only [Option.some.injEq, Prod.ext_iff] at hfold
      rcases hfold with ⟨rfl, rfl⟩
      simp
    · subst h1
      exact stepCheck_eq start lo hi loEnd hiEnd hfold
    · set half := len / 2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hle1 : half ≤ 2 ^ fuel := by omega
      have hle2 : len - half ≤ 2 ^ fuel := by omega
      cases hleft : foldSteps fuel start half (some (lo, hi)) with
      | none =>
        rw [hleft, foldSteps_none] at hfold
        contradiction
      | some p1 =>
        rcases p1 with ⟨lo1, hi1⟩
        rw [hleft] at hfold
        obtain ⟨hlo1, hhi1, hk1⟩ := ih start half hle1 lo hi lo1 hi1 hleft
        obtain ⟨hlo2, hhi2, hk2⟩ := ih (start + half) (len - half) hle2 lo1 hi1 loEnd hiEnd hfold
        have hend : start + half + (len - half) = start + len := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [hlo2, hend, hlo1, add_assoc,
            Finset.sum_Ico_consecutive _ (by omega : start ≤ start + half)
              (by omega : start + half ≤ start + len)]
        · rw [hhi2, hend, hhi1, add_assoc,
            Finset.sum_Ico_consecutive _ (by omega : start ≤ start + half)
              (by omega : start + half ≤ start + len)]
        · intro k hk
          rw [Finset.mem_Ico] at hk
          by_cases hlt : k < start + half
          · exact hk1 k (Finset.mem_Ico.mpr ⟨hk.1, hlt⟩)
          · have hk2' := hk2 k (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            have hsum_lo : lo1 + ∑ i ∈ Finset.Ico (start + half) k, loTerm i =
                lo + ∑ i ∈ Finset.Ico start k, loTerm i := by
              rw [hlo1, add_assoc,
                Finset.sum_Ico_consecutive _ (by omega : start ≤ start + half) (by omega : start + half ≤ k)]
            have hsum_hi : hi1 + ∑ i ∈ Finset.Ico (start + half) k, hiTerm i =
                hi + ∑ i ∈ Finset.Ico start k, hiTerm i := by
              rw [hhi1, add_assoc,
                Finset.sum_Ico_consecutive _ (by omega : start ≤ start + half) (by omega : start + half ≤ k)]
            dsimp only at hk2' ⊢
            rw [hsum_lo, hsum_hi] at hk2'
            exact hk2'

private def GoodFrom3 (k : ℕ) : Prop :=
  let slo := if k % 2 = 1 then ∑ i ∈ Finset.Ico 3 k, loTerm i
    else -(∑ i ∈ Finset.Ico 3 k, hiTerm i)
  let shi := if k % 2 = 1 then ∑ i ∈ Finset.Ico 3 k, hiTerm i
    else -(∑ i ∈ Finset.Ico 3 k, loTerm i)
  0 < v k ∧
  (k : ℤ) * loTerm k ≤ (if k % 2 = 1 then 1 else -1) * D * (v k : ℤ) ∧
  (if k % 2 = 1 then 1 else -1) * D * (v k : ℤ) ≤ (k : ℤ) * hiTerm k ∧
  0 ≤ (k : ℤ) * slo + D * (v k : ℤ) ∧
  (v k = 1 ∨ (k : ℤ) * shi + D * ((v k : ℤ) - 1) < 0)

private lemma extend_sound (a len : ℕ) (ha : 3 ≤ a) (hlen : len ≤ 2 ^ 4)
    (lo0 hi0 lo1 hi1 : ℤ)
    (hlo0 : lo0 = ∑ i ∈ Finset.Ico 3 a, loTerm i)
    (hhi0 : hi0 = ∑ i ∈ Finset.Ico 3 a, hiTerm i)
    (hprev : ∀ k ∈ Finset.Ico 3 a, GoodFrom3 k)
    (hfold : foldSteps 4 a len (some (lo0, hi0)) = some (lo1, hi1)) :
    lo1 = ∑ i ∈ Finset.Ico 3 (a + len), loTerm i ∧
    hi1 = ∑ i ∈ Finset.Ico 3 (a + len), hiTerm i ∧
    ∀ k ∈ Finset.Ico 3 (a + len), GoodFrom3 k := by
  obtain ⟨hlo1, hhi1, hcur⟩ := foldSteps_eq 4 a len hlen lo0 hi0 lo1 hi1 hfold
  refine ⟨?_, ?_, ?_⟩
  · rw [hlo1, hlo0, Finset.sum_Ico_consecutive _ ha (by omega)]
  · rw [hhi1, hhi0, Finset.sum_Ico_consecutive _ ha (by omega)]
  · intro k hk
    rw [Finset.mem_Ico] at hk
    by_cases hlt : k < a
    · exact hprev k (Finset.mem_Ico.mpr ⟨hk.1, hlt⟩)
    · have hk' := hcur k (Finset.mem_Ico.mpr ⟨by omega, hk.2⟩)
      have hsum_lo : lo0 + ∑ i ∈ Finset.Ico a k, loTerm i = ∑ i ∈ Finset.Ico 3 k, loTerm i := by
        rw [hlo0, Finset.sum_Ico_consecutive _ ha (by omega)]
      have hsum_hi : hi0 + ∑ i ∈ Finset.Ico a k, hiTerm i = ∑ i ∈ Finset.Ico 3 k, hiTerm i := by
        rw [hhi0, Finset.sum_Ico_consecutive _ ha (by omega)]
      dsimp only at hk'
      rw [hsum_lo, hsum_hi] at hk'
      exact hk'

private lemma chunk0 : foldSteps 4 3 14 (some (0, 0)) = some (-587801087805, -587801087796) := rfl
private lemma chunk1 : foldSteps 4 17 14 (some (-587801087805, -587801087796)) = some (-322014900621, -322014900600) := rfl
private lemma chunk2 : foldSteps 4 31 14 (some (-322014900621, -322014900600)) = some (-32403528, -32403495) := rfl
private lemma chunk3 : foldSteps 4 45 14 (some (-32403528, -32403495)) = some (-172320545355, -172320545309) := rfl
private lemma chunk4 : foldSteps 4 59 14 (some (-172320545355, -172320545309)) = some (-136933963978, -136933963919) := rfl
private lemma chunk5 : foldSteps 4 73 14 (some (-136933963978, -136933963919)) = some (-114945889530, -114945889458) := rfl
private lemma chunk6 : foldSteps 4 87 14 (some (-114945889530, -114945889458)) = some (-19000401, -19000316) := rfl
private lemma chunk7 : foldSteps 4 101 14 (some (-19000401, -19000316)) = some (-87719204436, -87719204337) := rfl
private lemma chunk8 : foldSteps 4 115 14 (some (-87719204436, -87719204337)) = some (-78115058783, -78115058672) := rfl
private lemma chunk9 : foldSteps 4 129 14 (some (-78115058783, -78115058672)) = some (-69923534349, -69923534224) := rfl
private lemma chunk10 : foldSteps 4 143 14 (some (-69923534349, -69923534224)) = some (-63694248133, -63694247994) := rfl
private lemma chunk11 : foldSteps 4 157 14 (some (-63694248133, -63694247994)) = some (-58475473153, -58475473001) := rfl
private lemma chunk12 : foldSteps 4 171 14 (some (-58475473153, -58475473001)) = some (-54054205726, -54054205560) := rfl
private lemma chunk13 : foldSteps 4 185 14 (some (-54054205726, -54054205560)) = some (-2493607, -2493427) := rfl
private lemma chunk14 : foldSteps 4 199 2 (some (-2493607, -2493427)) = some (-49751237326, -49751237145) := rfl

private lemma good_all : ∀ k ∈ Finset.Ico 3 201, GoodFrom3 k := by
  have st0 := extend_sound 3 14 (by omega) (by norm_num) 0 0 (-587801087805) (-587801087796) rfl rfl (fun k hk => by simp at hk) chunk0
  have st1 := extend_sound 17 14 (by omega) (by norm_num) (-587801087805) (-587801087796) (-322014900621) (-322014900600) st0.1 st0.2.1 st0.2.2 chunk1
  have st2 := extend_sound 31 14 (by omega) (by norm_num) (-322014900621) (-322014900600) (-32403528) (-32403495) st1.1 st1.2.1 st1.2.2 chunk2
  have st3 := extend_sound 45 14 (by omega) (by norm_num) (-32403528) (-32403495) (-172320545355) (-172320545309) st2.1 st2.2.1 st2.2.2 chunk3
  have st4 := extend_sound 59 14 (by omega) (by norm_num) (-172320545355) (-172320545309) (-136933963978) (-136933963919) st3.1 st3.2.1 st3.2.2 chunk4
  have st5 := extend_sound 73 14 (by omega) (by norm_num) (-136933963978) (-136933963919) (-114945889530) (-114945889458) st4.1 st4.2.1 st4.2.2 chunk5
  have st6 := extend_sound 87 14 (by omega) (by norm_num) (-114945889530) (-114945889458) (-19000401) (-19000316) st5.1 st5.2.1 st5.2.2 chunk6
  have st7 := extend_sound 101 14 (by omega) (by norm_num) (-19000401) (-19000316) (-87719204436) (-87719204337) st6.1 st6.2.1 st6.2.2 chunk7
  have st8 := extend_sound 115 14 (by omega) (by norm_num) (-87719204436) (-87719204337) (-78115058783) (-78115058672) st7.1 st7.2.1 st7.2.2 chunk8
  have st9 := extend_sound 129 14 (by omega) (by norm_num) (-78115058783) (-78115058672) (-69923534349) (-69923534224) st8.1 st8.2.1 st8.2.2 chunk9
  have st10 := extend_sound 143 14 (by omega) (by norm_num) (-69923534349) (-69923534224) (-63694248133) (-63694247994) st9.1 st9.2.1 st9.2.2 chunk10
  have st11 := extend_sound 157 14 (by omega) (by norm_num) (-63694248133) (-63694247994) (-58475473153) (-58475473001) st10.1 st10.2.1 st10.2.2 chunk11
  have st12 := extend_sound 171 14 (by omega) (by norm_num) (-58475473153) (-58475473001) (-54054205726) (-54054205560) st11.1 st11.2.1 st11.2.2 chunk12
  have st13 := extend_sound 185 14 (by omega) (by norm_num) (-54054205726) (-54054205560) (-2493607) (-2493427) st12.1 st12.2.1 st12.2.2 chunk13
  have st14 := extend_sound 199 2 (by omega) (by norm_num) (-2493607) (-2493427) (-49751237326) (-49751237145) st13.1 st13.2.1 st13.2.2 chunk14
  exact st14.2.2

private lemma neg_one_pow_odd {k : ℕ} (hk : k % 2 = 1) : (-1 : ℚ) ^ (k - 1) = 1 := by
  have hdiv : k = 2 * (k / 2) + 1 := by omega
  rw [hdiv]
  simp [pow_mul]

private lemma neg_one_pow_even {k : ℕ} (hk_pos : 0 < k) (hk : k % 2 = 0) :
    (-1 : ℚ) ^ (k - 1) = -1 := by
  have hdiv : k - 1 = 2 * (k / 2 - 1) + 1 := by omega
  rw [hdiv, pow_add, pow_mul]
  norm_num

private lemma u_eq_v (u : ℕ → ℕ) (hu1 : u 1 = 1)
    (hleast : ∀ n ≥ 2, IsLeast {m : ℕ | 0 < m ∧ OMA.S_mo_457091.Cond u n m} (u n)) :
    ∀ k, 1 ≤ k → k ≤ 200 → u k = v k := by
  have hsound := good_all
  have hloTerm_le : ∀ k, 3 ≤ k → k ≤ 200 →
      (loTerm k : ℚ) / (D : ℚ) ≤ (-1 : ℚ) ^ (k - 1) * (v k : ℚ) / k := by
    intro k hk3 hk200
    have hs := hsound k (Finset.mem_Ico.mpr ⟨hk3, by omega⟩)
    dsimp only [GoodFrom3] at hs
    have hD : (0 : ℚ) < D := by norm_num [D]
    have hkQ : (0 : ℚ) < k := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hD hkQ]
    have hmulQ : (k : ℚ) * (loTerm k : ℚ) ≤
        ((if k % 2 = 1 then (1 : ℤ) else -1 : ℤ) : ℚ) * (D : ℚ) * (v k : ℚ) := by
      exact_mod_cast hs.2.1
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hif : k % 2 ≠ 1 := by omega
      rw [if_neg hif] at hmulQ
      simp only [Int.cast_neg, Int.cast_one] at hmulQ
      rw [neg_one_pow_even (by omega) hk0]
      linarith
    · rw [if_pos hk1] at hmulQ
      simp only [Int.cast_one] at hmulQ
      rw [neg_one_pow_odd hk1]
      linarith
  have hle_hiTerm : ∀ k, 3 ≤ k → k ≤ 200 →
      (-1 : ℚ) ^ (k - 1) * (v k : ℚ) / k ≤ (hiTerm k : ℚ) / (D : ℚ) := by
    intro k hk3 hk200
    have hs := hsound k (Finset.mem_Ico.mpr ⟨hk3, by omega⟩)
    dsimp only [GoodFrom3] at hs
    have hD : (0 : ℚ) < D := by norm_num [D]
    have hkQ : (0 : ℚ) < k := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hkQ hD]
    have hmulQ : ((if k % 2 = 1 then (1 : ℤ) else -1 : ℤ) : ℚ) * (D : ℚ) * (v k : ℚ) ≤
        (k : ℚ) * (hiTerm k : ℚ) := by
      exact_mod_cast hs.2.2.1
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hif : k % 2 ≠ 1 := by omega
      rw [if_neg hif] at hmulQ
      simp only [Int.cast_neg, Int.cast_one] at hmulQ
      rw [neg_one_pow_even (by omega) hk0]
      linarith
    · rw [if_pos hk1] at hmulQ
      simp only [Int.cast_one] at hmulQ
      rw [neg_one_pow_odd hk1]
      linarith
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1 hk200
    rcases lt_trichotomy k 2 with hk_lt | rfl | hk3
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      rw [hu1]
      decide
    · have h12 : Finset.Ico 1 2 = {1} := by decide
      have hS2 : OMA.S_mo_457091.S u 2 = 1 := by
        simp [OMA.S_mo_457091.S, h12, hu1]
      have hcond2 : ∀ m : ℕ, OMA.S_mo_457091.Cond u 2 m ↔ 2 ≤ m := by
        intro m
        simp only [OMA.S_mo_457091.Cond, hS2]
        norm_num
        constructor
        · intro h
          have : (2 : ℚ) ≤ m := by linarith
          exact_mod_cast this
        · intro hm
          have : (2 : ℚ) ≤ m := by exact_mod_cast hm
          linarith
      have h2 := hleast 2 (le_refl 2)
      have hu2_ge : 2 ≤ u 2 := (hcond2 (u 2)).mp h2.1.2
      have hu2_le : u 2 ≤ 2 := h2.2 ⟨by omega, (hcond2 2).mpr (le_refl 2)⟩
      have hu2 : u 2 = 2 := by omega
      rw [hu2]
      decide
    · have hu2 : u 2 = 2 := by
        have hv2 : v 2 = 2 := by decide
        rw [← hv2]
        exact ih 2 (by omega) (by omega) (by omega)
      have hS3 : OMA.S_mo_457091.S u 3 = 0 := by
        have h13 : Finset.Ico 1 3 = {1, 2} := by decide
        simp only [OMA.S_mo_457091.S, h13]
        rw [Finset.sum_pair (by decide)]
        norm_num [hu1, hu2]
      have hSk_eq : OMA.S_mo_457091.S u k =
          ∑ i ∈ Finset.Ico 3 k, (-1 : ℚ) ^ (i - 1) * (v i : ℚ) / i := by
        unfold OMA.S_mo_457091.S
        rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 3) (by omega : 3 ≤ k)]
        change OMA.S_mo_457091.S u 3 + _ = _
        rw [hS3, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        rw [ih i hi.2 (by omega) (by omega)]
      have hS_lo : ((∑ i ∈ Finset.Ico 3 k, loTerm i : ℤ) : ℚ) / (D : ℚ) ≤
          OMA.S_mo_457091.S u k := by
        rw [hSk_eq, Int.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        exact hloTerm_le i hi.1 (by omega)
      have hS_hi : OMA.S_mo_457091.S u k ≤
          ((∑ i ∈ Finset.Ico 3 k, hiTerm i : ℤ) : ℚ) / (D : ℚ) := by
        rw [hSk_eq, Int.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        exact hle_hiTerm i hi.1 (by omega)
      have hstep := hsound k (Finset.mem_Ico.mpr ⟨hk3, by omega⟩)
      dsimp only [GoodFrom3] at hstep
      rcases hstep with ⟨hvk_pos, _, _, hvk_lo, hvk_hi⟩
      have hD : (0 : ℚ) < D := by norm_num [D]
      have hkQ : (0 : ℚ) < k := Nat.cast_pos.mpr (by omega)
      have hsigned_lo : ((if k % 2 = 1 then ∑ i ∈ Finset.Ico 3 k, loTerm i
          else -(∑ i ∈ Finset.Ico 3 k, hiTerm i) : ℤ) : ℚ) / (D : ℚ) ≤
          (-1 : ℚ) ^ (k - 1) * OMA.S_mo_457091.S u k := by
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
        · have hif : k % 2 ≠ 1 := by omega
          rw [neg_one_pow_even (by omega) hk0, if_neg hif, Int.cast_neg, neg_div]
          linarith
        · rw [neg_one_pow_odd hk1, if_pos hk1]
          linarith
      have hsigned_hi : (-1 : ℚ) ^ (k - 1) * OMA.S_mo_457091.S u k ≤
          ((if k % 2 = 1 then ∑ i ∈ Finset.Ico 3 k, hiTerm i
          else -(∑ i ∈ Finset.Ico 3 k, loTerm i) : ℤ) : ℚ) / (D : ℚ) := by
        rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
        · have hif : k % 2 ≠ 1 := by omega
          rw [neg_one_pow_even (by omega) hk0, if_neg hif, Int.cast_neg, neg_div]
          linarith
        · rw [neg_one_pow_odd hk1, if_pos hk1]
          linarith
      have hloQ : (0 : ℚ) ≤ (k : ℚ) * (((if k % 2 = 1 then ∑ i ∈ Finset.Ico 3 k, loTerm i
          else -(∑ i ∈ Finset.Ico 3 k, hiTerm i) : ℤ) : ℚ)) + (D : ℚ) * (v k : ℚ) := by
        exact_mod_cast hvk_lo
      have hcond_vk : OMA.S_mo_457091.Cond u k (v k) := by
        rw [OMA.S_mo_457091.Cond]
        have hprod : (0 : ℚ) ≤ (k : ℚ) * (D : ℚ) *
            ((-1 : ℚ) ^ (k - 1) * OMA.S_mo_457091.S u k + (v k : ℚ) / k) := by
          have h1 : (k : ℚ) * ((if k % 2 = 1 then ∑ i ∈ Finset.Ico 3 k, loTerm i
              else -(∑ i ∈ Finset.Ico 3 k, hiTerm i) : ℤ) : ℚ) ≤
              (k : ℚ) * (D : ℚ) * ((-1 : ℚ) ^ (k - 1) * OMA.S_mo_457091.S u k) := by
            have := mul_le_mul_of_nonneg_left hsigned_lo (mul_nonneg hkQ.le hD.le)
            have hdiv : (k : ℚ) * (D : ℚ) * (((if k % 2 = 1 then ∑ i ∈ Finset.Ico 3 k, loTerm i
                else -(∑ i ∈ Finset.Ico 3 k, hiTerm i) : ℤ) : ℚ) / (D : ℚ)) =
                (k : ℚ) * ((if k % 2 = 1 then ∑ i ∈ Finset.Ico 3 k, loTerm i
                else -(∑ i ∈ Finset.Ico 3 k, hiTerm i) : ℤ) : ℚ) := by
              field_simp [hD.ne']
            linarith
          have h2 : (k : ℚ) * (D : ℚ) * ((v k : ℚ) / k) = (D : ℚ) * (v k : ℚ) := by
            field_simp [hkQ.ne']
          linarith
        exact nonneg_of_mul_nonneg_right hprod (mul_pos hkQ hD)
      have hk_least := hleast k (by omega)
      have hu_le : u k ≤ v k := hk_least.2 ⟨hvk_pos, hcond_vk⟩
      rcases hvk_hi with hv1 | hvk_lt
      · have hu_pos : 0 < u k := hk_least.1.1
        omega
      · have hhiQ : (k : ℚ) * (((if k % 2 = 1 then ∑ i ∈ Finset.Ico 3 k, hiTerm i
            else -(∑ i ∈ Finset.Ico 3 k, loTerm i) : ℤ) : ℚ)) +
            (D : ℚ) * ((v k : ℚ) - 1) < 0 := by
          exact_mod_cast hvk_lt
        by_contra hne
        have huk_lt : u k ≤ v k - 1 := by omega
        have huk_leQ : (u k : ℚ) ≤ (v k : ℚ) - 1 := by
          have : (u k : ℤ) ≤ (v k : ℤ) - 1 := by omega
          exact_mod_cast this
        have hcond_u := hk_least.1.2
        rw [OMA.S_mo_457091.Cond] at hcond_u
        have hprod1 : 0 ≤ (k : ℚ) * (D : ℚ) *
            ((-1 : ℚ) ^ (k - 1) * OMA.S_mo_457091.S u k + (u k : ℚ) / k) :=
          mul_nonneg (mul_nonneg hkQ.le hD.le) hcond_u
        have h1 : (k : ℚ) * (D : ℚ) * ((-1 : ℚ) ^ (k - 1) * OMA.S_mo_457091.S u k) ≤
            (k : ℚ) * ((if k % 2 = 1 then ∑ i ∈ Finset.Ico 3 k, hiTerm i
            else -(∑ i ∈ Finset.Ico 3 k, loTerm i) : ℤ) : ℚ) := by
          have := mul_le_mul_of_nonneg_left hsigned_hi (mul_nonneg hkQ.le hD.le)
          have hdiv : (k : ℚ) * (D : ℚ) * (((if k % 2 = 1 then ∑ i ∈ Finset.Ico 3 k, hiTerm i
              else -(∑ i ∈ Finset.Ico 3 k, loTerm i) : ℤ) : ℚ) / (D : ℚ)) =
              (k : ℚ) * ((if k % 2 = 1 then ∑ i ∈ Finset.Ico 3 k, hiTerm i
              else -(∑ i ∈ Finset.Ico 3 k, loTerm i) : ℤ) : ℚ) := by
            field_simp [hD.ne']
          linarith
        have h2 : (k : ℚ) * (D : ℚ) * ((u k : ℚ) / k) = (D : ℚ) * (u k : ℚ) := by
          field_simp [hkQ.ne']
        have h3 : (D : ℚ) * (u k : ℚ) ≤ (D : ℚ) * ((v k : ℚ) - 1) :=
          mul_le_mul_of_nonneg_left huk_leQ hD.le
        linarith

private def mapRange : ℕ → ℕ → ℕ → List ℕ
  | 0, start, len => if len = 1 then [v start] else []
  | fuel + 1, start, len =>
    if len = 0 then []
    else if len = 1 then [v start]
    else
      let half := len / 2
      mapRange fuel start half ++ mapRange fuel (start + half) (len - half)

private lemma range'_add_eq (s m n : ℕ) :
    List.range' s (m + n) = List.range' s m ++ List.range' (s + m) n := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    simp only [Nat.succ_add, List.range', List.cons_append]
    rw [ih (s + 1), Nat.add_assoc, add_comm 1 m]

private lemma mapRange_eq (fuel start len : ℕ) (hlen : len ≤ 2 ^ fuel) :
    mapRange fuel start len = (List.range' start len).map v := by
  induction fuel generalizing start len with
  | zero =>
    have hlen_le : len ≤ 1 := by simpa using hlen
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlen_le with rfl | rfl <;>
      simp [mapRange, List.range']
  | succ fuel ih =>
    dsimp only [mapRange]
    split_ifs with h0 h1
    · subst h0; simp
    · subst h1; simp [List.range']
    · set half := len / 2
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hle1 : half ≤ 2 ^ fuel := by omega
      have hle2 : len - half ≤ 2 ^ fuel := by omega
      rw [ih start half hle1, ih (start + half) (len - half) hle2]
      have hadd : half + (len - half) = len := by omega
      conv_rhs => rw [← hadd, range'_add_eq, List.map_append]

private def targetChain : List (Fin 3) := [0, 2, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1]

private lemma targetChain_chain : targetChain.IsChain OMA.S_mo_457091.Next := by decide

private lemma targetChain_words :
    mapRange 8 51 150 = ((targetChain.map OMA.S_mo_457091.word).flatten).take 150 := by decide

end OMA.P_mo_457091

/-- Proof of MathOverflow 457091 on `51 ≤ n ≤ 200`: chunked binary-folded integer
interval enclosure verifies `u 1..u 200`, matching the prefix of `A, B2, A, B1, ...`. -/
theorem OMA.solution : type_of% @OMA.S_mo_457091.main := by
  intro u hu1 hleast
  refine ⟨OMA.P_mo_457091.targetChain, OMA.P_mo_457091.targetChain_chain, ?_⟩
  rw [← OMA.P_mo_457091.targetChain_words, OMA.P_mo_457091.mapRange_eq 8 51 150 (by norm_num)]
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range'] at hk
  exact OMA.P_mo_457091.u_eq_v u hu1 hleast k (by omega) (by omega)

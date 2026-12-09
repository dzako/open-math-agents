import OMAStatements.S_oeis_a330745

open OMA.S_oeis_a330745

private lemma a_0 : a 0 = (1, []) := rfl
private lemma a_1 : a 1 = (2, [1]) := by rw [a, a_0]; decide
private lemma a_2 : a 2 = (4, [2]) := by rw [a, a_1]; decide
private lemma a_3 : a 3 = (6, [1, 1]) := by rw [a, a_2]; decide
private lemma a_4 : a 4 = (12, [2, 1]) := by rw [a, a_3]; decide
private lemma a_5 : a 5 = (24, [3, 1]) := by rw [a, a_4]; decide
private lemma a_6 : a 6 = (48, [4, 1]) := by rw [a, a_5]; decide
private lemma a_7 : a 7 = (60, [2, 1, 1]) := by rw [a, a_6]; decide
private lemma a_8 : a 8 = (120, [3, 1, 1]) := by rw [a, a_7]; decide
private lemma a_9 : a 9 = (240, [4, 1, 1]) := by rw [a, a_8]; decide
private lemma a_10 : a 10 = (360, [3, 2, 1]) := by rw [a, a_9]; decide
private lemma a_11 : a 11 = (720, [4, 2, 1]) := by rw [a, a_10]; decide
private lemma a_12 : a 12 = (1260, [2, 2, 1, 1]) := by rw [a, a_11]; decide
private lemma a_13 : a 13 = (2520, [3, 2, 1, 1]) := by rw [a, a_12]; decide
private lemma a_14 : a 14 = (5040, [4, 2, 1, 1]) := by rw [a, a_13]; decide
private lemma a_15 : a 15 = (10080, [5, 2, 1, 1]) := by rw [a, a_14]; decide
private lemma a_16 : a 16 = (20160, [6, 2, 1, 1]) := by rw [a, a_15]; decide
private lemma a_17 : a 17 = (27720, [3, 2, 1, 1, 1]) := by rw [a, a_16]; decide
private lemma a_18 : a 18 = (55440, [4, 2, 1, 1, 1]) := by rw [a, a_17]; decide
private lemma a_19 : a 19 = (110880, [5, 2, 1, 1, 1]) := by rw [a, a_18]; decide
private lemma a_20 : a 20 = (221760, [6, 2, 1, 1, 1]) := by rw [a, a_19]; decide
private lemma a_21 : a 21 = (332640, [5, 3, 1, 1, 1]) := by rw [a, a_20]; decide
private lemma a_22 : a 22 = (665280, [6, 3, 1, 1, 1]) := by rw [a, a_21]; decide
private lemma a_23 : a 23 = (1081080, [3, 3, 1, 1, 1, 1]) := by rw [a, a_22]; decide
private lemma a_24 : a 24 = (2162160, [4, 3, 1, 1, 1, 1]) := by rw [a, a_23]; decide
private lemma a_25 : a 25 = (4324320, [5, 3, 1, 1, 1, 1]) := by rw [a, a_24]; decide
private lemma a_26 : a 26 = (8648640, [6, 3, 1, 1, 1, 1]) := by rw [a, a_25]; decide
private lemma a_27 : a 27 = (17297280, [7, 3, 1, 1, 1, 1]) := by rw [a, a_26]; decide
private lemma a_28 : a 28 = (21621600, [5, 3, 2, 1, 1, 1]) := by rw [a, a_27]; decide
private lemma a_29 : a 29 = (43243200, [6, 3, 2, 1, 1, 1]) := by rw [a, a_28]; decide
private lemma a_30 : a 30 = (73513440, [5, 3, 1, 1, 1, 1, 1]) := by rw [a, a_29]; decide
private lemma a_31 : a 31 = (147026880, [6, 3, 1, 1, 1, 1, 1]) := by rw [a, a_30]; decide
private lemma a_32 : a 32 = (294053760, [7, 3, 1, 1, 1, 1, 1]) := by rw [a, a_31]; decide
private lemma a_33 : a 33 = (367567200, [5, 3, 2, 1, 1, 1, 1]) := by rw [a, a_32]; decide
private lemma a_34 : a 34 = (735134400, [6, 3, 2, 1, 1, 1, 1]) := by rw [a, a_33]; decide
private lemma a_35 : a 35 = (1396755360, [5, 3, 1, 1, 1, 1, 1, 1]) := by rw [a, a_34]; decide
private lemma a_36 : a 36 = (2793510720, [6, 3, 1, 1, 1, 1, 1, 1]) := by rw [a, a_35]; decide
private lemma a_37 : a 37 = (5587021440, [7, 3, 1, 1, 1, 1, 1, 1]) := by rw [a, a_36]; decide
private lemma a_38 : a 38 = (6983776800, [5, 3, 2, 1, 1, 1, 1, 1]) := by rw [a, a_37]; decide
private lemma a_39 : a 39 = (13967553600, [6, 3, 2, 1, 1, 1, 1, 1]) := by rw [a, a_38]; decide
private lemma a_40 : a 40 = (27935107200, [7, 3, 2, 1, 1, 1, 1, 1]) := by rw [a, a_39]; decide
private lemma a_41 : a 41 = (48886437600, [5, 3, 2, 2, 1, 1, 1, 1]) := by rw [a, a_40]; decide
private lemma a_42 : a 42 = (97772875200, [6, 3, 2, 2, 1, 1, 1, 1]) := by rw [a, a_41]; decide
private lemma a_43 : a 43 = (160626866400, [5, 3, 2, 1, 1, 1, 1, 1, 1]) := by rw [a, a_42]; decide
private lemma a_44 : a 44 = (321253732800, [6, 3, 2, 1, 1, 1, 1, 1, 1]) := by rw [a, a_43]; decide
private lemma a_45 : a 45 = (642507465600, [7, 3, 2, 1, 1, 1, 1, 1, 1]) := by rw [a, a_44]; decide
private lemma a_46 : a 46 = (1124388064800, [5, 3, 2, 2, 1, 1, 1, 1, 1]) := by rw [a, a_45]; decide
private lemma a_47 : a 47 = (2248776129600, [6, 3, 2, 2, 1, 1, 1, 1, 1]) := by rw [a, a_46]; decide
private lemma a_48 : a 48 = (4497552259200, [7, 3, 2, 2, 1, 1, 1, 1, 1]) := by rw [a, a_47]; decide
private lemma a_49 : a 49 = (8995104518400, [8, 3, 2, 2, 1, 1, 1, 1, 1]) := by rw [a, a_48]; decide
private lemma a_50 : a 50 = (13492656777600, [7, 4, 2, 2, 1, 1, 1, 1, 1]) := by rw [a, a_49]; decide
private lemma a_51 : a 51 = (26985313555200, [8, 4, 2, 2, 1, 1, 1, 1, 1]) := by rw [a, a_50]; decide
private lemma a_52 : a 52 = (48910880818800, [4, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by rw [a, a_51]; decide
private lemma a_53 : a 53 = (97821761637600, [5, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by rw [a, a_52]; decide
private lemma a_54 : a 54 = (195643523275200, [6, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by rw [a, a_53]; decide
private lemma a_55 : a 55 = (391287046550400, [7, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by rw [a, a_54]; decide
private lemma a_56 : a 56 = (782574093100800, [8, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by rw [a, a_55]; decide
private lemma a_57 : a 57 = (1516237305382800, [4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by rw [a, a_56]; decide
private lemma a_58 : a 58 = (3032474610765600, [5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by rw [a, a_57]; decide
private lemma a_59 : a 59 = (6064949221531200, [6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by rw [a, a_58]; decide
private lemma a_60 : a 60 = (12129898443062400, [7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by rw [a, a_59]; decide
private lemma a_61 : a 61 = (24259796886124800, [8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by rw [a, a_60]; decide
private lemma a_62 : a 62 = (48519593772249600, [9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by rw [a, a_61]; decide
private lemma a_63 : a 63 = (97039187544499200, [10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by rw [a, a_62]; decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330745.main) := by
  intro h
  have hv : value [6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] = 74801040398884800 := by decide
  have ht1 : tau [6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] = 64512 := rfl
  have ht2 : tau [10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1] = 63360 := rfl
  have hbad := h.2 63 [6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]
  rw [a_63, hv, ht1, ht2] at hbad
  omega

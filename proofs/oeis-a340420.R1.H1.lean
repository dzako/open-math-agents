import OMAReductions.R_oeis_a340420_R1
import Mathlib

-- READY step oeis-a340420.R1.H1 | PR 113838 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a340420

open OMA.S_oeis_a340420

lemma reach_of {x y : ℕ} (h : step x = y) (hy : ∃ k : ℕ, step^[k] y = 1) : ∃ k : ℕ, step^[k] x = 1 := by
  obtain ⟨k, hk⟩ := hy
  exact ⟨k + 1, by rw [Function.iterate_succ_apply, h, hk]⟩

lemma r1 : ∃ k : ℕ, step^[k] 1 = 1 := ⟨0, rfl⟩

lemma r2 : ∃ k : ℕ, step^[k] 2 = 1 := reach_of (x := 2) (y := 1) (by unfold step; norm_num) r1
lemma r4 : ∃ k : ℕ, step^[k] 4 = 1 := reach_of (x := 4) (y := 2) (by unfold step; norm_num) r2
lemma r8 : ∃ k : ℕ, step^[k] 8 = 1 := reach_of (x := 8) (y := 4) (by unfold step; norm_num) r4
lemma r9 : ∃ k : ℕ, step^[k] 9 = 1 := reach_of (x := 9) (y := 8) (by unfold step; norm_num) r8
lemma r16 : ∃ k : ℕ, step^[k] 16 = 1 := reach_of (x := 16) (y := 8) (by unfold step; norm_num) r8
lemma r5 : ∃ k : ℕ, step^[k] 5 = 1 := reach_of (x := 5) (y := 16) (by unfold step; norm_num) r16
lemma r18 : ∃ k : ℕ, step^[k] 18 = 1 := reach_of (x := 18) (y := 9) (by unfold step; norm_num) r9
lemma r32 : ∃ k : ℕ, step^[k] 32 = 1 := reach_of (x := 32) (y := 16) (by unfold step; norm_num) r16
lemma r10 : ∃ k : ℕ, step^[k] 10 = 1 := reach_of (x := 10) (y := 5) (by unfold step; norm_num) r5
lemma r33 : ∃ k : ℕ, step^[k] 33 = 1 := reach_of (x := 33) (y := 32) (by unfold step; norm_num) r32
lemma r36 : ∃ k : ℕ, step^[k] 36 = 1 := reach_of (x := 36) (y := 18) (by unfold step; norm_num) r18
lemma r64 : ∃ k : ℕ, step^[k] 64 = 1 := reach_of (x := 64) (y := 32) (by unfold step; norm_num) r32
lemma r3 : ∃ k : ℕ, step^[k] 3 = 1 := reach_of (x := 3) (y := 10) (by unfold step; norm_num) r10
lemma r20 : ∃ k : ℕ, step^[k] 20 = 1 := reach_of (x := 20) (y := 10) (by unfold step; norm_num) r10
lemma r65 : ∃ k : ℕ, step^[k] 65 = 1 := reach_of (x := 65) (y := 64) (by unfold step; norm_num) r64
lemma r66 : ∃ k : ℕ, step^[k] 66 = 1 := reach_of (x := 66) (y := 33) (by unfold step; norm_num) r33
lemma r72 : ∃ k : ℕ, step^[k] 72 = 1 := reach_of (x := 72) (y := 36) (by unfold step; norm_num) r36
lemma r6 : ∃ k : ℕ, step^[k] 6 = 1 := reach_of (x := 6) (y := 3) (by unfold step; norm_num) r3
lemma r21 : ∃ k : ℕ, step^[k] 21 = 1 := reach_of (x := 21) (y := 20) (by unfold step; norm_num) r20
lemma r40 : ∃ k : ℕ, step^[k] 40 = 1 := reach_of (x := 40) (y := 20) (by unfold step; norm_num) r20
lemma r130 : ∃ k : ℕ, step^[k] 130 = 1 := reach_of (x := 130) (y := 65) (by unfold step; norm_num) r65
lemma r12 : ∃ k : ℕ, step^[k] 12 = 1 := reach_of (x := 12) (y := 6) (by unfold step; norm_num) r6
lemma r13 : ∃ k : ℕ, step^[k] 13 = 1 := reach_of (x := 13) (y := 40) (by unfold step; norm_num) r40
lemma r42 : ∃ k : ℕ, step^[k] 42 = 1 := reach_of (x := 42) (y := 21) (by unfold step; norm_num) r21
lemma r43 : ∃ k : ℕ, step^[k] 43 = 1 := reach_of (x := 43) (y := 130) (by unfold step; norm_num) r130
lemma r80 : ∃ k : ℕ, step^[k] 80 = 1 := reach_of (x := 80) (y := 40) (by unfold step; norm_num) r40
lemma r24 : ∃ k : ℕ, step^[k] 24 = 1 := reach_of (x := 24) (y := 12) (by unfold step; norm_num) r12
lemma r26 : ∃ k : ℕ, step^[k] 26 = 1 := reach_of (x := 26) (y := 13) (by unfold step; norm_num) r13
lemma r81 : ∃ k : ℕ, step^[k] 81 = 1 := reach_of (x := 81) (y := 80) (by unfold step; norm_num) r80
lemma r84 : ∃ k : ℕ, step^[k] 84 = 1 := reach_of (x := 84) (y := 42) (by unfold step; norm_num) r42
lemma r86 : ∃ k : ℕ, step^[k] 86 = 1 := reach_of (x := 86) (y := 43) (by unfold step; norm_num) r43
lemma r160 : ∃ k : ℕ, step^[k] 160 = 1 := reach_of (x := 160) (y := 80) (by unfold step; norm_num) r80
lemma r25 : ∃ k : ℕ, step^[k] 25 = 1 := reach_of (x := 25) (y := 24) (by unfold step; norm_num) r24
lemma r27 : ∃ k : ℕ, step^[k] 27 = 1 := reach_of (x := 27) (y := 26) (by unfold step; norm_num) r26
lemma r48 : ∃ k : ℕ, step^[k] 48 = 1 := reach_of (x := 48) (y := 24) (by unfold step; norm_num) r24
lemma r52 : ∃ k : ℕ, step^[k] 52 = 1 := reach_of (x := 52) (y := 26) (by unfold step; norm_num) r26
lemma r53 : ∃ k : ℕ, step^[k] 53 = 1 := reach_of (x := 53) (y := 160) (by unfold step; norm_num) r160
lemma r85 : ∃ k : ℕ, step^[k] 85 = 1 := reach_of (x := 85) (y := 84) (by unfold step; norm_num) r84
lemma r87 : ∃ k : ℕ, step^[k] 87 = 1 := reach_of (x := 87) (y := 86) (by unfold step; norm_num) r86
lemma r161 : ∃ k : ℕ, step^[k] 161 = 1 := reach_of (x := 161) (y := 160) (by unfold step; norm_num) r160
lemma r17 : ∃ k : ℕ, step^[k] 17 = 1 := reach_of (x := 17) (y := 52) (by unfold step; norm_num) r52
lemma r49 : ∃ k : ℕ, step^[k] 49 = 1 := reach_of (x := 49) (y := 48) (by unfold step; norm_num) r48
lemma r50 : ∃ k : ℕ, step^[k] 50 = 1 := reach_of (x := 50) (y := 25) (by unfold step; norm_num) r25
lemma r54 : ∃ k : ℕ, step^[k] 54 = 1 := reach_of (x := 54) (y := 27) (by unfold step; norm_num) r27
lemma r96 : ∃ k : ℕ, step^[k] 96 = 1 := reach_of (x := 96) (y := 48) (by unfold step; norm_num) r48
lemma r322 : ∃ k : ℕ, step^[k] 322 = 1 := reach_of (x := 322) (y := 161) (by unfold step; norm_num) r161
lemma r34 : ∃ k : ℕ, step^[k] 34 = 1 := reach_of (x := 34) (y := 17) (by unfold step; norm_num) r17
lemma r51 : ∃ k : ℕ, step^[k] 51 = 1 := reach_of (x := 51) (y := 50) (by unfold step; norm_num) r50
lemma r55 : ∃ k : ℕ, step^[k] 55 = 1 := reach_of (x := 55) (y := 54) (by unfold step; norm_num) r54
lemma r98 : ∃ k : ℕ, step^[k] 98 = 1 := reach_of (x := 98) (y := 49) (by unfold step; norm_num) r49
lemma r100 : ∃ k : ℕ, step^[k] 100 = 1 := reach_of (x := 100) (y := 50) (by unfold step; norm_num) r50
lemma r107 : ∃ k : ℕ, step^[k] 107 = 1 := reach_of (x := 107) (y := 322) (by unfold step; norm_num) r322
lemma r11 : ∃ k : ℕ, step^[k] 11 = 1 := reach_of (x := 11) (y := 34) (by unfold step; norm_num) r34
lemma r35 : ∃ k : ℕ, step^[k] 35 = 1 := reach_of (x := 35) (y := 34) (by unfold step; norm_num) r34
lemma r68 : ∃ k : ℕ, step^[k] 68 = 1 := reach_of (x := 68) (y := 34) (by unfold step; norm_num) r34
lemma r99 : ∃ k : ℕ, step^[k] 99 = 1 := reach_of (x := 99) (y := 98) (by unfold step; norm_num) r98
lemma r110 : ∃ k : ℕ, step^[k] 110 = 1 := reach_of (x := 110) (y := 55) (by unfold step; norm_num) r55
lemma r214 : ∃ k : ℕ, step^[k] 214 = 1 := reach_of (x := 214) (y := 107) (by unfold step; norm_num) r107
lemma r22 : ∃ k : ℕ, step^[k] 22 = 1 := reach_of (x := 22) (y := 11) (by unfold step; norm_num) r11
lemma r69 : ∃ k : ℕ, step^[k] 69 = 1 := reach_of (x := 69) (y := 68) (by unfold step; norm_num) r68
lemma r70 : ∃ k : ℕ, step^[k] 70 = 1 := reach_of (x := 70) (y := 35) (by unfold step; norm_num) r35
lemma r71 : ∃ k : ℕ, step^[k] 71 = 1 := reach_of (x := 71) (y := 214) (by unfold step; norm_num) r214
lemma r220 : ∃ k : ℕ, step^[k] 220 = 1 := reach_of (x := 220) (y := 110) (by unfold step; norm_num) r110
lemma r7 : ∃ k : ℕ, step^[k] 7 = 1 := reach_of (x := 7) (y := 22) (by unfold step; norm_num) r22
lemma r23 : ∃ k : ℕ, step^[k] 23 = 1 := reach_of (x := 23) (y := 70) (by unfold step; norm_num) r70
lemma r44 : ∃ k : ℕ, step^[k] 44 = 1 := reach_of (x := 44) (y := 22) (by unfold step; norm_num) r22
lemma r73 : ∃ k : ℕ, step^[k] 73 = 1 := reach_of (x := 73) (y := 220) (by unfold step; norm_num) r220
lemma r142 : ∃ k : ℕ, step^[k] 142 = 1 := reach_of (x := 142) (y := 71) (by unfold step; norm_num) r71
lemma r14 : ∃ k : ℕ, step^[k] 14 = 1 := reach_of (x := 14) (y := 7) (by unfold step; norm_num) r7
lemma r45 : ∃ k : ℕ, step^[k] 45 = 1 := reach_of (x := 45) (y := 44) (by unfold step; norm_num) r44
lemma r46 : ∃ k : ℕ, step^[k] 46 = 1 := reach_of (x := 46) (y := 23) (by unfold step; norm_num) r23
lemma r47 : ∃ k : ℕ, step^[k] 47 = 1 := reach_of (x := 47) (y := 142) (by unfold step; norm_num) r142
lemma r88 : ∃ k : ℕ, step^[k] 88 = 1 := reach_of (x := 88) (y := 44) (by unfold step; norm_num) r44
lemma r146 : ∃ k : ℕ, step^[k] 146 = 1 := reach_of (x := 146) (y := 73) (by unfold step; norm_num) r73
lemma r15 : ∃ k : ℕ, step^[k] 15 = 1 := reach_of (x := 15) (y := 14) (by unfold step; norm_num) r14
lemma r28 : ∃ k : ℕ, step^[k] 28 = 1 := reach_of (x := 28) (y := 14) (by unfold step; norm_num) r14
lemma r29 : ∃ k : ℕ, step^[k] 29 = 1 := reach_of (x := 29) (y := 88) (by unfold step; norm_num) r88
lemma r90 : ∃ k : ℕ, step^[k] 90 = 1 := reach_of (x := 90) (y := 45) (by unfold step; norm_num) r45
lemma r92 : ∃ k : ℕ, step^[k] 92 = 1 := reach_of (x := 92) (y := 46) (by unfold step; norm_num) r46
lemma r94 : ∃ k : ℕ, step^[k] 94 = 1 := reach_of (x := 94) (y := 47) (by unfold step; norm_num) r47
lemma r292 : ∃ k : ℕ, step^[k] 292 = 1 := reach_of (x := 292) (y := 146) (by unfold step; norm_num) r146
lemma r30 : ∃ k : ℕ, step^[k] 30 = 1 := reach_of (x := 30) (y := 15) (by unfold step; norm_num) r15
lemma r31 : ∃ k : ℕ, step^[k] 31 = 1 := reach_of (x := 31) (y := 94) (by unfold step; norm_num) r94
lemma r56 : ∃ k : ℕ, step^[k] 56 = 1 := reach_of (x := 56) (y := 28) (by unfold step; norm_num) r28
lemma r58 : ∃ k : ℕ, step^[k] 58 = 1 := reach_of (x := 58) (y := 29) (by unfold step; norm_num) r29
lemma r91 : ∃ k : ℕ, step^[k] 91 = 1 := reach_of (x := 91) (y := 90) (by unfold step; norm_num) r90
lemma r93 : ∃ k : ℕ, step^[k] 93 = 1 := reach_of (x := 93) (y := 92) (by unfold step; norm_num) r92
lemma r95 : ∃ k : ℕ, step^[k] 95 = 1 := reach_of (x := 95) (y := 94) (by unfold step; norm_num) r94
lemma r97 : ∃ k : ℕ, step^[k] 97 = 1 := reach_of (x := 97) (y := 292) (by unfold step; norm_num) r292
lemma r184 : ∃ k : ℕ, step^[k] 184 = 1 := reach_of (x := 184) (y := 92) (by unfold step; norm_num) r92
lemma r19 : ∃ k : ℕ, step^[k] 19 = 1 := reach_of (x := 19) (y := 58) (by unfold step; norm_num) r58
lemma r57 : ∃ k : ℕ, step^[k] 57 = 1 := reach_of (x := 57) (y := 56) (by unfold step; norm_num) r56
lemma r60 : ∃ k : ℕ, step^[k] 60 = 1 := reach_of (x := 60) (y := 30) (by unfold step; norm_num) r30
lemma r61 : ∃ k : ℕ, step^[k] 61 = 1 := reach_of (x := 61) (y := 184) (by unfold step; norm_num) r184
lemma r62 : ∃ k : ℕ, step^[k] 62 = 1 := reach_of (x := 62) (y := 31) (by unfold step; norm_num) r31
lemma r112 : ∃ k : ℕ, step^[k] 112 = 1 := reach_of (x := 112) (y := 56) (by unfold step; norm_num) r56
lemma r37 : ∃ k : ℕ, step^[k] 37 = 1 := reach_of (x := 37) (y := 112) (by unfold step; norm_num) r112
lemma r38 : ∃ k : ℕ, step^[k] 38 = 1 := reach_of (x := 38) (y := 19) (by unfold step; norm_num) r19
lemma r63 : ∃ k : ℕ, step^[k] 63 = 1 := reach_of (x := 63) (y := 62) (by unfold step; norm_num) r62
lemma r124 : ∃ k : ℕ, step^[k] 124 = 1 := reach_of (x := 124) (y := 62) (by unfold step; norm_num) r62
lemma r39 : ∃ k : ℕ, step^[k] 39 = 1 := reach_of (x := 39) (y := 38) (by unfold step; norm_num) r38
lemma r41 : ∃ k : ℕ, step^[k] 41 = 1 := reach_of (x := 41) (y := 124) (by unfold step; norm_num) r124
lemma r74 : ∃ k : ℕ, step^[k] 74 = 1 := reach_of (x := 74) (y := 37) (by unfold step; norm_num) r37
lemma r76 : ∃ k : ℕ, step^[k] 76 = 1 := reach_of (x := 76) (y := 38) (by unfold step; norm_num) r38
lemma r125 : ∃ k : ℕ, step^[k] 125 = 1 := reach_of (x := 125) (y := 124) (by unfold step; norm_num) r124
lemma r75 : ∃ k : ℕ, step^[k] 75 = 1 := reach_of (x := 75) (y := 74) (by unfold step; norm_num) r74
lemma r77 : ∃ k : ℕ, step^[k] 77 = 1 := reach_of (x := 77) (y := 76) (by unfold step; norm_num) r76
lemma r78 : ∃ k : ℕ, step^[k] 78 = 1 := reach_of (x := 78) (y := 39) (by unfold step; norm_num) r39
lemma r82 : ∃ k : ℕ, step^[k] 82 = 1 := reach_of (x := 82) (y := 41) (by unfold step; norm_num) r41
lemma r152 : ∃ k : ℕ, step^[k] 152 = 1 := reach_of (x := 152) (y := 76) (by unfold step; norm_num) r76
lemma r250 : ∃ k : ℕ, step^[k] 250 = 1 := reach_of (x := 250) (y := 125) (by unfold step; norm_num) r125
lemma r83 : ∃ k : ℕ, step^[k] 83 = 1 := reach_of (x := 83) (y := 250) (by unfold step; norm_num) r250
lemma r304 : ∃ k : ℕ, step^[k] 304 = 1 := reach_of (x := 304) (y := 152) (by unfold step; norm_num) r152
lemma r101 : ∃ k : ℕ, step^[k] 101 = 1 := reach_of (x := 101) (y := 304) (by unfold step; norm_num) r304
lemma r202 : ∃ k : ℕ, step^[k] 202 = 1 := reach_of (x := 202) (y := 101) (by unfold step; norm_num) r101
lemma r67 : ∃ k : ℕ, step^[k] 67 = 1 := reach_of (x := 67) (y := 202) (by unfold step; norm_num) r202
lemma r134 : ∃ k : ℕ, step^[k] 134 = 1 := reach_of (x := 134) (y := 67) (by unfold step; norm_num) r67
lemma r268 : ∃ k : ℕ, step^[k] 268 = 1 := reach_of (x := 268) (y := 134) (by unfold step; norm_num) r134
lemma r89 : ∃ k : ℕ, step^[k] 89 = 1 := reach_of (x := 89) (y := 268) (by unfold step; norm_num) r268
lemma r178 : ∃ k : ℕ, step^[k] 178 = 1 := reach_of (x := 178) (y := 89) (by unfold step; norm_num) r89
lemma r59 : ∃ k : ℕ, step^[k] 59 = 1 := reach_of (x := 59) (y := 178) (by unfold step; norm_num) r178
lemma r118 : ∃ k : ℕ, step^[k] 118 = 1 := reach_of (x := 118) (y := 59) (by unfold step; norm_num) r59
lemma r119 : ∃ k : ℕ, step^[k] 119 = 1 := reach_of (x := 119) (y := 118) (by unfold step; norm_num) r118
lemma r238 : ∃ k : ℕ, step^[k] 238 = 1 := reach_of (x := 238) (y := 119) (by unfold step; norm_num) r119
lemma r79 : ∃ k : ℕ, step^[k] 79 = 1 := reach_of (x := 79) (y := 238) (by unfold step; norm_num) r238

theorem H1 : OMA.R_oeis_a340420_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r10
  · exact r11
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r16
  · exact r17
  · exact r18
  · exact r19
  · exact r20
  · exact r21
  · exact r22
  · exact r23
  · exact r24
  · exact r25
  · exact r26
  · exact r27
  · exact r28
  · exact r29
  · exact r30
  · exact r31
  · exact r32
  · exact r33
  · exact r34
  · exact r35
  · exact r36
  · exact r37
  · exact r38
  · exact r39
  · exact r40
  · exact r41
  · exact r42
  · exact r43
  · exact r44
  · exact r45
  · exact r46
  · exact r47
  · exact r48
  · exact r49
  · exact r50
  · exact r51
  · exact r52
  · exact r53
  · exact r54
  · exact r55
  · exact r56
  · exact r57
  · exact r58
  · exact r59
  · exact r60
  · exact r61
  · exact r62
  · exact r63
  · exact r64
  · exact r65
  · exact r66
  · exact r67
  · exact r68
  · exact r69
  · exact r70
  · exact r71
  · exact r72
  · exact r73
  · exact r74
  · exact r75
  · exact r76
  · exact r77
  · exact r78
  · exact r79
  · exact r80
  · exact r81
  · exact r82
  · exact r83
  · exact r84
  · exact r85
  · exact r86
  · exact r87
  · exact r88
  · exact r89
  · exact r90
  · exact r91
  · exact r92
  · exact r93
  · exact r94
  · exact r95
  · exact r96
  · exact r97
  · exact r98
  · exact r99
  · exact r100

end LB5a340420

theorem OMA.solution : OMA.R_oeis_a340420_R1.H1 := LB5a340420.H1

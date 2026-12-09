import OMAStatements.S_oeis_a087847

/-!
The values a 0, ..., a 109 are computed one by one. A step lemma unfolds the recursion once; it
needs the earlier values a (n - 1), a (n - a (n - 1)), a (n - 4), a (n - a (n - 4)) and two
more nested values. The value A002024 k = c follows from (2 c - 1) ^ 2 <= 8 k < (2 c + 1) ^ 2.
The two sequences agree for n from 4 to 108, and a 109 = 16 while A002024 106 = 15.
-/

open OMA.S_oeis_a087847

private lemma oeis_a087847_small (n : ℕ) (hn : n < 5) : a n = 1 := by
  rw [a, dif_pos hn]

private lemma oeis_a087847_step (n p q r s t u : ℕ) (hn : 5 ≤ n)
    (h1 : a (n - 1) = p) (hp0 : 0 < p) (hp : p ≤ n) (hx : a (n - p) = q)
    (h4 : a (n - 4) = r) (hr0 : 0 < r) (hr : r ≤ n) (hy : a (n - r) = s) (hs : s < n)
    (hy2 : a s = t) (ht : t < n) (hy3 : a t = u) : a n = q + u := by
  have e1 : Int.natAbs ((n : ℤ) - (p : ℤ)) = n - p := by omega
  have e2 : Int.natAbs ((n : ℤ) - (r : ℤ)) = n - r := by omega
  rw [a, dif_neg (by omega), h1, h4, e1, e2, dif_pos (by omega), dif_pos (by omega), hx, hy,
    dif_pos hs, hy2, dif_pos ht, hy3]

private lemma oeis_a087847_tri (k c : ℕ) (hc : 1 ≤ c) (h1 : (2 * c - 1) * (2 * c - 1) ≤ 8 * k)
    (h2 : 8 * k < (2 * c + 1) * (2 * c + 1)) : A002024 k = c := by
  unfold A002024
  have ha : 2 * c - 1 ≤ Nat.sqrt (8 * k) := Nat.le_sqrt.2 h1
  have hb : Nat.sqrt (8 * k) < 2 * c + 1 := Nat.sqrt_lt.2 h2
  omega

private lemma oeis_a087847_v0 : a 0 = 1 := oeis_a087847_small 0 (by norm_num)
private lemma oeis_a087847_v1 : a 1 = 1 := oeis_a087847_small 1 (by norm_num)
private lemma oeis_a087847_v2 : a 2 = 1 := oeis_a087847_small 2 (by norm_num)
private lemma oeis_a087847_v3 : a 3 = 1 := oeis_a087847_small 3 (by norm_num)
private lemma oeis_a087847_v4 : a 4 = 1 := oeis_a087847_small 4 (by norm_num)
private lemma oeis_a087847_v5 : a 5 = 2 :=
  oeis_a087847_step 5 1 1 1 1 1 1 (by norm_num) oeis_a087847_v4 (by norm_num) (by norm_num)
    oeis_a087847_v4 oeis_a087847_v1 (by norm_num) (by norm_num) oeis_a087847_v4 (by norm_num)
    oeis_a087847_v1 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v6 : a 6 = 2 :=
  oeis_a087847_step 6 2 1 1 2 1 1 (by norm_num) oeis_a087847_v5 (by norm_num) (by norm_num)
    oeis_a087847_v4 oeis_a087847_v2 (by norm_num) (by norm_num) oeis_a087847_v5 (by norm_num)
    oeis_a087847_v2 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v7 : a 7 = 3 :=
  oeis_a087847_step 7 2 2 1 2 1 1 (by norm_num) oeis_a087847_v6 (by norm_num) (by norm_num)
    oeis_a087847_v5 oeis_a087847_v3 (by norm_num) (by norm_num) oeis_a087847_v6 (by norm_num)
    oeis_a087847_v2 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v8 : a 8 = 3 :=
  oeis_a087847_step 8 3 2 1 3 1 1 (by norm_num) oeis_a087847_v7 (by norm_num) (by norm_num)
    oeis_a087847_v5 oeis_a087847_v4 (by norm_num) (by norm_num) oeis_a087847_v7 (by norm_num)
    oeis_a087847_v3 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v9 : a 9 = 3 :=
  oeis_a087847_step 9 3 2 2 3 1 1 (by norm_num) oeis_a087847_v8 (by norm_num) (by norm_num)
    oeis_a087847_v6 oeis_a087847_v5 (by norm_num) (by norm_num) oeis_a087847_v7 (by norm_num)
    oeis_a087847_v3 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v10 : a 10 = 4 :=
  oeis_a087847_step 10 3 3 2 3 1 1 (by norm_num) oeis_a087847_v9 (by norm_num) (by norm_num)
    oeis_a087847_v7 oeis_a087847_v6 (by norm_num) (by norm_num) oeis_a087847_v8 (by norm_num)
    oeis_a087847_v3 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v11 : a 11 = 4 :=
  oeis_a087847_step 11 4 3 3 3 1 1 (by norm_num) oeis_a087847_v10 (by norm_num) (by norm_num)
    oeis_a087847_v7 oeis_a087847_v7 (by norm_num) (by norm_num) oeis_a087847_v8 (by norm_num)
    oeis_a087847_v3 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v12 : a 12 = 4 :=
  oeis_a087847_step 12 4 3 3 3 1 1 (by norm_num) oeis_a087847_v11 (by norm_num) (by norm_num)
    oeis_a087847_v8 oeis_a087847_v8 (by norm_num) (by norm_num) oeis_a087847_v9 (by norm_num)
    oeis_a087847_v3 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v13 : a 13 = 4 :=
  oeis_a087847_step 13 4 3 3 4 1 1 (by norm_num) oeis_a087847_v12 (by norm_num) (by norm_num)
    oeis_a087847_v9 oeis_a087847_v9 (by norm_num) (by norm_num) oeis_a087847_v10 (by norm_num)
    oeis_a087847_v4 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v14 : a 14 = 5 :=
  oeis_a087847_step 14 4 4 4 4 1 1 (by norm_num) oeis_a087847_v13 (by norm_num) (by norm_num)
    oeis_a087847_v10 oeis_a087847_v10 (by norm_num) (by norm_num) oeis_a087847_v10 (by norm_num)
    oeis_a087847_v4 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v15 : a 15 = 5 :=
  oeis_a087847_step 15 5 4 4 4 1 1 (by norm_num) oeis_a087847_v14 (by norm_num) (by norm_num)
    oeis_a087847_v10 oeis_a087847_v11 (by norm_num) (by norm_num) oeis_a087847_v11 (by norm_num)
    oeis_a087847_v4 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v16 : a 16 = 5 :=
  oeis_a087847_step 16 5 4 4 4 1 1 (by norm_num) oeis_a087847_v15 (by norm_num) (by norm_num)
    oeis_a087847_v11 oeis_a087847_v12 (by norm_num) (by norm_num) oeis_a087847_v12 (by norm_num)
    oeis_a087847_v4 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v17 : a 17 = 5 :=
  oeis_a087847_step 17 5 4 4 4 1 1 (by norm_num) oeis_a087847_v16 (by norm_num) (by norm_num)
    oeis_a087847_v12 oeis_a087847_v13 (by norm_num) (by norm_num) oeis_a087847_v13 (by norm_num)
    oeis_a087847_v4 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v18 : a 18 = 5 :=
  oeis_a087847_step 18 5 4 5 4 1 1 (by norm_num) oeis_a087847_v17 (by norm_num) (by norm_num)
    oeis_a087847_v13 oeis_a087847_v14 (by norm_num) (by norm_num) oeis_a087847_v13 (by norm_num)
    oeis_a087847_v4 (by norm_num) oeis_a087847_v1
private lemma oeis_a087847_v19 : a 19 = 6 :=
  oeis_a087847_step 19 5 5 5 5 2 1 (by norm_num) oeis_a087847_v18 (by norm_num) (by norm_num)
    oeis_a087847_v14 oeis_a087847_v15 (by norm_num) (by norm_num) oeis_a087847_v14 (by norm_num)
    oeis_a087847_v5 (by norm_num) oeis_a087847_v2
private lemma oeis_a087847_v20 : a 20 = 6 :=
  oeis_a087847_step 20 6 5 5 5 2 1 (by norm_num) oeis_a087847_v19 (by norm_num) (by norm_num)
    oeis_a087847_v14 oeis_a087847_v16 (by norm_num) (by norm_num) oeis_a087847_v15 (by norm_num)
    oeis_a087847_v5 (by norm_num) oeis_a087847_v2
private lemma oeis_a087847_v21 : a 21 = 6 :=
  oeis_a087847_step 21 6 5 5 5 2 1 (by norm_num) oeis_a087847_v20 (by norm_num) (by norm_num)
    oeis_a087847_v15 oeis_a087847_v17 (by norm_num) (by norm_num) oeis_a087847_v16 (by norm_num)
    oeis_a087847_v5 (by norm_num) oeis_a087847_v2
private lemma oeis_a087847_v22 : a 22 = 6 :=
  oeis_a087847_step 22 6 5 5 5 2 1 (by norm_num) oeis_a087847_v21 (by norm_num) (by norm_num)
    oeis_a087847_v16 oeis_a087847_v18 (by norm_num) (by norm_num) oeis_a087847_v17 (by norm_num)
    oeis_a087847_v5 (by norm_num) oeis_a087847_v2
private lemma oeis_a087847_v23 : a 23 = 6 :=
  oeis_a087847_step 23 6 5 6 5 2 1 (by norm_num) oeis_a087847_v22 (by norm_num) (by norm_num)
    oeis_a087847_v17 oeis_a087847_v19 (by norm_num) (by norm_num) oeis_a087847_v17 (by norm_num)
    oeis_a087847_v5 (by norm_num) oeis_a087847_v2
private lemma oeis_a087847_v24 : a 24 = 6 :=
  oeis_a087847_step 24 6 5 6 5 2 1 (by norm_num) oeis_a087847_v23 (by norm_num) (by norm_num)
    oeis_a087847_v18 oeis_a087847_v20 (by norm_num) (by norm_num) oeis_a087847_v18 (by norm_num)
    oeis_a087847_v5 (by norm_num) oeis_a087847_v2
private lemma oeis_a087847_v25 : a 25 = 7 :=
  oeis_a087847_step 25 6 6 6 6 2 1 (by norm_num) oeis_a087847_v24 (by norm_num) (by norm_num)
    oeis_a087847_v19 oeis_a087847_v21 (by norm_num) (by norm_num) oeis_a087847_v19 (by norm_num)
    oeis_a087847_v6 (by norm_num) oeis_a087847_v2
private lemma oeis_a087847_v26 : a 26 = 7 :=
  oeis_a087847_step 26 7 6 6 6 2 1 (by norm_num) oeis_a087847_v25 (by norm_num) (by norm_num)
    oeis_a087847_v19 oeis_a087847_v22 (by norm_num) (by norm_num) oeis_a087847_v20 (by norm_num)
    oeis_a087847_v6 (by norm_num) oeis_a087847_v2
private lemma oeis_a087847_v27 : a 27 = 7 :=
  oeis_a087847_step 27 7 6 6 6 2 1 (by norm_num) oeis_a087847_v26 (by norm_num) (by norm_num)
    oeis_a087847_v20 oeis_a087847_v23 (by norm_num) (by norm_num) oeis_a087847_v21 (by norm_num)
    oeis_a087847_v6 (by norm_num) oeis_a087847_v2
private lemma oeis_a087847_v28 : a 28 = 7 :=
  oeis_a087847_step 28 7 6 6 6 2 1 (by norm_num) oeis_a087847_v27 (by norm_num) (by norm_num)
    oeis_a087847_v21 oeis_a087847_v24 (by norm_num) (by norm_num) oeis_a087847_v22 (by norm_num)
    oeis_a087847_v6 (by norm_num) oeis_a087847_v2
private lemma oeis_a087847_v29 : a 29 = 7 :=
  oeis_a087847_step 29 7 6 7 6 2 1 (by norm_num) oeis_a087847_v28 (by norm_num) (by norm_num)
    oeis_a087847_v22 oeis_a087847_v25 (by norm_num) (by norm_num) oeis_a087847_v22 (by norm_num)
    oeis_a087847_v6 (by norm_num) oeis_a087847_v2
private lemma oeis_a087847_v30 : a 30 = 7 :=
  oeis_a087847_step 30 7 6 7 6 2 1 (by norm_num) oeis_a087847_v29 (by norm_num) (by norm_num)
    oeis_a087847_v23 oeis_a087847_v26 (by norm_num) (by norm_num) oeis_a087847_v23 (by norm_num)
    oeis_a087847_v6 (by norm_num) oeis_a087847_v2
private lemma oeis_a087847_v31 : a 31 = 7 :=
  oeis_a087847_step 31 7 6 7 6 2 1 (by norm_num) oeis_a087847_v30 (by norm_num) (by norm_num)
    oeis_a087847_v24 oeis_a087847_v27 (by norm_num) (by norm_num) oeis_a087847_v24 (by norm_num)
    oeis_a087847_v6 (by norm_num) oeis_a087847_v2
private lemma oeis_a087847_v32 : a 32 = 8 :=
  oeis_a087847_step 32 7 7 7 7 3 1 (by norm_num) oeis_a087847_v31 (by norm_num) (by norm_num)
    oeis_a087847_v25 oeis_a087847_v28 (by norm_num) (by norm_num) oeis_a087847_v25 (by norm_num)
    oeis_a087847_v7 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v33 : a 33 = 8 :=
  oeis_a087847_step 33 8 7 7 7 3 1 (by norm_num) oeis_a087847_v32 (by norm_num) (by norm_num)
    oeis_a087847_v25 oeis_a087847_v29 (by norm_num) (by norm_num) oeis_a087847_v26 (by norm_num)
    oeis_a087847_v7 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v34 : a 34 = 8 :=
  oeis_a087847_step 34 8 7 7 7 3 1 (by norm_num) oeis_a087847_v33 (by norm_num) (by norm_num)
    oeis_a087847_v26 oeis_a087847_v30 (by norm_num) (by norm_num) oeis_a087847_v27 (by norm_num)
    oeis_a087847_v7 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v35 : a 35 = 8 :=
  oeis_a087847_step 35 8 7 7 7 3 1 (by norm_num) oeis_a087847_v34 (by norm_num) (by norm_num)
    oeis_a087847_v27 oeis_a087847_v31 (by norm_num) (by norm_num) oeis_a087847_v28 (by norm_num)
    oeis_a087847_v7 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v36 : a 36 = 8 :=
  oeis_a087847_step 36 8 7 8 7 3 1 (by norm_num) oeis_a087847_v35 (by norm_num) (by norm_num)
    oeis_a087847_v28 oeis_a087847_v32 (by norm_num) (by norm_num) oeis_a087847_v28 (by norm_num)
    oeis_a087847_v7 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v37 : a 37 = 8 :=
  oeis_a087847_step 37 8 7 8 7 3 1 (by norm_num) oeis_a087847_v36 (by norm_num) (by norm_num)
    oeis_a087847_v29 oeis_a087847_v33 (by norm_num) (by norm_num) oeis_a087847_v29 (by norm_num)
    oeis_a087847_v7 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v38 : a 38 = 8 :=
  oeis_a087847_step 38 8 7 8 7 3 1 (by norm_num) oeis_a087847_v37 (by norm_num) (by norm_num)
    oeis_a087847_v30 oeis_a087847_v34 (by norm_num) (by norm_num) oeis_a087847_v30 (by norm_num)
    oeis_a087847_v7 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v39 : a 39 = 8 :=
  oeis_a087847_step 39 8 7 8 7 3 1 (by norm_num) oeis_a087847_v38 (by norm_num) (by norm_num)
    oeis_a087847_v31 oeis_a087847_v35 (by norm_num) (by norm_num) oeis_a087847_v31 (by norm_num)
    oeis_a087847_v7 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v40 : a 40 = 9 :=
  oeis_a087847_step 40 8 8 8 8 3 1 (by norm_num) oeis_a087847_v39 (by norm_num) (by norm_num)
    oeis_a087847_v32 oeis_a087847_v36 (by norm_num) (by norm_num) oeis_a087847_v32 (by norm_num)
    oeis_a087847_v8 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v41 : a 41 = 9 :=
  oeis_a087847_step 41 9 8 8 8 3 1 (by norm_num) oeis_a087847_v40 (by norm_num) (by norm_num)
    oeis_a087847_v32 oeis_a087847_v37 (by norm_num) (by norm_num) oeis_a087847_v33 (by norm_num)
    oeis_a087847_v8 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v42 : a 42 = 9 :=
  oeis_a087847_step 42 9 8 8 8 3 1 (by norm_num) oeis_a087847_v41 (by norm_num) (by norm_num)
    oeis_a087847_v33 oeis_a087847_v38 (by norm_num) (by norm_num) oeis_a087847_v34 (by norm_num)
    oeis_a087847_v8 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v43 : a 43 = 9 :=
  oeis_a087847_step 43 9 8 8 8 3 1 (by norm_num) oeis_a087847_v42 (by norm_num) (by norm_num)
    oeis_a087847_v34 oeis_a087847_v39 (by norm_num) (by norm_num) oeis_a087847_v35 (by norm_num)
    oeis_a087847_v8 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v44 : a 44 = 9 :=
  oeis_a087847_step 44 9 8 9 8 3 1 (by norm_num) oeis_a087847_v43 (by norm_num) (by norm_num)
    oeis_a087847_v35 oeis_a087847_v40 (by norm_num) (by norm_num) oeis_a087847_v35 (by norm_num)
    oeis_a087847_v8 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v45 : a 45 = 9 :=
  oeis_a087847_step 45 9 8 9 8 3 1 (by norm_num) oeis_a087847_v44 (by norm_num) (by norm_num)
    oeis_a087847_v36 oeis_a087847_v41 (by norm_num) (by norm_num) oeis_a087847_v36 (by norm_num)
    oeis_a087847_v8 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v46 : a 46 = 9 :=
  oeis_a087847_step 46 9 8 9 8 3 1 (by norm_num) oeis_a087847_v45 (by norm_num) (by norm_num)
    oeis_a087847_v37 oeis_a087847_v42 (by norm_num) (by norm_num) oeis_a087847_v37 (by norm_num)
    oeis_a087847_v8 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v47 : a 47 = 9 :=
  oeis_a087847_step 47 9 8 9 8 3 1 (by norm_num) oeis_a087847_v46 (by norm_num) (by norm_num)
    oeis_a087847_v38 oeis_a087847_v43 (by norm_num) (by norm_num) oeis_a087847_v38 (by norm_num)
    oeis_a087847_v8 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v48 : a 48 = 9 :=
  oeis_a087847_step 48 9 8 9 8 3 1 (by norm_num) oeis_a087847_v47 (by norm_num) (by norm_num)
    oeis_a087847_v39 oeis_a087847_v44 (by norm_num) (by norm_num) oeis_a087847_v39 (by norm_num)
    oeis_a087847_v8 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v49 : a 49 = 10 :=
  oeis_a087847_step 49 9 9 9 9 3 1 (by norm_num) oeis_a087847_v48 (by norm_num) (by norm_num)
    oeis_a087847_v40 oeis_a087847_v45 (by norm_num) (by norm_num) oeis_a087847_v40 (by norm_num)
    oeis_a087847_v9 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v50 : a 50 = 10 :=
  oeis_a087847_step 50 10 9 9 9 3 1 (by norm_num) oeis_a087847_v49 (by norm_num) (by norm_num)
    oeis_a087847_v40 oeis_a087847_v46 (by norm_num) (by norm_num) oeis_a087847_v41 (by norm_num)
    oeis_a087847_v9 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v51 : a 51 = 10 :=
  oeis_a087847_step 51 10 9 9 9 3 1 (by norm_num) oeis_a087847_v50 (by norm_num) (by norm_num)
    oeis_a087847_v41 oeis_a087847_v47 (by norm_num) (by norm_num) oeis_a087847_v42 (by norm_num)
    oeis_a087847_v9 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v52 : a 52 = 10 :=
  oeis_a087847_step 52 10 9 9 9 3 1 (by norm_num) oeis_a087847_v51 (by norm_num) (by norm_num)
    oeis_a087847_v42 oeis_a087847_v48 (by norm_num) (by norm_num) oeis_a087847_v43 (by norm_num)
    oeis_a087847_v9 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v53 : a 53 = 10 :=
  oeis_a087847_step 53 10 9 10 9 3 1 (by norm_num) oeis_a087847_v52 (by norm_num) (by norm_num)
    oeis_a087847_v43 oeis_a087847_v49 (by norm_num) (by norm_num) oeis_a087847_v43 (by norm_num)
    oeis_a087847_v9 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v54 : a 54 = 10 :=
  oeis_a087847_step 54 10 9 10 9 3 1 (by norm_num) oeis_a087847_v53 (by norm_num) (by norm_num)
    oeis_a087847_v44 oeis_a087847_v50 (by norm_num) (by norm_num) oeis_a087847_v44 (by norm_num)
    oeis_a087847_v9 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v55 : a 55 = 10 :=
  oeis_a087847_step 55 10 9 10 9 3 1 (by norm_num) oeis_a087847_v54 (by norm_num) (by norm_num)
    oeis_a087847_v45 oeis_a087847_v51 (by norm_num) (by norm_num) oeis_a087847_v45 (by norm_num)
    oeis_a087847_v9 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v56 : a 56 = 10 :=
  oeis_a087847_step 56 10 9 10 9 3 1 (by norm_num) oeis_a087847_v55 (by norm_num) (by norm_num)
    oeis_a087847_v46 oeis_a087847_v52 (by norm_num) (by norm_num) oeis_a087847_v46 (by norm_num)
    oeis_a087847_v9 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v57 : a 57 = 10 :=
  oeis_a087847_step 57 10 9 10 9 3 1 (by norm_num) oeis_a087847_v56 (by norm_num) (by norm_num)
    oeis_a087847_v47 oeis_a087847_v53 (by norm_num) (by norm_num) oeis_a087847_v47 (by norm_num)
    oeis_a087847_v9 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v58 : a 58 = 10 :=
  oeis_a087847_step 58 10 9 10 9 3 1 (by norm_num) oeis_a087847_v57 (by norm_num) (by norm_num)
    oeis_a087847_v48 oeis_a087847_v54 (by norm_num) (by norm_num) oeis_a087847_v48 (by norm_num)
    oeis_a087847_v9 (by norm_num) oeis_a087847_v3
private lemma oeis_a087847_v59 : a 59 = 11 :=
  oeis_a087847_step 59 10 10 10 10 4 1 (by norm_num) oeis_a087847_v58 (by norm_num) (by norm_num)
    oeis_a087847_v49 oeis_a087847_v55 (by norm_num) (by norm_num) oeis_a087847_v49 (by norm_num)
    oeis_a087847_v10 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v60 : a 60 = 11 :=
  oeis_a087847_step 60 11 10 10 10 4 1 (by norm_num) oeis_a087847_v59 (by norm_num) (by norm_num)
    oeis_a087847_v49 oeis_a087847_v56 (by norm_num) (by norm_num) oeis_a087847_v50 (by norm_num)
    oeis_a087847_v10 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v61 : a 61 = 11 :=
  oeis_a087847_step 61 11 10 10 10 4 1 (by norm_num) oeis_a087847_v60 (by norm_num) (by norm_num)
    oeis_a087847_v50 oeis_a087847_v57 (by norm_num) (by norm_num) oeis_a087847_v51 (by norm_num)
    oeis_a087847_v10 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v62 : a 62 = 11 :=
  oeis_a087847_step 62 11 10 10 10 4 1 (by norm_num) oeis_a087847_v61 (by norm_num) (by norm_num)
    oeis_a087847_v51 oeis_a087847_v58 (by norm_num) (by norm_num) oeis_a087847_v52 (by norm_num)
    oeis_a087847_v10 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v63 : a 63 = 11 :=
  oeis_a087847_step 63 11 10 11 10 4 1 (by norm_num) oeis_a087847_v62 (by norm_num) (by norm_num)
    oeis_a087847_v52 oeis_a087847_v59 (by norm_num) (by norm_num) oeis_a087847_v52 (by norm_num)
    oeis_a087847_v10 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v64 : a 64 = 11 :=
  oeis_a087847_step 64 11 10 11 10 4 1 (by norm_num) oeis_a087847_v63 (by norm_num) (by norm_num)
    oeis_a087847_v53 oeis_a087847_v60 (by norm_num) (by norm_num) oeis_a087847_v53 (by norm_num)
    oeis_a087847_v10 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v65 : a 65 = 11 :=
  oeis_a087847_step 65 11 10 11 10 4 1 (by norm_num) oeis_a087847_v64 (by norm_num) (by norm_num)
    oeis_a087847_v54 oeis_a087847_v61 (by norm_num) (by norm_num) oeis_a087847_v54 (by norm_num)
    oeis_a087847_v10 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v66 : a 66 = 11 :=
  oeis_a087847_step 66 11 10 11 10 4 1 (by norm_num) oeis_a087847_v65 (by norm_num) (by norm_num)
    oeis_a087847_v55 oeis_a087847_v62 (by norm_num) (by norm_num) oeis_a087847_v55 (by norm_num)
    oeis_a087847_v10 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v67 : a 67 = 11 :=
  oeis_a087847_step 67 11 10 11 10 4 1 (by norm_num) oeis_a087847_v66 (by norm_num) (by norm_num)
    oeis_a087847_v56 oeis_a087847_v63 (by norm_num) (by norm_num) oeis_a087847_v56 (by norm_num)
    oeis_a087847_v10 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v68 : a 68 = 11 :=
  oeis_a087847_step 68 11 10 11 10 4 1 (by norm_num) oeis_a087847_v67 (by norm_num) (by norm_num)
    oeis_a087847_v57 oeis_a087847_v64 (by norm_num) (by norm_num) oeis_a087847_v57 (by norm_num)
    oeis_a087847_v10 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v69 : a 69 = 11 :=
  oeis_a087847_step 69 11 10 11 10 4 1 (by norm_num) oeis_a087847_v68 (by norm_num) (by norm_num)
    oeis_a087847_v58 oeis_a087847_v65 (by norm_num) (by norm_num) oeis_a087847_v58 (by norm_num)
    oeis_a087847_v10 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v70 : a 70 = 12 :=
  oeis_a087847_step 70 11 11 11 11 4 1 (by norm_num) oeis_a087847_v69 (by norm_num) (by norm_num)
    oeis_a087847_v59 oeis_a087847_v66 (by norm_num) (by norm_num) oeis_a087847_v59 (by norm_num)
    oeis_a087847_v11 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v71 : a 71 = 12 :=
  oeis_a087847_step 71 12 11 11 11 4 1 (by norm_num) oeis_a087847_v70 (by norm_num) (by norm_num)
    oeis_a087847_v59 oeis_a087847_v67 (by norm_num) (by norm_num) oeis_a087847_v60 (by norm_num)
    oeis_a087847_v11 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v72 : a 72 = 12 :=
  oeis_a087847_step 72 12 11 11 11 4 1 (by norm_num) oeis_a087847_v71 (by norm_num) (by norm_num)
    oeis_a087847_v60 oeis_a087847_v68 (by norm_num) (by norm_num) oeis_a087847_v61 (by norm_num)
    oeis_a087847_v11 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v73 : a 73 = 12 :=
  oeis_a087847_step 73 12 11 11 11 4 1 (by norm_num) oeis_a087847_v72 (by norm_num) (by norm_num)
    oeis_a087847_v61 oeis_a087847_v69 (by norm_num) (by norm_num) oeis_a087847_v62 (by norm_num)
    oeis_a087847_v11 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v74 : a 74 = 12 :=
  oeis_a087847_step 74 12 11 12 11 4 1 (by norm_num) oeis_a087847_v73 (by norm_num) (by norm_num)
    oeis_a087847_v62 oeis_a087847_v70 (by norm_num) (by norm_num) oeis_a087847_v62 (by norm_num)
    oeis_a087847_v11 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v75 : a 75 = 12 :=
  oeis_a087847_step 75 12 11 12 11 4 1 (by norm_num) oeis_a087847_v74 (by norm_num) (by norm_num)
    oeis_a087847_v63 oeis_a087847_v71 (by norm_num) (by norm_num) oeis_a087847_v63 (by norm_num)
    oeis_a087847_v11 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v76 : a 76 = 12 :=
  oeis_a087847_step 76 12 11 12 11 4 1 (by norm_num) oeis_a087847_v75 (by norm_num) (by norm_num)
    oeis_a087847_v64 oeis_a087847_v72 (by norm_num) (by norm_num) oeis_a087847_v64 (by norm_num)
    oeis_a087847_v11 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v77 : a 77 = 12 :=
  oeis_a087847_step 77 12 11 12 11 4 1 (by norm_num) oeis_a087847_v76 (by norm_num) (by norm_num)
    oeis_a087847_v65 oeis_a087847_v73 (by norm_num) (by norm_num) oeis_a087847_v65 (by norm_num)
    oeis_a087847_v11 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v78 : a 78 = 12 :=
  oeis_a087847_step 78 12 11 12 11 4 1 (by norm_num) oeis_a087847_v77 (by norm_num) (by norm_num)
    oeis_a087847_v66 oeis_a087847_v74 (by norm_num) (by norm_num) oeis_a087847_v66 (by norm_num)
    oeis_a087847_v11 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v79 : a 79 = 12 :=
  oeis_a087847_step 79 12 11 12 11 4 1 (by norm_num) oeis_a087847_v78 (by norm_num) (by norm_num)
    oeis_a087847_v67 oeis_a087847_v75 (by norm_num) (by norm_num) oeis_a087847_v67 (by norm_num)
    oeis_a087847_v11 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v80 : a 80 = 12 :=
  oeis_a087847_step 80 12 11 12 11 4 1 (by norm_num) oeis_a087847_v79 (by norm_num) (by norm_num)
    oeis_a087847_v68 oeis_a087847_v76 (by norm_num) (by norm_num) oeis_a087847_v68 (by norm_num)
    oeis_a087847_v11 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v81 : a 81 = 12 :=
  oeis_a087847_step 81 12 11 12 11 4 1 (by norm_num) oeis_a087847_v80 (by norm_num) (by norm_num)
    oeis_a087847_v69 oeis_a087847_v77 (by norm_num) (by norm_num) oeis_a087847_v69 (by norm_num)
    oeis_a087847_v11 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v82 : a 82 = 13 :=
  oeis_a087847_step 82 12 12 12 12 4 1 (by norm_num) oeis_a087847_v81 (by norm_num) (by norm_num)
    oeis_a087847_v70 oeis_a087847_v78 (by norm_num) (by norm_num) oeis_a087847_v70 (by norm_num)
    oeis_a087847_v12 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v83 : a 83 = 13 :=
  oeis_a087847_step 83 13 12 12 12 4 1 (by norm_num) oeis_a087847_v82 (by norm_num) (by norm_num)
    oeis_a087847_v70 oeis_a087847_v79 (by norm_num) (by norm_num) oeis_a087847_v71 (by norm_num)
    oeis_a087847_v12 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v84 : a 84 = 13 :=
  oeis_a087847_step 84 13 12 12 12 4 1 (by norm_num) oeis_a087847_v83 (by norm_num) (by norm_num)
    oeis_a087847_v71 oeis_a087847_v80 (by norm_num) (by norm_num) oeis_a087847_v72 (by norm_num)
    oeis_a087847_v12 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v85 : a 85 = 13 :=
  oeis_a087847_step 85 13 12 12 12 4 1 (by norm_num) oeis_a087847_v84 (by norm_num) (by norm_num)
    oeis_a087847_v72 oeis_a087847_v81 (by norm_num) (by norm_num) oeis_a087847_v73 (by norm_num)
    oeis_a087847_v12 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v86 : a 86 = 13 :=
  oeis_a087847_step 86 13 12 13 12 4 1 (by norm_num) oeis_a087847_v85 (by norm_num) (by norm_num)
    oeis_a087847_v73 oeis_a087847_v82 (by norm_num) (by norm_num) oeis_a087847_v73 (by norm_num)
    oeis_a087847_v12 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v87 : a 87 = 13 :=
  oeis_a087847_step 87 13 12 13 12 4 1 (by norm_num) oeis_a087847_v86 (by norm_num) (by norm_num)
    oeis_a087847_v74 oeis_a087847_v83 (by norm_num) (by norm_num) oeis_a087847_v74 (by norm_num)
    oeis_a087847_v12 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v88 : a 88 = 13 :=
  oeis_a087847_step 88 13 12 13 12 4 1 (by norm_num) oeis_a087847_v87 (by norm_num) (by norm_num)
    oeis_a087847_v75 oeis_a087847_v84 (by norm_num) (by norm_num) oeis_a087847_v75 (by norm_num)
    oeis_a087847_v12 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v89 : a 89 = 13 :=
  oeis_a087847_step 89 13 12 13 12 4 1 (by norm_num) oeis_a087847_v88 (by norm_num) (by norm_num)
    oeis_a087847_v76 oeis_a087847_v85 (by norm_num) (by norm_num) oeis_a087847_v76 (by norm_num)
    oeis_a087847_v12 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v90 : a 90 = 13 :=
  oeis_a087847_step 90 13 12 13 12 4 1 (by norm_num) oeis_a087847_v89 (by norm_num) (by norm_num)
    oeis_a087847_v77 oeis_a087847_v86 (by norm_num) (by norm_num) oeis_a087847_v77 (by norm_num)
    oeis_a087847_v12 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v91 : a 91 = 13 :=
  oeis_a087847_step 91 13 12 13 12 4 1 (by norm_num) oeis_a087847_v90 (by norm_num) (by norm_num)
    oeis_a087847_v78 oeis_a087847_v87 (by norm_num) (by norm_num) oeis_a087847_v78 (by norm_num)
    oeis_a087847_v12 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v92 : a 92 = 13 :=
  oeis_a087847_step 92 13 12 13 12 4 1 (by norm_num) oeis_a087847_v91 (by norm_num) (by norm_num)
    oeis_a087847_v79 oeis_a087847_v88 (by norm_num) (by norm_num) oeis_a087847_v79 (by norm_num)
    oeis_a087847_v12 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v93 : a 93 = 13 :=
  oeis_a087847_step 93 13 12 13 12 4 1 (by norm_num) oeis_a087847_v92 (by norm_num) (by norm_num)
    oeis_a087847_v80 oeis_a087847_v89 (by norm_num) (by norm_num) oeis_a087847_v80 (by norm_num)
    oeis_a087847_v12 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v94 : a 94 = 13 :=
  oeis_a087847_step 94 13 12 13 12 4 1 (by norm_num) oeis_a087847_v93 (by norm_num) (by norm_num)
    oeis_a087847_v81 oeis_a087847_v90 (by norm_num) (by norm_num) oeis_a087847_v81 (by norm_num)
    oeis_a087847_v12 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v95 : a 95 = 14 :=
  oeis_a087847_step 95 13 13 13 13 4 1 (by norm_num) oeis_a087847_v94 (by norm_num) (by norm_num)
    oeis_a087847_v82 oeis_a087847_v91 (by norm_num) (by norm_num) oeis_a087847_v82 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v96 : a 96 = 14 :=
  oeis_a087847_step 96 14 13 13 13 4 1 (by norm_num) oeis_a087847_v95 (by norm_num) (by norm_num)
    oeis_a087847_v82 oeis_a087847_v92 (by norm_num) (by norm_num) oeis_a087847_v83 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v97 : a 97 = 14 :=
  oeis_a087847_step 97 14 13 13 13 4 1 (by norm_num) oeis_a087847_v96 (by norm_num) (by norm_num)
    oeis_a087847_v83 oeis_a087847_v93 (by norm_num) (by norm_num) oeis_a087847_v84 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v98 : a 98 = 14 :=
  oeis_a087847_step 98 14 13 13 13 4 1 (by norm_num) oeis_a087847_v97 (by norm_num) (by norm_num)
    oeis_a087847_v84 oeis_a087847_v94 (by norm_num) (by norm_num) oeis_a087847_v85 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v99 : a 99 = 14 :=
  oeis_a087847_step 99 14 13 14 13 4 1 (by norm_num) oeis_a087847_v98 (by norm_num) (by norm_num)
    oeis_a087847_v85 oeis_a087847_v95 (by norm_num) (by norm_num) oeis_a087847_v85 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v100 : a 100 = 14 :=
  oeis_a087847_step 100 14 13 14 13 4 1 (by norm_num) oeis_a087847_v99 (by norm_num) (by norm_num)
    oeis_a087847_v86 oeis_a087847_v96 (by norm_num) (by norm_num) oeis_a087847_v86 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v101 : a 101 = 14 :=
  oeis_a087847_step 101 14 13 14 13 4 1 (by norm_num) oeis_a087847_v100 (by norm_num) (by norm_num)
    oeis_a087847_v87 oeis_a087847_v97 (by norm_num) (by norm_num) oeis_a087847_v87 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v102 : a 102 = 14 :=
  oeis_a087847_step 102 14 13 14 13 4 1 (by norm_num) oeis_a087847_v101 (by norm_num) (by norm_num)
    oeis_a087847_v88 oeis_a087847_v98 (by norm_num) (by norm_num) oeis_a087847_v88 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v103 : a 103 = 14 :=
  oeis_a087847_step 103 14 13 14 13 4 1 (by norm_num) oeis_a087847_v102 (by norm_num) (by norm_num)
    oeis_a087847_v89 oeis_a087847_v99 (by norm_num) (by norm_num) oeis_a087847_v89 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v104 : a 104 = 14 :=
  oeis_a087847_step 104 14 13 14 13 4 1 (by norm_num) oeis_a087847_v103 (by norm_num) (by norm_num)
    oeis_a087847_v90 oeis_a087847_v100 (by norm_num) (by norm_num) oeis_a087847_v90 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v105 : a 105 = 14 :=
  oeis_a087847_step 105 14 13 14 13 4 1 (by norm_num) oeis_a087847_v104 (by norm_num) (by norm_num)
    oeis_a087847_v91 oeis_a087847_v101 (by norm_num) (by norm_num) oeis_a087847_v91 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v106 : a 106 = 14 :=
  oeis_a087847_step 106 14 13 14 13 4 1 (by norm_num) oeis_a087847_v105 (by norm_num) (by norm_num)
    oeis_a087847_v92 oeis_a087847_v102 (by norm_num) (by norm_num) oeis_a087847_v92 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v107 : a 107 = 14 :=
  oeis_a087847_step 107 14 13 14 13 4 1 (by norm_num) oeis_a087847_v106 (by norm_num) (by norm_num)
    oeis_a087847_v93 oeis_a087847_v103 (by norm_num) (by norm_num) oeis_a087847_v93 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v108 : a 108 = 14 :=
  oeis_a087847_step 108 14 13 14 13 4 1 (by norm_num) oeis_a087847_v107 (by norm_num) (by norm_num)
    oeis_a087847_v94 oeis_a087847_v104 (by norm_num) (by norm_num) oeis_a087847_v94 (by norm_num)
    oeis_a087847_v13 (by norm_num) oeis_a087847_v4
private lemma oeis_a087847_v109 : a 109 = 16 :=
  oeis_a087847_step 109 14 14 14 14 5 2 (by norm_num) oeis_a087847_v108 (by norm_num) (by norm_num)
    oeis_a087847_v95 oeis_a087847_v105 (by norm_num) (by norm_num) oeis_a087847_v95 (by norm_num)
    oeis_a087847_v14 (by norm_num) oeis_a087847_v5

theorem OMA.solution : type_of% @OMA.S_oeis_a087847.main := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    rw [oeis_a087847_v109, oeis_a087847_tri 106 15 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rintro m ⟨hm3, hne⟩
    by_contra hlt
    have hm : m < 109 := by omega
    interval_cases m
    · exact hne (oeis_a087847_v4.trans (oeis_a087847_tri 1 1 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v5.trans (oeis_a087847_tri 2 2 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v6.trans (oeis_a087847_tri 3 2 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v7.trans (oeis_a087847_tri 4 3 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v8.trans (oeis_a087847_tri 5 3 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v9.trans (oeis_a087847_tri 6 3 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v10.trans (oeis_a087847_tri 7 4 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v11.trans (oeis_a087847_tri 8 4 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v12.trans (oeis_a087847_tri 9 4 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v13.trans (oeis_a087847_tri 10 4 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v14.trans (oeis_a087847_tri 11 5 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v15.trans (oeis_a087847_tri 12 5 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v16.trans (oeis_a087847_tri 13 5 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v17.trans (oeis_a087847_tri 14 5 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v18.trans (oeis_a087847_tri 15 5 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v19.trans (oeis_a087847_tri 16 6 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v20.trans (oeis_a087847_tri 17 6 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v21.trans (oeis_a087847_tri 18 6 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v22.trans (oeis_a087847_tri 19 6 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v23.trans (oeis_a087847_tri 20 6 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v24.trans (oeis_a087847_tri 21 6 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v25.trans (oeis_a087847_tri 22 7 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v26.trans (oeis_a087847_tri 23 7 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v27.trans (oeis_a087847_tri 24 7 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v28.trans (oeis_a087847_tri 25 7 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v29.trans (oeis_a087847_tri 26 7 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v30.trans (oeis_a087847_tri 27 7 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v31.trans (oeis_a087847_tri 28 7 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v32.trans (oeis_a087847_tri 29 8 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v33.trans (oeis_a087847_tri 30 8 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v34.trans (oeis_a087847_tri 31 8 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v35.trans (oeis_a087847_tri 32 8 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v36.trans (oeis_a087847_tri 33 8 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v37.trans (oeis_a087847_tri 34 8 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v38.trans (oeis_a087847_tri 35 8 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v39.trans (oeis_a087847_tri 36 8 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v40.trans (oeis_a087847_tri 37 9 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v41.trans (oeis_a087847_tri 38 9 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v42.trans (oeis_a087847_tri 39 9 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v43.trans (oeis_a087847_tri 40 9 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v44.trans (oeis_a087847_tri 41 9 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v45.trans (oeis_a087847_tri 42 9 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v46.trans (oeis_a087847_tri 43 9 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v47.trans (oeis_a087847_tri 44 9 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v48.trans (oeis_a087847_tri 45 9 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v49.trans (oeis_a087847_tri 46 10 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v50.trans (oeis_a087847_tri 47 10 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v51.trans (oeis_a087847_tri 48 10 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v52.trans (oeis_a087847_tri 49 10 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v53.trans (oeis_a087847_tri 50 10 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v54.trans (oeis_a087847_tri 51 10 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v55.trans (oeis_a087847_tri 52 10 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v56.trans (oeis_a087847_tri 53 10 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v57.trans (oeis_a087847_tri 54 10 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v58.trans (oeis_a087847_tri 55 10 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v59.trans (oeis_a087847_tri 56 11 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v60.trans (oeis_a087847_tri 57 11 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v61.trans (oeis_a087847_tri 58 11 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v62.trans (oeis_a087847_tri 59 11 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v63.trans (oeis_a087847_tri 60 11 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v64.trans (oeis_a087847_tri 61 11 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v65.trans (oeis_a087847_tri 62 11 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v66.trans (oeis_a087847_tri 63 11 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v67.trans (oeis_a087847_tri 64 11 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v68.trans (oeis_a087847_tri 65 11 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v69.trans (oeis_a087847_tri 66 11 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v70.trans (oeis_a087847_tri 67 12 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v71.trans (oeis_a087847_tri 68 12 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v72.trans (oeis_a087847_tri 69 12 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v73.trans (oeis_a087847_tri 70 12 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v74.trans (oeis_a087847_tri 71 12 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v75.trans (oeis_a087847_tri 72 12 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v76.trans (oeis_a087847_tri 73 12 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v77.trans (oeis_a087847_tri 74 12 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v78.trans (oeis_a087847_tri 75 12 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v79.trans (oeis_a087847_tri 76 12 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v80.trans (oeis_a087847_tri 77 12 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v81.trans (oeis_a087847_tri 78 12 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v82.trans (oeis_a087847_tri 79 13 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v83.trans (oeis_a087847_tri 80 13 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v84.trans (oeis_a087847_tri 81 13 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v85.trans (oeis_a087847_tri 82 13 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v86.trans (oeis_a087847_tri 83 13 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v87.trans (oeis_a087847_tri 84 13 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v88.trans (oeis_a087847_tri 85 13 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v89.trans (oeis_a087847_tri 86 13 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v90.trans (oeis_a087847_tri 87 13 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v91.trans (oeis_a087847_tri 88 13 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v92.trans (oeis_a087847_tri 89 13 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v93.trans (oeis_a087847_tri 90 13 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v94.trans (oeis_a087847_tri 91 13 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v95.trans (oeis_a087847_tri 92 14 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v96.trans (oeis_a087847_tri 93 14 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v97.trans (oeis_a087847_tri 94 14 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v98.trans (oeis_a087847_tri 95 14 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v99.trans (oeis_a087847_tri 96 14 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v100.trans (oeis_a087847_tri 97 14 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v101.trans (oeis_a087847_tri 98 14 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v102.trans (oeis_a087847_tri 99 14 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v103.trans (oeis_a087847_tri 100 14 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v104.trans (oeis_a087847_tri 101 14 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v105.trans (oeis_a087847_tri 102 14 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v106.trans (oeis_a087847_tri 103 14 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v107.trans (oeis_a087847_tri 104 14 (by norm_num) (by norm_num) (by norm_num)).symm)
    · exact hne (oeis_a087847_v108.trans (oeis_a087847_tri 105 14 (by norm_num) (by norm_num) (by norm_num)).symm)

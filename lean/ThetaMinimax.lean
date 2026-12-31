import Mathlib

set_option linter.unusedVariables false

namespace ThetaMinimax

open Finset

noncomputable def hopTent (M : ℕ) (T : ℝ) (r : Fin (2 * M + 1)) : ℝ :=
  if r.val ≤ M then T * (r.val : ℝ) / (M : ℝ)
  else T * ((2 * M - r.val : ℕ) : ℝ) / (M : ℝ)

noncomputable def tentResistance {M : ℕ} (c : Fin (2 * M) → ℝ) : ℝ :=
  (2 * (M : ℝ)) ^ 2 / (∑ r, c r)

noncomputable def balancedBudget {k : ℕ} (L : Fin k → ℝ) (i : Fin k) : ℝ :=
  (L i) ^ 2 / (∑ l, (L l) ^ 2)

noncomputable def dominantBudget {k : ℕ} (L : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  let A := L 0
  let B := Real.sqrt (∑ i : Fin k, (L i.succ) ^ 2)
  Fin.cases (A / (A + B)) (fun i => (L i.succ) ^ 2 / (B * (A + B)))

theorem subhalf_weighted_pair_max
    (k : ℕ) (hk : 2 ≤ k) (p T : Fin k → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hphalf : ∀ i, p i ≤ 1 / 2) :
    ∃ i j : Fin k, i ≠ j ∧ 2 * ∑ l, p l * T l ≤ T i + T j := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨⟨0, by omega⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ T hne
  have hne2 : (Finset.univ.erase i : Finset (Fin k)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    omega
  obtain ⟨j, hjmem, hj⟩ := Finset.exists_max_image (Finset.univ.erase i) T hne2
  have hij : i ≠ j := (Finset.ne_of_mem_erase hjmem).symm
  refine ⟨i, j, hij, ?_⟩
  have hsplit : ∑ l : Fin k, p l * T l = p i * T i + ∑ l ∈ Finset.univ.erase i, p l * T l := by
    rw [← Finset.add_sum_erase Finset.univ (fun l => p l * T l) (Finset.mem_univ i)]
  have hpsplit : ∑ l : Fin k, p l = p i + ∑ l ∈ Finset.univ.erase i, p l := by
    rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)]
  have hsum_erase : ∑ l ∈ Finset.univ.erase i, p l = 1 - p i := by linarith
  have hbound_erase : ∑ l ∈ Finset.univ.erase i, p l * T l ≤ (1 - p i) * T j := by
    calc
      ∑ l ∈ Finset.univ.erase i, p l * T l
          ≤ ∑ l ∈ Finset.univ.erase i, p l * T j := by
            apply Finset.sum_le_sum
            intro l hl
            exact mul_le_mul_of_nonneg_left (hj l hl) (hp0 l)
      _ = (∑ l ∈ Finset.univ.erase i, p l) * T j := by rw [← Finset.sum_mul]
      _ = (1 - p i) * T j := by rw [hsum_erase]
  have hTj_le_Ti : T j ≤ T i := hi j (Finset.mem_univ j)
  have hpi_half : p i ≤ 1 / 2 := hphalf i
  nlinarith

private lemma sum_sq_pos_of_pos {k : ℕ} (hk : 2 ≤ k) (L : Fin k → ℝ) (hL : ∀ i, 0 < L i) :
    0 < ∑ i : Fin k, (L i) ^ 2 := by
  have h0 : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ (L i) ^ 2 := fun i _ => sq_nonneg (L i)
  exact lt_of_lt_of_le (sq_pos_of_pos (hL ⟨0, by omega⟩))
    (Finset.single_le_sum hnonneg h0)

private lemma weighted_sq_identity {k : ℕ} (L b : Fin k → ℝ)
    (hb : ∀ i, 0 < b i) (hbsum : ∑ i, b i = 1) :
    let S := ∑ l, (L l) ^ 2
    ∑ i, b i * ((L i) ^ 2 / b i - S) ^ 2 = (∑ i, (L i) ^ 4 / b i) - S ^ 2 := by
  intro S
  have hterm : ∀ i : Fin k,
      b i * ((L i) ^ 2 / b i - S) ^ 2 =
        (L i) ^ 4 / b i - 2 * S * (L i) ^ 2 + S ^ 2 * b i := by
    intro i
    have hbi : b i ≠ 0 := ne_of_gt (hb i)
    field_simp [hbi]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hbsum]
  change (∑ i, (L i) ^ 4 / b i) - 2 * S * S + S ^ 2 * 1 = (∑ i, (L i) ^ 4 / b i) - S ^ 2
  ring

theorem balanced_cauchy_lower
    (k : ℕ) (hk : 2 ≤ k) (L b : Fin k → ℝ)
    (hL : ∀ i, 0 < L i) (hb : ∀ i, 0 < b i) (hbsum : ∑ i, b i = 1) :
    (∑ i, (L i) ^ 2) / 2 ≤
      (1 / 2) * ∑ i, ((L i) ^ 2 / (∑ l, (L l) ^ 2)) * ((L i) ^ 2 / b i) := by
  set S := ∑ l : Fin k, (L l) ^ 2
  have hS : 0 < S := sum_sq_pos_of_pos hk L hL
  have hid := weighted_sq_identity L b hb hbsum
  have hnonneg : 0 ≤ ∑ i : Fin k, b i * ((L i) ^ 2 / b i - S) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hb i)) (sq_nonneg _))
  have hmain : S ^ 2 ≤ ∑ i : Fin k, (L i) ^ 4 / b i := by linarith
  have hrw :
      ∑ i : Fin k, ((L i) ^ 2 / S) * ((L i) ^ 2 / b i) = (∑ i : Fin k, (L i) ^ 4 / b i) / S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hrw]
  have hdiv : S ≤ (∑ i : Fin k, (L i) ^ 4 / b i) / S := by
    rw [le_div_iff₀ hS]
    linarith
  linarith

theorem balanced_cauchy_eq_iff
    (k : ℕ) (hk : 2 ≤ k) (L b : Fin k → ℝ)
    (hL : ∀ i, 0 < L i) (hb : ∀ i, 0 < b i) (hbsum : ∑ i, b i = 1) :
    (1 / 2) * ∑ i, ((L i) ^ 2 / (∑ l, (L l) ^ 2)) * ((L i) ^ 2 / b i) =
      (∑ i, (L i) ^ 2) / 2 ↔
      ∀ i, b i = (L i) ^ 2 / (∑ l, (L l) ^ 2) := by
  set S := ∑ l : Fin k, (L l) ^ 2
  have hS : 0 < S := sum_sq_pos_of_pos hk L hL
  have hSne : S ≠ 0 := ne_of_gt hS
  have hid := weighted_sq_identity L b hb hbsum
  have hrw :
      ∑ i : Fin k, ((L i) ^ 2 / S) * ((L i) ^ 2 / b i) = (∑ i : Fin k, (L i) ^ 4 / b i) / S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hrw]
  constructor
  · intro heq i
    have hsum_eq : ∑ l : Fin k, (L l) ^ 4 / b l = S ^ 2 := by
      have h1 : (∑ l : Fin k, (L l) ^ 4 / b l) / S = S := by linarith
      calc
        ∑ l : Fin k, (L l) ^ 4 / b l
            = ((∑ l : Fin k, (L l) ^ 4 / b l) / S) * S := by field_simp [hSne]
        _ = S * S := by rw [h1]
        _ = S ^ 2 := by ring
    have hzero : ∑ l : Fin k, b l * ((L l) ^ 2 / b l - S) ^ 2 = 0 := by linarith
    have hnonneg : ∀ l ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ b l * ((L l) ^ 2 / b l - S) ^ 2 :=
      fun l _ => mul_nonneg (le_of_lt (hb l)) (sq_nonneg _)
    have hterm : b i * ((L i) ^ 2 / b i - S) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm with hbi0 | hsq0
    · exact absurd hbi0 (ne_of_gt (hb i))
    · have hsub : (L i) ^ 2 / b i - S = 0 := by nlinarith
      have hquot : (L i) ^ 2 / b i = S := sub_eq_zero.mp hsub
      have hbi : b i ≠ 0 := ne_of_gt (hb i)
      rw [eq_div_iff hSne]
      have hmul : (L i) ^ 2 = S * b i := (div_eq_iff hbi).mp hquot
      linarith
  · intro hbi_eq
    have hsum_eq : ∑ i : Fin k, (L i) ^ 4 / b i = S ^ 2 := by
      calc
        ∑ i : Fin k, (L i) ^ 4 / b i
            = ∑ i : Fin k, S * (L i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hbi_eq i]
              have hLi : L i ≠ 0 := ne_of_gt (hL i)
              field_simp [hLi, hSne]
        _ = S * ∑ i : Fin k, (L i) ^ 2 := by rw [← Finset.mul_sum]
        _ = S ^ 2 := by ring
    rw [hsum_eq]
    field_simp [hSne]

theorem dominant_cauchy_lower
    (A B b1 : ℝ) (hA : 0 < A) (hB : 0 < B) (hb1 : 0 < b1) (hb1_lt : b1 < 1) :
    (A + B) ^ 2 / 4 ≤ (A ^ 2 / b1 + B ^ 2 / (1 - b1)) / 4 := by
  have hb2 : 0 < 1 - b1 := sub_pos.mpr hb1_lt
  have hdiff :
      (A ^ 2 / b1 + B ^ 2 / (1 - b1)) - (A + B) ^ 2 =
        (A * (1 - b1) - B * b1) ^ 2 / (b1 * (1 - b1)) := by
    field_simp [ne_of_gt hb1, ne_of_gt hb2]
    ring
  have hnonneg : 0 ≤ (A * (1 - b1) - B * b1) ^ 2 / (b1 * (1 - b1)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hb1) (le_of_lt hb2))
  linarith

theorem dominant_cauchy_eq_iff
    (A B b1 : ℝ) (_hA : 0 < A) (_hB : 0 < B) (hb1 : 0 < b1) (hb1_lt : b1 < 1) :
    (A ^ 2 / b1 + B ^ 2 / (1 - b1)) / 4 = (A + B) ^ 2 / 4 ↔ b1 = A / (A + B) := by
  have hb2 : 0 < 1 - b1 := sub_pos.mpr hb1_lt
  have hden : 0 < b1 * (1 - b1) := mul_pos hb1 hb2
  have hAB : 0 < A + B := add_pos _hA _hB
  have hdiff :
      (A ^ 2 / b1 + B ^ 2 / (1 - b1)) - (A + B) ^ 2 =
        (A * (1 - b1) - B * b1) ^ 2 / (b1 * (1 - b1)) := by
    field_simp [ne_of_gt hb1, ne_of_gt hb2]
    ring
  constructor
  · intro heq
    have hzero : (A * (1 - b1) - B * b1) ^ 2 / (b1 * (1 - b1)) = 0 := by linarith
    have hsq : (A * (1 - b1) - B * b1) ^ 2 = 0 := (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hden)
    have hlin : A * (1 - b1) - B * b1 = 0 := by nlinarith
    rw [eq_div_iff (ne_of_gt hAB)]
    linarith
  · intro heq
    have hlin : A * (1 - b1) - B * b1 = 0 := by
      rw [heq]
      field_simp [ne_of_gt hAB]
      ring
    have hzero : (A * (1 - b1) - B * b1) ^ 2 / (b1 * (1 - b1)) = 0 := by
      rw [hlin]
      ring
    linarith

theorem dominant_tail_max_lower
    (k : ℕ) (hk : 2 ≤ k) (L : Fin (k + 1) → ℝ) (b : Fin (k + 1) → ℝ)
    (hL : ∀ i, 0 < L i) (hb : ∀ i, 0 < b i) (hbsum : ∑ i, b i = 1) :
    ∃ j : Fin k,
      (L 0 + Real.sqrt (∑ i : Fin k, (L i.succ) ^ 2)) ^ 2 / 4 ≤
        ((L 0) ^ 2 / b 0 + (L j.succ) ^ 2 / b j.succ) / 4 := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact ⟨⟨0, by omega⟩⟩
  let g : Fin k → ℝ := fun i => (L i.succ) ^ 2 / b i.succ
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ g hne
  refine ⟨j, ?_⟩
  have hsum_b : b 0 + ∑ i : Fin k, b i.succ = 1 := by
    rw [← Fin.sum_univ_succ b]
    exact hbsum
  have hrem_pos : 0 < ∑ i : Fin k, b i.succ := by
    have h0 : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ b i.succ :=
      fun i _ => le_of_lt (hb i.succ)
    exact lt_of_lt_of_le (hb (⟨0, by omega⟩ : Fin k).succ) (Finset.single_le_sum hnonneg h0)
  have hb0_pos : 0 < b 0 := hb 0
  have hb0_lt : b 0 < 1 := by linarith
  set B2 := ∑ i : Fin k, (L i.succ) ^ 2
  have hB2_pos : 0 < B2 := by
    have h0 : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ (L i.succ) ^ 2 :=
      fun i _ => sq_nonneg (L i.succ)
    exact lt_of_lt_of_le (sq_pos_of_pos (hL (⟨0, by omega⟩ : Fin k).succ))
      (Finset.single_le_sum hnonneg h0)
  have hB_pos : 0 < Real.sqrt B2 := Real.sqrt_pos.mpr hB2_pos
  have htail : B2 ≤ (1 - b 0) * g j := by
    calc
      B2 = ∑ i : Fin k, b i.succ * g i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [g]
            have hbi : b i.succ ≠ 0 := ne_of_gt (hb i.succ)
            field_simp [hbi]
      _ ≤ ∑ i : Fin k, b i.succ * g j := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_left (hj i hi) (le_of_lt (hb i.succ))
      _ = (∑ i : Fin k, b i.succ) * g j := by rw [← Finset.sum_mul]
      _ = (1 - b 0) * g j := by rw [show (∑ i : Fin k, b i.succ) = 1 - b 0 by linarith]
  have hrem_eq : 1 - b 0 = ∑ i : Fin k, b i.succ := by linarith
  have hB2_div : B2 / (1 - b 0) ≤ g j := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hdom := dominant_cauchy_lower (L 0) (Real.sqrt B2) (b 0) (hL 0) hB_pos hb0_pos hb0_lt
  rw [Real.sq_sqrt (le_of_lt hB2_pos)] at hdom
  dsimp [g] at hB2_div
  linarith

theorem distinct_branch_resistance_upper
    (Ti Tj H x y : ℝ) (hTi : 0 < Ti) (hTj : 0 < Tj) (hH : H ≤ Ti * Tj / (Ti + Tj)) :
    Ti * x * (1 - x) + Tj * y * (1 - y) + H * (x - y) ^ 2 ≤ (Ti + Tj) / 4 := by
  have hsum : 0 < Ti + Tj := add_pos hTi hTj
  have hsum_ne : Ti + Tj ≠ 0 := ne_of_gt hsum
  have hid :
      (Ti + Tj) / 4 - (Ti * x * (1 - x) + Tj * y * (1 - y) + H * (x - y) ^ 2) =
        (Ti * (x - 1 / 2) + Tj * (y - 1 / 2)) ^ 2 / (Ti + Tj) +
          (Ti * Tj / (Ti + Tj) - H) * (x - y) ^ 2 := by
    field_simp [hsum_ne]
    ring
  have ht1 : 0 ≤ (Ti * (x - 1 / 2) + Tj * (y - 1 / 2)) ^ 2 / (Ti + Tj) :=
    div_nonneg (sq_nonneg _) (le_of_lt hsum)
  have ht2 : 0 ≤ (Ti * Tj / (Ti + Tj) - H) * (x - y) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg _)
  linarith

theorem distinct_branch_resistance_eq_iff
    (Ti Tj H x y : ℝ) (hTi : 0 < Ti) (hTj : 0 < Tj) (hH : H < Ti * Tj / (Ti + Tj)) :
    Ti * x * (1 - x) + Tj * y * (1 - y) + H * (x - y) ^ 2 = (Ti + Tj) / 4 ↔
      x = 1 / 2 ∧ y = 1 / 2 := by
  have hsum : 0 < Ti + Tj := add_pos hTi hTj
  have hsum_ne : Ti + Tj ≠ 0 := ne_of_gt hsum
  have hid :
      (Ti + Tj) / 4 - (Ti * x * (1 - x) + Tj * y * (1 - y) + H * (x - y) ^ 2) =
        (Ti * (x - 1 / 2) + Tj * (y - 1 / 2)) ^ 2 / (Ti + Tj) +
          (Ti * Tj / (Ti + Tj) - H) * (x - y) ^ 2 := by
    field_simp [hsum_ne]
    ring
  constructor
  · intro heq
    have ht1 : 0 ≤ (Ti * (x - 1 / 2) + Tj * (y - 1 / 2)) ^ 2 / (Ti + Tj) :=
      div_nonneg (sq_nonneg _) (le_of_lt hsum)
    have ht2 : 0 ≤ (Ti * Tj / (Ti + Tj) - H) * (x - y) ^ 2 :=
      mul_nonneg (le_of_lt (sub_pos.mpr hH)) (sq_nonneg _)
    have hsum_zero :
        (Ti * (x - 1 / 2) + Tj * (y - 1 / 2)) ^ 2 / (Ti + Tj) +
          (Ti * Tj / (Ti + Tj) - H) * (x - y) ^ 2 = 0 := by linarith
    have hz1 : (Ti * (x - 1 / 2) + Tj * (y - 1 / 2)) ^ 2 / (Ti + Tj) = 0 := by linarith
    have hz2 : (Ti * Tj / (Ti + Tj) - H) * (x - y) ^ 2 = 0 := by linarith
    have hxy_sq : (x - y) ^ 2 = 0 :=
      (mul_eq_zero.mp hz2).resolve_left (ne_of_gt (sub_pos.mpr hH))
    have hxy : x = y := sub_eq_zero.mp (by nlinarith)
    have hlin_sq : (Ti * (x - 1 / 2) + Tj * (y - 1 / 2)) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hz1).resolve_right hsum_ne
    have hlin : Ti * (x - 1 / 2) + Tj * (y - 1 / 2) = 0 := by nlinarith
    rw [hxy] at hlin
    have hfac : (Ti + Tj) * (y - 1 / 2) = 0 := by linarith
    have hy : y = 1 / 2 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hsum_ne)
    exact ⟨hxy.trans hy, hy⟩
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
    ring

theorem same_branch_resistance_upper
    (Ti Qi H d : ℝ) (hTi : 0 < Ti) (hQi : 0 < Qi) (hH : H = Ti * Qi / (Ti + Qi)) :
    Ti * d * (1 - d) + H * d ^ 2 ≤ (Ti + Qi) / 4 := by
  have hsum : 0 < Ti + Qi := add_pos hTi hQi
  have hsum_ne : Ti + Qi ≠ 0 := ne_of_gt hsum
  rw [hH]
  have hid :
      (Ti + Qi) / 4 - (Ti * d * (1 - d) + (Ti * Qi / (Ti + Qi)) * d ^ 2) =
        (Ti ^ 2 / (Ti + Qi)) * (d - (Ti + Qi) / (2 * Ti)) ^ 2 := by
    field_simp [hsum_ne, ne_of_gt hTi]
    ring
  have hnonneg : 0 ≤ (Ti ^ 2 / (Ti + Qi)) * (d - (Ti + Qi) / (2 * Ti)) ^ 2 :=
    mul_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hsum)) (sq_nonneg _)
  linarith

theorem dirichlet_tent_energy_exact
    (M : ℕ) (hM : 0 < M) (c : Fin (2 * M) → ℝ) (hb : 0 < ∑ r, c r) :
    ∑ r : Fin (2 * M),
      c r * (hopTent M (tentResistance c) r.succ - hopTent M (tentResistance c) r.castSucc) ^ 2 =
      4 * tentResistance c := by
  set T := tentResistance c
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hstep : ∀ r : Fin (2 * M),
      (hopTent M T r.succ - hopTent M T r.castSucc) ^ 2 = (T / (M : ℝ)) ^ 2 := by
    intro r
    dsimp [hopTent]
    by_cases hlt : r.val < M
    · have h1 : r.val + 1 ≤ M := by omega
      have h2 : r.val ≤ M := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, h1, h2, ite_true]
      push_cast
      field_simp [hMne]
      ring
    · have h1 : ¬ (r.val + 1 ≤ M) := by omega
      have h2 : r.val = M ∨ M < r.val := by omega
      rcases h2 with heq | hgt
      · have hle : r.val ≤ M := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, h1, hle, ite_true, ite_false]
        have hsub1 : (2 * M - (r.val + 1) : ℕ) = M - 1 := by omega
        rw [hsub1, heq]
        have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          norm_num
        rw [hcast]
        field_simp [hMne]
        ring
      · have hnot : ¬ (r.val ≤ M) := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, h1, hnot, ite_false]
        have hr1 : r.val + 1 ≤ 2 * M := by omega
        have hr2 : r.val ≤ 2 * M := by omega
        rw [Nat.cast_sub hr1, Nat.cast_sub hr2]
        push_cast
        field_simp [hMne]
        ring
  simp_rw [hstep, ← Finset.sum_mul]
  dsimp [T, tentResistance]
  have hbne : (∑ r : Fin (2 * M), c r) ≠ 0 := ne_of_gt hb
  field_simp [hbne, hMne]
  ring

theorem balanced_attainment
    (k : ℕ) (hk : 2 ≤ k) (L : Fin k → ℝ) (hL : ∀ i, 0 < L i) :
    (∀ i, 0 < balancedBudget L i) ∧ (∑ i, balancedBudget L i = 1) ∧
      (∀ i j : Fin k, i ≠ j →
        ((L i) ^ 2 / balancedBudget L i + (L j) ^ 2 / balancedBudget L j) / 4 =
          (∑ l, (L l) ^ 2) / 2) := by
  set S := ∑ i, (L i) ^ 2
  set b := balancedBudget L
  have hS : 0 < S := sum_sq_pos_of_pos hk L hL
  have hSne : S ≠ 0 := ne_of_gt hS
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact div_pos (sq_pos_of_pos (hL i)) hS
  · dsimp [b, balancedBudget]
    rw [← Finset.sum_div, div_self hSne]
  · intro i j _
    dsimp [b, balancedBudget]
    have hLi : L i ≠ 0 := ne_of_gt (hL i)
    have hLj : L j ≠ 0 := ne_of_gt (hL j)
    field_simp [hLi, hLj, hSne]
    ring

theorem dominant_attainment
    (k : ℕ) (hk : 2 ≤ k) (L : Fin (k + 1) → ℝ) (hL : ∀ i, 0 < L i)
    (hdom : ∑ i : Fin k, (L i.succ) ^ 2 ≤ (L 0) ^ 2) :
    (∀ i, 0 < dominantBudget L i) ∧ (∑ i, dominantBudget L i = 1) ∧
      (∀ j : Fin k,
        ((L 0) ^ 2 / dominantBudget L 0 + (L j.succ) ^ 2 / dominantBudget L j.succ) / 4 =
          (L 0 + Real.sqrt (∑ i : Fin k, (L i.succ) ^ 2)) ^ 2 / 4) ∧
      (∀ i j : Fin k,
        ((L i.succ) ^ 2 / dominantBudget L i.succ + (L j.succ) ^ 2 / dominantBudget L j.succ) / 4 ≤
          (L 0 + Real.sqrt (∑ i : Fin k, (L i.succ) ^ 2)) ^ 2 / 4) := by
  set A := L 0
  set B := Real.sqrt (∑ i : Fin k, (L i.succ) ^ 2)
  set b := dominantBudget L
  have hA : 0 < A := hL 0
  have hB2 : 0 < ∑ i : Fin k, (L i.succ) ^ 2 := by
    have h0 : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ (L i.succ) ^ 2 :=
      fun i _ => sq_nonneg (L i.succ)
    exact lt_of_lt_of_le (sq_pos_of_pos (hL (⟨0, by omega⟩ : Fin k).succ))
      (Finset.single_le_sum hnonneg h0)
  have hB : 0 < B := Real.sqrt_pos.mpr hB2
  have hB_sq : B ^ 2 = ∑ i : Fin k, (L i.succ) ^ 2 := Real.sq_sqrt (le_of_lt hB2)
  have hAB : 0 < A + B := add_pos hA hB
  have hB_le_A : B ≤ A := by
    have h1 : B ≤ Real.sqrt ((L 0) ^ 2) := Real.sqrt_le_sqrt hdom
    rwa [Real.sqrt_sq (le_of_lt hA)] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · exact div_pos hA hAB
    · intro j
      exact div_pos (sq_pos_of_pos (hL j.succ)) (mul_pos hB hAB)
  · rw [Fin.sum_univ_succ]
    have htail :
        ∑ i : Fin k, b i.succ = B / (A + B) := by
      have hstep : ∀ i : Fin k, b i.succ = (L i.succ) ^ 2 / (B * (A + B)) := fun _ => rfl
      simp_rw [hstep, ← Finset.sum_div, ← hB_sq]
      field_simp [ne_of_gt hB, ne_of_gt hAB]
    have hb0 : b 0 = A / (A + B) := rfl
    rw [hb0, htail]
    field_simp [ne_of_gt hAB]
  · intro j
    have hb0 : b 0 = A / (A + B) := rfl
    have hbj : b j.succ = (L j.succ) ^ 2 / (B * (A + B)) := rfl
    rw [hb0, hbj]
    have hLj : L j.succ ≠ 0 := ne_of_gt (hL j.succ)
    field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt hAB, hLj]
  · intro i j
    have hbi : b i.succ = (L i.succ) ^ 2 / (B * (A + B)) := rfl
    have hbj : b j.succ = (L j.succ) ^ 2 / (B * (A + B)) := rfl
    rw [hbi, hbj]
    have hLi : L i.succ ≠ 0 := ne_of_gt (hL i.succ)
    have hLj : L j.succ ≠ 0 := ne_of_gt (hL j.succ)
    have hid :
        ((L i.succ) ^ 2 / ((L i.succ) ^ 2 / (B * (A + B))) +
          (L j.succ) ^ 2 / ((L j.succ) ^ 2 / (B * (A + B)))) / 4 = B * (A + B) / 2 := by
      field_simp [hLi, hLj, ne_of_gt hB, ne_of_gt hAB]
      ring
    rw [hid]
    nlinarith

theorem phase_boundary_agreement
    (A B : ℝ) (_hA : 0 < A) (_hB : 0 < B) (heq : A = B) :
    (A ^ 2 + B ^ 2) / 2 = (A + B) ^ 2 / 4 := by
  rw [heq]
  ring

end ThetaMinimax

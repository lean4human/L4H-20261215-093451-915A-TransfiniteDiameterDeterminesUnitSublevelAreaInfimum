import Target

open Filter MeasureTheory
open scoped BigOperators ENNReal

private theorem product_norm_lt_one {xs : List ℂ} {z : ℂ}
    (hn : xs ≠ []) (hb : ∀ x ∈ xs, ‖z - x‖ < 1) :
    ‖EHP1040.rootProduct xs z‖ < 1 := by
  induction xs with
  | nil => exact (hn rfl).elim
  | cons a xs ih =>
    have ha := hb a (by simp)
    have ht : ‖EHP1040.rootProduct xs z‖ ≤ 1 := by
      by_cases hempty : xs = []
      · subst xs
        simp [EHP1040.rootProduct]
      · exact (ih hempty fun x hx => hb x (by simp [hx])).le
    simp only [EHP1040.rootProduct, List.map_cons, List.prod_cons, norm_mul] at ht ⊢
    calc
      _ ≤ ‖z - a‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
      _ < 1 := by simpa using ha

private theorem infimum_ge_ball {F : Set ℂ} (hF : ∀ x ∈ F, ‖x‖ ≤ 1 / 4) :
    volume (Metric.ball (0 : ℂ) (1 / 2)) ≤ EHP1040.polynomialSublevelInfimum F := by
  apply le_iInf
  intro xs
  apply measure_mono
  intro z hz
  have hz' : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  exact product_norm_lt_one xs.2.1 fun x hx => by
    have h := hF x (xs.2.2 x hx)
    linarith [norm_sub_le z x]

private theorem sublevel_subset_two_balls :
    {z : ℂ | ‖EHP1040.rootProduct [0, 10] z‖ < 1} ⊆
      Metric.ball (0 : ℂ) (1 / 5) ∪ Metric.ball (10 : ℂ) (1 / 5) := by
  intro z hz
  by_contra hb
  have hprod : ‖z‖ * ‖z - 10‖ < 1 := by
    simpa [EHP1040.rootProduct, norm_mul] using hz
  have hmin₁ : 1 / 5 ≤ ‖z‖ := by
    exact le_of_not_gt (fun h => hb (Or.inl (by simpa [Metric.mem_ball, dist_eq_norm] using h)))
  have hmin₂ : 1 / 5 ≤ ‖z - 10‖ := by
    exact le_of_not_gt (fun h => hb (Or.inr (by simpa [Metric.mem_ball, dist_eq_norm] using h)))
  have hsum : (10 : ℝ) ≤ ‖z‖ + ‖z - 10‖ := by
    have h := norm_sub_le z (z - (10 : ℂ))
    norm_num [show z - (z - 10 : ℂ) = 10 by ring] at h
    exact h
  by_cases hzlarge : (5 : ℝ) ≤ ‖z‖
  · nlinarith [mul_le_mul hzlarge hmin₂ (by norm_num) (norm_nonneg z)]
  · have hother : (5 : ℝ) ≤ ‖z - 10‖ := by linarith
    nlinarith [mul_le_mul hmin₁ hother (by norm_num) (norm_nonneg z)]

private theorem infimum_small_lt_infimum_cluster {F G : Set ℂ}
    (hF : ∀ x ∈ F, ‖x‖ ≤ 1 / 4) (h0 : (0 : ℂ) ∈ G) (h10 : (10 : ℂ) ∈ G) :
    EHP1040.polynomialSublevelInfimum G < EHP1040.polynomialSublevelInfimum F := by
  let xs : {l : List ℂ // l ≠ [] ∧ ∀ z ∈ l, z ∈ G} :=
    ⟨[0, 10], by simp, by simpa using And.intro h0 h10⟩
  have hG := iInf_le
    (fun ys : {l : List ℂ // l ≠ [] ∧ ∀ z ∈ l, z ∈ G} =>
      volume {z : ℂ | ‖EHP1040.rootProduct ys.1 z‖ < 1}) xs
  have hu : volume {z : ℂ | ‖EHP1040.rootProduct [0, 10] z‖ < 1} ≤
      volume (Metric.ball (0 : ℂ) (1 / 5)) + volume (Metric.ball (10 : ℂ) (1 / 5)) :=
    (measure_mono sublevel_subset_two_balls).trans (measure_union_le _ _)
  refine (hG.trans hu).trans_lt (?_: _ < _)
  refine lt_of_lt_of_le ?_ (infimum_ge_ball hF)
  simp only [Complex.volume_ball]
  rw [← add_mul]
  have hlt : ENNReal.ofReal (1 / 5) ^ 2 + ENNReal.ofReal (1 / 5) ^ 2 <
      ENNReal.ofReal (1 / 2) ^ 2 := by
    simp only [← ENNReal.ofReal_pow (show (0 : ℝ) ≤ 1 / 5 by norm_num),
      ← ENNReal.ofReal_pow (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  simpa only [mul_comm] using ENNReal.mul_lt_mul_right
    (a := (↑NNReal.pi : ℝ≥0∞)) (by simpa using NNReal.pi_ne_zero) (by simp) hlt


private def decayIndex (n : ℕ) : ℕ := (2 * (n + 1)) ^ 3

private noncomputable def clusterPoint (n : ℕ) : ℂ := ((1 / 4 : ℝ) ^ decayIndex n : ℝ)

private def nearSet : Set ℂ := insert 0 (Set.range clusterPoint)

private def farSet : Set ℂ := insert 10 nearSet

private theorem decayIndex_mono : StrictMono decayIndex := by
  intro a b hab
  unfold decayIndex
  exact Nat.pow_lt_pow_left (by omega) (by decide)

private theorem clusterPoint_injective : Function.Injective clusterPoint := by
  have h : StrictAnti (fun n => (1 / 4 : ℝ) ^ decayIndex n) := by
    intro a b hab
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (decayIndex_mono hab)
  intro a b hab
  apply h.injective
  exact Complex.ofReal_injective hab

private theorem clusterPoint_tendsto : Tendsto clusterPoint atTop (nhds 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 by norm_num)
  exact_mod_cast Complex.continuous_ofReal.continuousAt.tendsto.comp
    (ht.comp decayIndex_mono.tendsto_atTop)

private theorem cluster_near_norm (n : ℕ) : ‖clusterPoint n‖ ≤ 1 / 4 := by
  rw [clusterPoint, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  nth_rw 2 [← pow_one (1 / 4 : ℝ)]
  exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).2
    (show 1 ≤ decayIndex n by exact Nat.succ_le_of_lt (by unfold decayIndex; positivity))

private theorem nearSet_bound : ∀ x ∈ nearSet, ‖x‖ ≤ 1 / 4 := by
  intro x hx
  rcases hx with (rfl | ⟨n, rfl⟩)
  · norm_num
  · exact cluster_near_norm n

private theorem farSet_dist_le {x y : ℂ} (hx : x ∈ farSet) (hy : y ∈ farSet) :
    dist x y ≤ 22 := by
  have hbound (z : ℂ) (hz : z ∈ farSet) : ‖z‖ ≤ 11 := by
    rcases hz with (rfl | hz)
    · norm_num
    · exact (nearSet_bound z hz).trans (by norm_num)
  rw [dist_eq_norm]
  linarith [norm_sub_le x y, hbound x hx, hbound y hy]

private theorem farSet_close_pair {n : ℕ} (hn : 8 ≤ n) {z : Fin n → ℂ}
    (hz : ∀ j, z j ∈ farSet) :
    ∃ i j : Fin n, i < j ∧ dist (z i) (z j) ≤ 22 * (1 / 4 : ℝ) ^ (n * n.choose 2) := by
  classical
  by_cases hinj : Function.Injective z
  · let k := n / 2
    let bad : Finset ℂ := insert 10 (insert 0 ((Finset.range k).image clusterPoint))
    let inside : Finset (Fin n) := Finset.univ.filter (fun i => z i ∈ bad)
    let outside : Finset (Fin n) := Finset.univ.filter (fun i => z i ∉ bad)
    have hb : bad.card ≤ k + 2 := by
      dsimp [bad]
      calc
        _ ≤ (insert 0 ((Finset.range k).image clusterPoint)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ((Finset.range k).image clusterPoint).card + 2 := by
          have := Finset.card_insert_le (0 : ℂ) ((Finset.range k).image clusterPoint)
          omega
        _ ≤ k + 2 := by
          have h := Finset.card_image_le (s := Finset.range k) (f := clusterPoint)
          rw [Finset.card_range] at h
          omega
    have hins : inside.card ≤ bad.card :=
      Finset.card_le_card_of_injOn z (fun i hi => (Finset.mem_filter.mp hi).2) hinj.injOn
    have htotal : inside.card + outside.card = n := by
      simpa only [inside, outside, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin n => z i ∈ bad)
    have htwo : 1 < outside.card := by
      dsimp [k] at hb
      omega
    obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp htwo
    have hsmall (a : Fin n) (ha : a ∈ outside) : ‖z a‖ ≤ (1 / 4 : ℝ) ^ (n * n.choose 2) := by
      have ha' : z a ∉ bad := (Finset.mem_filter.mp ha).2
      have ha0 : z a ≠ 0 := fun h => ha' (by simp [bad, h])
      have ha10 : z a ≠ 10 := fun h => ha' (by simp [bad, h])
      obtain ⟨b, hbz⟩ : z a ∈ Set.range clusterPoint := by
        have hs := hz a
        simpa [farSet, nearSet, ha0, ha10] using hs
      have hkb : k ≤ b := by
        by_contra! hbk
        apply ha'
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hbk, hbz⟩))
      have hnb : n ≤ 2 * (b + 1) := by
        dsimp [k] at hkb
        omega
      have hpow : n * n.choose 2 ≤ decayIndex b := calc
        _ ≤ n * n ^ 2 := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
        _ = n ^ 3 := by ring
        _ ≤ _ := Nat.pow_le_pow_left hnb _
      rw [← hbz, clusterPoint, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).2 hpow
    have hclose : dist (z i) (z j) ≤ 22 * (1 / 4 : ℝ) ^ (n * n.choose 2) := by
      rw [dist_eq_norm]
      nlinarith [norm_sub_le (z i) (z j), hsmall i hi, hsmall j hj,
        show 0 ≤ (1 / 4 : ℝ) ^ (n * n.choose 2) by positivity]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, hclose⟩
    · exact ⟨j, i, hgt, by simpa [dist_comm] using hclose⟩
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
    have hclose : dist (z i) (z j) ≤ 22 * (1 / 4 : ℝ) ^ (n * n.choose 2) := by
      rw [hij, dist_self]
      positivity
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, hclose⟩
    · exact ⟨j, i, hgt, by simpa [dist_comm] using hclose⟩

private theorem farSet_vandermonde_bound {n : ℕ} (hn : 8 ≤ n)
    {z : Fin n → ℂ} (hz : ∀ i, z i ∈ farSet) :
    EHP1040.vandermondeRoot n z ≤ ENNReal.ofReal (22 * (1 / 4 : ℝ) ^ n) := by
  classical
  let pairs := EHP1040.indexPairs n
  let q := ENNReal.ofReal (1 / 4)
  let d := n.choose 2
  have hd : 0 < d := Nat.choose_pos (by omega)
  have hpaircard : pairs.card = d := by
    unfold pairs d EHP1040.indexPairs
    rw [Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin]
  obtain ⟨i, j, hij, hclose⟩ := farSet_close_pair hn hz
  have hp : (i, j) ∈ pairs := by simpa [pairs, EHP1040.indexPairs] using hij
  let f : Fin n × Fin n → ℝ≥0∞ := fun ij => ENNReal.ofReal (dist (z ij.1) (z ij.2))
  have hsmall : f (i, j) ≤ 22 * q ^ (n * d) := by
    apply (ENNReal.ofReal_le_ofReal hclose).trans_eq
    simp only [q, d, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 22),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  have hother (ij : Fin n × Fin n) : f ij ≤ 22 := by
    simpa [f] using ENNReal.ofReal_le_ofReal (farSet_dist_le (hz ij.1) (hz ij.2))
  change (∏ p ∈ pairs, f p) ^ (d : ℝ)⁻¹ ≤ ENNReal.ofReal (22 * (1 / 4 : ℝ) ^ n)
  apply (ENNReal.rpow_inv_le_iff (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
  rw [ENNReal.rpow_natCast, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
  change (∏ p ∈ pairs, f p) ≤ (ENNReal.ofReal 22 * q ^ n) ^ d
  have hf : ENNReal.ofReal 22 = 22 := by norm_num
  rw [hf, ← Finset.mul_prod_erase pairs f hp]
  calc
    _ ≤ (22 * q ^ (n * d)) * ∏ _p ∈ pairs.erase (i, j), (22 : ℝ≥0∞) :=
      mul_le_mul' hsmall (Finset.prod_le_prod fun p _ => hother p)
    _ = (22 * q ^ n) ^ d := by
      rw [Finset.prod_const, Finset.card_erase_of_mem hp, hpaircard, mul_pow, pow_mul]
      have hd' : d = (d - 1) + 1 := by omega
      conv_rhs => rw [show (22 : ℝ≥0∞) ^ d = 22 ^ (d - 1) * 22 by rw [← pow_succ, ← hd']]
      simp only [mul_assoc, mul_left_comm, mul_comm]

private theorem cluster_transfinite_diameter_zero {F : Set ℂ} (hF : F ⊆ farSet) :
    EHP1040.transfiniteDiameter F = 0 := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      EHP1040.diameterAt n F ≤ ENNReal.ofReal (22 * (1 / 4 : ℝ) ^ n) := by
    filter_upwards [eventually_ge_atTop (8 : ℕ)] with n hn
    exact iSup_le fun z => iSup_le fun hz => farSet_vandermonde_bound hn (fun i => hF (hz i))
  have htReal : Tendsto (fun n : ℕ => 22 * (1 / 4 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 by norm_num)).const_mul 22
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (22 * (1 / 4 : ℝ) ^ n)) atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htReal
  apply le_antisymm _ bot_le
  unfold EHP1040.transfiniteDiameter
  exact (limsup_le_limsup hbound).trans_eq ht.limsup_eq

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hnear : IsClosed nearSet := clusterPoint_tendsto.isCompact_insert_range.isClosed
  have hfar : IsClosed farSet := (clusterPoint_tendsto.isCompact_insert_range.insert 10).isClosed
  have hni : nearSet.Infinite :=
    (Set.infinite_range_of_injective clusterPoint_injective).mono (Set.subset_insert _ _)
  have hsub : nearSet ⊆ farSet := Set.subset_insert _ _
  have hfi : farSet.Infinite := hni.mono hsub
  have hcap : EHP1040.transfiniteDiameter nearSet = EHP1040.transfiniteDiameter farSet :=
    (cluster_transfinite_diameter_zero hsub).trans (cluster_transfinite_diameter_zero (fun _ h => h)).symm
  have heq := h nearSet farSet hnear hni hfar hfi hcap
  have hlt := infimum_small_lt_infimum_cluster nearSet_bound
    (show (0 : ℂ) ∈ farSet from Or.inr (Or.inl rfl)) (show (10 : ℂ) ∈ farSet from Or.inl rfl)
  exact hlt.ne heq.symm

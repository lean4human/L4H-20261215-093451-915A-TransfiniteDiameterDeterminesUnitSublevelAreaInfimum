import Target

/-!
Two closed infinite sets of transfinite diameter zero with different area infima.
`smallSet` consists of zero and the numbers `2 ^ (-(k + 3) ^ 3)`, and `bigSet` is `smallSet`
together with the point ten.
Among `n` distinct points of `bigSet` two have a distance of at most `2 ^ (-n ^ 3)`, which forces the
geometric mean of the distances below `10 * 2 ^ (-n)`.
All points of `smallSet` are close to zero, so each unit sublevel set contains the disk of radius one
half. The polynomial with the roots zero and ten has a unit sublevel set inside two disks of radius
one fifth.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The fast sequence. -/
noncomputable def fast (k : ℕ) : ℝ := (1 / 2) ^ ((k + 3) ^ 3)

theorem fast_pos (k : ℕ) : 0 < fast k := by unfold fast; positivity

theorem fast_anti {k l : ℕ} (h : k ≤ l) : fast l ≤ fast k :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_left (by omega) 3)

theorem fast_le (k : ℕ) : fast k ≤ 1 / 2 := by
  have h : 1 ≤ (k + 3) ^ 3 := Nat.one_le_pow _ _ (by omega)
  calc fast k ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    _ = 1 / 2 := by norm_num

theorem fast_injective : Function.Injective fast := by
  intro k l h
  have h1 := pow_right_injective₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) h
  have h2 := Nat.pow_left_injective (by norm_num : 3 ≠ 0) h1
  omega

theorem fast_tendsto : Tendsto (fun k => (fast k : ℂ)) atTop (𝓝 0) := by
  have h : Tendsto fast atTop (𝓝 0) := by
    refine squeeze_zero (fun k => (fast_pos k).le) (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (le_trans (by omega : k ≤ k + 3) (Nat.le_self_pow (by norm_num) _))
  have h2 := (Complex.continuous_ofReal.tendsto 0).comp h
  rw [Complex.ofReal_zero] at h2
  exact h2

/-- Zero and the fast sequence. -/
def smallSet : Set ℂ := insert 0 (range fun k => (fast k : ℂ))

/-- The small set with one distant point. -/
def bigSet : Set ℂ := insert 10 smallSet

theorem small_compact : IsCompact smallSet := fast_tendsto.isCompact_insert_range

theorem small_infinite : smallSet.Infinite :=
  (infinite_range_of_injective fun _ _ h =>
    fast_injective (Complex.ofReal_injective h)).mono (subset_insert _ _)

/-- Each point of the small set beyond the first `K` terms is a real number in a short interval. -/
theorem tail_point {K : ℕ} {w : ℂ} (hw : w ∈ bigSet) (h10 : w ≠ 10)
    (h : ∀ k < K, w ≠ (fast k : ℂ)) : ∃ t : ℝ, w = t ∧ 0 ≤ t ∧ t ≤ fast K := by
  rcases hw with rfl | rfl | ⟨k, rfl⟩
  · exact absurd rfl h10
  · exact ⟨0, by simp, le_rfl, (fast_pos K).le⟩
  · refine ⟨fast k, rfl, (fast_pos k).le, fast_anti ?_⟩
    by_contra hk
    exact h k (by omega) rfl

/-- All points of the big set are real numbers between zero and ten. -/
theorem big_real {w : ℂ} (hw : w ∈ bigSet) : ∃ t : ℝ, w = t ∧ 0 ≤ t ∧ t ≤ 10 := by
  rcases hw with rfl | rfl | ⟨k, rfl⟩
  · exact ⟨10, by simp, by norm_num, le_rfl⟩
  · exact ⟨0, by simp, le_rfl, by norm_num⟩
  · exact ⟨fast k, rfl, (fast_pos k).le, (fast_le k).trans (by norm_num)⟩

theorem dist_real_le {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ c) (ht' : t ≤ c) :
    dist (s : ℂ) (t : ℂ) ≤ c := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Among `n` distinct points two are very close. -/
theorem close_pair {n : ℕ} (hn : 3 ≤ n) (z : Fin n → ℂ) (hz : ∀ i, z i ∈ bigSet)
    (hi : Function.Injective z) : ∃ i j, i < j ∧ dist (z i) (z j) ≤ (1 / 2) ^ (n ^ 3) := by
  classical
  let E : Finset ℂ := insert 10 ((Finset.range (n - 3)).image fun k => (fast k : ℂ))
  have hE : E.card ≤ n - 2 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := Finset.range (n - 3)) (f := fun k => (fast k : ℂ))
    rw [Finset.card_range] at this
    omega
  have h1 : (Finset.univ.filter fun i => z i ∈ E).card ≤ n - 2 :=
    (Finset.card_le_card_of_injOn z (by intro i; simp) hi.injOn).trans hE
  have h2 : 1 < (Finset.univ.filter fun i => ¬ z i ∈ E).card := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => z i ∈ E)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have key : ∀ i, ¬ z i ∈ E → ∃ t : ℝ, z i = t ∧ 0 ≤ t ∧ t ≤ (1 / 2) ^ (n ^ 3) := by
    intro i hiE
    have hf : fast (n - 3) = (1 / 2) ^ (n ^ 3) := by
      unfold fast
      rw [Nat.sub_add_cancel hn]
    rw [← hf]
    refine tail_point (hz i) (fun h => hiE ?_) fun k hk h => hiE ?_
    · rw [h]
      exact Finset.mem_insert_self _ _
    · rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk))
  obtain ⟨i, hi1, j, hj1, hij⟩ := Finset.one_lt_card.1 h2
  obtain ⟨s, hs, hs0, hs1⟩ := key i (Finset.mem_filter.1 hi1).2
  obtain ⟨t, ht, ht0, ht1⟩ := key j (Finset.mem_filter.1 hj1).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, by rw [hs, ht]; exact dist_real_le hs0 ht0 hs1 ht1⟩
  · exact ⟨j, i, h, by rw [hs, ht]; exact dist_real_le ht0 hs0 ht1 hs1⟩

theorem pairs_card (n : ℕ) : (EHP1040.indexPairs n).card = n.choose 2 := by
  have h := Finset.card_powersetCard 2 (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
  · intro p hp
    have hlt : p.1 < p.2 := by simpa [EHP1040.indexPairs] using hp
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
    have h1 : a < b := by simpa [EHP1040.indexPairs] using hp
    have h2 : c < d := by simpa [EHP1040.indexPairs] using hq
    have e1 : a ∈ ({c, d} : Finset (Fin n)) := by rw [← h]; simp
    have e2 : b ∈ ({c, d} : Finset (Fin n)) := by rw [← h]; simp
    have e3 : c ∈ ({a, b} : Finset (Fin n)) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at e1 e2 e3
    rw [Prod.mk.injEq]
    constructor <;> omega
  · intro s hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hs).2
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(a, b), by simpa [EHP1040.indexPairs] using h, rfl⟩
    · exact ⟨(b, a), by simpa [EHP1040.indexPairs] using h, Finset.pair_comm _ _⟩

/-- The bound for the geometric mean. -/
noncomputable def bound (n : ℕ) : ℝ := 10 * (1 / 2) ^ n

theorem root_le {n : ℕ} (hn : 3 ≤ n) (z : Fin n → ℂ) (hz : ∀ i, z i ∈ bigSet) :
    EHP1040.vandermondeRoot n z ≤ ENNReal.ofReal (bound n) := by
  have hC : n.choose 2 ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hb : 0 ≤ bound n := by unfold bound; positivity
  have key : ∏ ij ∈ EHP1040.indexPairs n, ENNReal.ofReal (dist (z ij.1) (z ij.2)) ≤
      ENNReal.ofReal (bound n) ^ n.choose 2 := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => dist_nonneg, ← ENNReal.ofReal_pow hb]
    apply ENNReal.ofReal_le_ofReal
    by_cases hi : Function.Injective z
    · obtain ⟨i, j, hij, hd⟩ := close_pair hn z hz hi
      have hm : (i, j) ∈ EHP1040.indexPairs n := by simpa [EHP1040.indexPairs] using hij
      rw [← Finset.mul_prod_erase _ _ hm]
      have h1 : ∏ p ∈ (EHP1040.indexPairs n).erase (i, j), dist (z p.1) (z p.2) ≤
          10 ^ (n.choose 2 - 1) := by
        have e : ∏ _p ∈ (EHP1040.indexPairs n).erase (i, j), (10 : ℝ) = 10 ^ (n.choose 2 - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hm, pairs_card]
        rw [← e]
        gcongr with p _
        obtain ⟨s, hs, hs0, hs1⟩ := big_real (hz p.1)
        obtain ⟨t, ht, ht0, ht1⟩ := big_real (hz p.2)
        rw [hs, ht]
        exact dist_real_le hs0 ht0 hs1 ht1
      have h2 : n * n.choose 2 ≤ n ^ 3 := by
        have : n.choose 2 ≤ n ^ 2 := Nat.choose_le_pow n 2
        calc n * n.choose 2 ≤ n * n ^ 2 := Nat.mul_le_mul_left _ this
          _ = n ^ 3 := by ring
      calc dist (z i) (z j) * ∏ p ∈ (EHP1040.indexPairs n).erase (i, j), dist (z p.1) (z p.2)
          ≤ (1 / 2) ^ (n ^ 3) * 10 ^ (n.choose 2 - 1) :=
            mul_le_mul hd h1 (Finset.prod_nonneg fun _ _ => dist_nonneg) (by positivity)
        _ ≤ (1 / 2) ^ (n * n.choose 2) * 10 ^ n.choose 2 :=
            mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) h2)
              (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity) (by positivity)
        _ = bound n ^ n.choose 2 := by
            unfold bound
            rw [mul_pow, ← pow_mul, mul_comm]
    · obtain ⟨i, j, he, hne⟩ : ∃ i j, z i = z j ∧ i ≠ j := by
        simpa [Function.Injective] using hi
      have h0 : ∏ ij ∈ EHP1040.indexPairs n, dist (z ij.1) (z ij.2) = 0 := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact Finset.prod_eq_zero (i := (i, j)) (by simpa [EHP1040.indexPairs] using h)
            (by simp [he])
        · exact Finset.prod_eq_zero (i := (j, i)) (by simpa [EHP1040.indexPairs] using h)
            (by simp [he])
      rw [h0]
      positivity
  calc EHP1040.vandermondeRoot n z
      ≤ (ENNReal.ofReal (bound n) ^ n.choose 2) ^ ((n.choose 2 : ℝ)⁻¹) :=
        ENNReal.rpow_le_rpow key (by positivity)
    _ = ENNReal.ofReal (bound n) := ENNReal.pow_rpow_inv_natCast hC _

theorem big_diameter : EHP1040.transfiniteDiameter bigSet = 0 := by
  have h1 : Tendsto (fun n => ENNReal.ofReal (bound n)) atTop (𝓝 0) := by
    have : Tendsto bound atTop (𝓝 0) := by
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 10
      rw [mul_zero] at h2
      exact h2
    simpa using ENNReal.tendsto_ofReal this
  refine le_antisymm ?_ bot_le
  rw [← h1.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact iSup₂_le fun z hz => root_le hn z hz

theorem small_diameter : EHP1040.transfiniteDiameter smallSet = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← big_diameter]
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
  exact iSup₂_le fun z hz => le_iSup₂_of_le z (fun i => mem_insert_of_mem _ (hz i)) le_rfl

theorem product_lt {z : ℂ} (l : List ℂ) (hl : l ≠ []) (h : ∀ r ∈ l, ‖z - r‖ < 1) :
    ‖EHP1040.rootProduct l z‖ < 1 := by
  unfold EHP1040.rootProduct
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, norm_mul]
    have ha := h a (by simp)
    rcases eq_or_ne l [] with rfl | hne
    · simpa using ha
    · have := ih hne fun r hr => h r (by simp [hr])
      nlinarith [norm_nonneg (z - a), norm_nonneg ((l.map fun r => z - r).prod)]

theorem small_area : volume (Metric.ball (0 : ℂ) (1 / 2)) ≤
    EHP1040.polynomialSublevelInfimum smallSet := by
  refine le_iInf fun l => measure_mono fun z hz => ?_
  refine product_lt l.1 l.2.1 fun r hr => ?_
  have hz' : ‖z‖ < 1 / 2 := by simpa using hz
  have hr' : ‖r‖ ≤ 1 / 2 := by
    rcases l.2.2 r hr with rfl | ⟨k, rfl⟩
    · simp
    · change ‖((fast k : ℝ) : ℂ)‖ ≤ 1 / 2
      rw [Complex.norm_real, Real.norm_of_nonneg (fast_pos k).le]
      exact fast_le k
  linarith [norm_sub_le z r]

theorem big_area : EHP1040.polynomialSublevelInfimum bigSet ≤
    volume (Metric.ball (0 : ℂ) (1 / 5)) + volume (Metric.ball (10 : ℂ) (1 / 5)) := by
  have hl : ∀ z ∈ ([0, 10] : List ℂ), z ∈ bigSet := by
    intro z hz
    rcases List.mem_pair.1 hz with rfl | rfl
    · exact mem_insert_of_mem _ (mem_insert _ _)
    · exact mem_insert _ _
  have hs : {z : ℂ | ‖EHP1040.rootProduct [0, 10] z‖ < 1} ⊆
      Metric.ball 0 (1 / 5) ∪ Metric.ball 10 (1 / 5) := by
    intro z hz
    have hz' : ‖z‖ * ‖z - 10‖ < 1 := by
      simpa [EHP1040.rootProduct] using hz
    have h10 : (10 : ℝ) ≤ ‖z‖ + ‖z - 10‖ := by
      have := norm_sub_le z (z - 10)
      simpa using this
    by_cases h : ‖z‖ < 1 / 5
    · left
      simpa using h
    · right
      rw [Metric.mem_ball, Complex.dist_eq]
      by_contra h'
      push Not at h h'
      rcases le_total ‖z‖ 5 with h5 | h5 <;> nlinarith
  exact (iInf_le _ ⟨[0, 10], by simp, hl⟩).trans ((measure_mono hs).trans (measure_union_le _ _))

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro H
  have h := H smallSet bigSet small_compact.isClosed small_infinite (small_compact.insert 10).isClosed
    (small_infinite.mono (subset_insert _ _)) (small_diameter.trans big_diameter.symm)
  have h1 := small_area
  rw [h] at h1
  have h2 := h1.trans big_area
  rw [Complex.volume_ball, Complex.volume_ball, Complex.volume_ball, ← add_mul] at h2
  have h3 := (ENNReal.mul_le_mul_iff_left (by simpa using NNReal.pi_ne_zero) (by simp)).1 h2
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h3
  norm_num at h3

import DoubleArcRigidity.Defs

/-!
# Euclidean balls and points of density one

The Lebesgue density theorem for Euclidean balls, and its corollaries.

Route.
* `Space k = ℂ × (Fin k → ℝ)` carries the sup norm, and `eball` is the Euclidean ball
  written through `dot`. The private map `T` from `Space k` to the Euclidean space
  `EE k = WithLp 2 (ℂ × EuclideanSpace ℝ (Fin k))` is continuous with continuous
  inverse, preserves the volume and satisfies `‖T v‖ ^ 2 = dot v v`. So
  `eball z r = T ⁻¹' Metric.ball (T z) |r|` (`eball_eq`), which gives the first block.
* `volume_eball_of_pos` (private): for `r > 0` the volume of `eball z r` is `r ^ n` times
  the volume of the unit ball of `EE k`, where `n` is the dimension of `EE k`.
* Lebesgue density theorem for Euclidean balls (`density1_ae_eq`). Mathlib has it for
  the closed metric balls of `EE k`
  (`Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet`). Spheres are null, so it
  holds for open balls (`measure_inter_closedBall_eq`), and `T` carries it to `Space k`.
* `measurableSet_density1`: for fixed `r`, `z ↦ volume (A ∩ eball z r)` is measurable
  (`measurable_measure_prodMk_left` on `{(z, w) | w ∈ A ∧ dot (w - z) (w - z) < r ^ 2}`).
  In the definition of the limit the radii can be restricted to rationals
  (`mem_density1_iff_rat`): if `t * r ≤ q ≤ r`, the density ratio at radius `r` is at
  least `t ^ n` times the ratio at radius `q` (`ratio_lower`), and for `t < 1` there is
  a rational `q` between `t * r` and `r`. The limit of a countable family of measurable
  functions is then handled by `measurableSet_tendsto`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-! ## Transport to a Euclidean space (private) -/

private abbrev EE (k : ℕ) : Type := WithLp 2 (ℂ × EuclideanSpace ℝ (Fin k))

private def T (v : Space k) : EE k := WithLp.toLp 2 (v.1, WithLp.toLp 2 v.2)

private def Tinv (e : EE k) : Space k := ((WithLp.ofLp e).1, WithLp.ofLp (WithLp.ofLp e).2)

private lemma T_sub (v w : Space k) : T (v - w) = T v - T w := by
  simp [T]; rfl

private lemma norm_T_sq (v : Space k) : ‖T v‖ ^ 2 = dot v v := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq]
  simp [T, dot, WithLp.fst, WithLp.snd, sq]
  rw [← sq, Complex.sq_norm, Complex.normSq_apply]

private lemma measurePreserving_T : MeasurePreserving (T : Space k → EE k) volume volume := by
  have h1 : MeasurePreserving
      (Prod.map id (WithLp.toLp 2) : Space k → ℂ × EuclideanSpace ℝ (Fin k)) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin k))
  exact (WithLp.volume_preserving_toLp ℂ (EuclideanSpace ℝ (Fin k))).comp h1

private lemma continuous_T : Continuous (T : Space k → EE k) := by
  unfold T
  fun_prop

private lemma continuous_Tinv : Continuous (Tinv : EE k → Space k) := by
  unfold Tinv
  fun_prop

private lemma measurable_Tinv : Measurable (Tinv : EE k → Space k) :=
  continuous_Tinv.measurable

private lemma eball_eq (z : Space k) (r : ℝ) : eball z r = T ⁻¹' Metric.ball (T z) |r| := by
  ext w
  change dot (w - z) (w - z) < r ^ 2 ↔ dist (T w) (T z) < |r|
  rw [dist_eq_norm, ← T_sub, ← norm_T_sq, ← sq_abs r, sq_lt_sq₀ (norm_nonneg _) (abs_nonneg r)]

private lemma volume_eball_eq (z : Space k) (r : ℝ) :
    volume (eball z r) = volume (Metric.ball (T z) |r|) := by
  rw [eball_eq]
  exact measurePreserving_T.measure_preimage measurableSet_ball.nullMeasurableSet

private lemma volume_inter_eball_eq {A : Set (Space k)} (hA : MeasurableSet A) (z : Space k)
    (r : ℝ) : volume (A ∩ eball z r) = volume (Tinv ⁻¹' A ∩ Metric.ball (T z) |r|) := by
  have : A ∩ eball z r = T ⁻¹' (Tinv ⁻¹' A ∩ Metric.ball (T z) |r|) := by
    rw [eball_eq]; rfl
  rw [this]
  exact measurePreserving_T.measure_preimage
    ((measurable_Tinv hA).inter measurableSet_ball).nullMeasurableSet

private lemma eball_mono (z : Space k) {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) :
    eball z q ⊆ eball z r :=
  fun w (hw : dot (w - z) (w - z) < q ^ 2) => show dot (w - z) (w - z) < r ^ 2 from
    hw.trans_le (pow_le_pow_left₀ hq hqr 2)

/-! ## Euclidean balls -/

theorem isOpen_eball (z : Space k) (r : ℝ) : IsOpen (eball z r) := by
  rw [eball_eq]
  exact Metric.isOpen_ball.preimage continuous_T

theorem measurableSet_eball (z : Space k) (r : ℝ) : MeasurableSet (eball z r) := by
  exact (isOpen_eball z r).measurableSet

theorem mem_eball_self (z : Space k) {r : ℝ} (hr : 0 < r) : z ∈ eball z r := by
  show dot (z - z) (z - z) < r ^ 2
  simpa [dot] using pow_pos hr 2

/-- Euclidean balls are neighbourhoods of their centre. -/
theorem eball_mem_nhds (z : Space k) {r : ℝ} (hr : 0 < r) : eball z r ∈ 𝓝 z := by
  exact (isOpen_eball z r).mem_nhds (mem_eball_self z hr)

/-- Every neighbourhood of `z` contains a Euclidean ball centred at `z`. -/
theorem exists_eball_subset {U : Set (Space k)} {z : Space k} (hU : U ∈ 𝓝 z) :
    ∃ r : ℝ, 0 < r ∧ eball z r ⊆ U := by
  have h : Tinv ⁻¹' U ∈ 𝓝 (T z) := continuous_Tinv.continuousAt.preimage_mem_nhds hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨ε, hε, ?_⟩
  rw [eball_eq, abs_of_pos hε]
  exact fun w hw => hsub hw

theorem volume_eball_pos (z : Space k) {r : ℝ} (hr : 0 < r) : 0 < volume (eball z r) := by
  rw [volume_eball_eq]
  exact Metric.measure_ball_pos _ _ (abs_pos.2 hr.ne')

theorem volume_eball_lt_top (z : Space k) (r : ℝ) : volume (eball z r) < ⊤ := by
  rw [volume_eball_eq]
  exact measure_ball_lt_top

/-! ## Points of density one -/

/-- `E^(1)` depends only on the Lebesgue class of `E`. -/
theorem density1_congr_ae {A B : Set (Space k)} (h : A =ᵐ[volume] B) :
    density1 A = density1 B := by
  have hAB : ∀ z r, volume (A ∩ eball z r) = volume (B ∩ eball z r) := fun z r =>
    measure_congr (ae_eq_set_inter h
      (Filter.EventuallyEqSet.refl (ae volume) (eball z r)))
  ext z
  unfold density1
  simp only [hAB]

private lemma measure_inter_closedBall_eq (S : Set (EE k)) (x : EE k) {r : ℝ} (hr : 0 < r) :
    volume (S ∩ Metric.closedBall x r) = volume (S ∩ Metric.ball x r) := by
  refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _ Metric.ball_subset_closedBall))
  calc volume (S ∩ Metric.closedBall x r)
      ≤ volume (S ∩ Metric.ball x r ∪ Metric.sphere x r) := by
        refine measure_mono ?_
        rintro w ⟨hwS, hw⟩
        rcases (Metric.mem_closedBall.1 hw).lt_or_eq with h | h
        · exact Or.inl ⟨hwS, h⟩
        · exact Or.inr h
    _ ≤ volume (S ∩ Metric.ball x r) + volume (Metric.sphere x r) := measure_union_le _ _
    _ = volume (S ∩ Metric.ball x r) := by
        rw [Measure.addHaar_sphere_of_ne_zero _ _ hr.ne', add_zero]

/-- Lebesgue density theorem: `E^(1)` and `E` differ by a Lebesgue null set. -/
theorem density1_ae_eq {A : Set (Space k)} (hA : MeasurableSet A) :
    density1 A =ᵐ[volume] A := by
  have hSm : MeasurableSet (Tinv ⁻¹' A : Set (EE k)) := measurable_Tinv hA
  have h1 := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (volume : Measure (EE k)) hSm
  have h2 := measurePreserving_T.quasiMeasurePreserving.ae h1
  filter_upwards [h2] with z hz
  have key : (fun r : ℝ => volume (Tinv ⁻¹' A ∩ Metric.closedBall (T z) r) /
      volume (Metric.closedBall (T z) r)) =ᶠ[𝓝[>] 0]
      (fun r : ℝ => volume (A ∩ eball z r) / volume (eball z r)) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hd := measure_inter_closedBall_eq univ (T z) hr
    rw [univ_inter, univ_inter] at hd
    rw [volume_inter_eball_eq hA, volume_eball_eq, abs_of_pos hr,
      measure_inter_closedBall_eq _ _ hr, hd]
  have hz' := hz.congr' key
  change Tendsto _ _ _ ↔ z ∈ A
  by_cases hzA : z ∈ A
  · rw [Set.indicator_of_mem (show T z ∈ Tinv ⁻¹' A from hzA)] at hz'
    exact ⟨fun _ => hzA, fun _ => hz'⟩
  · rw [Set.indicator_of_notMem (show T z ∉ Tinv ⁻¹' A from hzA)] at hz'
    exact ⟨fun h => absurd (tendsto_nhds_unique h hz') one_ne_zero, fun h => absurd h hzA⟩

private lemma volume_eball_of_pos (z : Space k) {r : ℝ} (hr : 0 < r) :
    volume (eball z r) = ENNReal.ofReal (r ^ Module.finrank ℝ (EE k)) *
      volume (Metric.ball (0 : EE k) 1) := by
  rw [volume_eball_eq, abs_of_pos hr, Measure.addHaar_ball_of_pos _ _ hr]

private lemma ratio_le_one (A : Set (Space k)) (z : Space k) (r : ℝ) :
    volume (A ∩ eball z r) / volume (eball z r) ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_right)

private lemma ratio_lower (A : Set (Space k)) (z : Space k) {q r t : ℝ} (ht : 0 ≤ t)
    (hq : t * r ≤ q) (hq0 : 0 < q) (hqr : q ≤ r) :
    volume (A ∩ eball z q) / volume (eball z q) *
        ENNReal.ofReal (t ^ Module.finrank ℝ (EE k)) ≤
      volume (A ∩ eball z r) / volume (eball z r) := by
  have hr : 0 < r := hq0.trans_le hqr
  have hV0 : volume (eball z r) ≠ 0 := (volume_eball_pos z hr).ne'
  have hVt : volume (eball z r) ≠ ⊤ := (volume_eball_lt_top z r).ne
  have hVq0 : volume (eball z q) ≠ 0 := (volume_eball_pos z hq0).ne'
  have hVqt : volume (eball z q) ≠ ⊤ := (volume_eball_lt_top z q).ne
  have hscale : ENNReal.ofReal (t ^ Module.finrank ℝ (EE k)) * volume (eball z r) ≤
      volume (eball z q) := by
    rw [volume_eball_of_pos z hr, volume_eball_of_pos z hq0, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg ht _), ← mul_pow]
    exact mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg ht hr.le) hq _)) _
  rw [ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hVt), mul_assoc]
  calc volume (A ∩ eball z q) / volume (eball z q) *
        (ENNReal.ofReal (t ^ Module.finrank ℝ (EE k)) * volume (eball z r))
      ≤ volume (A ∩ eball z q) / volume (eball z q) * volume (eball z q) :=
        mul_le_mul_right hscale _
    _ = volume (A ∩ eball z q) := ENNReal.div_mul_cancel hVq0 hVqt
    _ ≤ volume (A ∩ eball z r) :=
        measure_mono (inter_subset_inter_right _ (eball_mono z hq0.le hqr))

private lemma mem_density1_iff_rat (A : Set (Space k)) (z : Space k) :
    z ∈ density1 A ↔ Tendsto (fun q : ℚ => volume (A ∩ eball z q) / volume (eball z q))
      (comap ((↑) : ℚ → ℝ) (𝓝[>] 0)) (𝓝 1) := by
  constructor
  · intro h
    exact h.comp tendsto_comap
  · intro h
    change Tendsto (fun r : ℝ => volume (A ∩ eball z r) / volume (eball z r)) (𝓝[>] 0) (𝓝 1)
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb =>
      Eventually.of_forall fun r => (ratio_le_one A z r).trans_lt hb⟩
    obtain ⟨a', haa', ha'1⟩ := exists_between ha
    have hc : Tendsto (fun t : ℝ => a' * ENNReal.ofReal (t ^ Module.finrank ℝ (EE k)))
        (𝓝[<] 1) (𝓝 a') := by
      have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal (t ^ Module.finrank ℝ (EE k)))
          (𝓝 1) (𝓝 1) := by
        have := ENNReal.tendsto_ofReal ((continuous_pow (Module.finrank ℝ (EE k))).tendsto
          (1 : ℝ))
        simpa using this
      have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr ha'1.ne_top)
      rw [mul_one] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨t, hta, ht01⟩ :=
      ((hc.eventually (lt_mem_nhds haa')).and (Ioo_mem_nhdsLT zero_lt_one)).exists
    have hq : ∀ᶠ q : ℚ in comap ((↑) : ℚ → ℝ) (𝓝[>] 0),
        a' < volume (A ∩ eball z q) / volume (eball z q) :=
      h.eventually (lt_mem_nhds ha'1)
    rw [eventually_comap] at hq
    obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hq
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    obtain ⟨q, hq1, hq2⟩ :=
      exists_rat_btwn (show t * r < r by nlinarith [mul_pos (sub_pos.2 ht01.2) hr.1])
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (mul_nonneg ht01.1.le hr.1.le) hq1
    have hqf : a' < volume (A ∩ eball z q) / volume (eball z q) :=
      hδsub ⟨hq0, hq2.trans hr.2⟩ q rfl
    calc a < a' * ENNReal.ofReal (t ^ Module.finrank ℝ (EE k)) := hta
      _ ≤ volume (A ∩ eball z q) / volume (eball z q) *
          ENNReal.ofReal (t ^ Module.finrank ℝ (EE k)) := mul_le_mul_left hqf.le _
      _ ≤ volume (A ∩ eball z r) / volume (eball z r) :=
          ratio_lower A z ht01.1.le hq1.le hq0 hq2.le

private lemma measurable_measure_inter_eball {A : Set (Space k)} (hA : MeasurableSet A)
    (r : ℝ) : Measurable fun z : Space k => volume (A ∩ eball z r) := by
  have hc : Continuous fun p : Space k × Space k => dot (p.2 - p.1) (p.2 - p.1) := by
    have : (fun p : Space k × Space k => dot (p.2 - p.1) (p.2 - p.1)) =
        fun p => ‖T (p.2 - p.1)‖ ^ 2 := funext fun p => (norm_T_sq _).symm
    rw [this]
    exact ((continuous_T.comp (continuous_snd.sub continuous_fst)).norm).pow 2
  have hP : MeasurableSet
      {p : Space k × Space k | p.2 ∈ A ∧ dot (p.2 - p.1) (p.2 - p.1) < r ^ 2} :=
    (measurable_snd hA).inter (measurableSet_lt hc.measurable measurable_const)
  exact measurable_measure_prodMk_left hP

/-- The set of points of density one of a Borel set is Borel. -/
theorem measurableSet_density1 {A : Set (Space k)} (hA : MeasurableSet A) :
    MeasurableSet (density1 A) := by
  have hset : density1 A = {z | Tendsto
      (fun q : ℚ => volume (A ∩ eball z q) / volume (eball z q))
      (comap ((↑) : ℚ → ℝ) (𝓝[>] 0)) (𝓝 1)} := by
    ext z
    exact mem_density1_iff_rat A z
  rw [hset]
  refine measurableSet_tendsto (𝓝 1) fun q => ?_
  have hV : ∀ z : Space k, volume (eball z q) = volume (eball (0 : Space k) q) := fun z => by
    rw [volume_eball_eq, volume_eball_eq, Measure.addHaar_ball_center,
      Measure.addHaar_ball_center volume (T 0)]
  simp only [hV]
  exact (measurable_measure_inter_eball hA q).div_const _

theorem density1_idem {A : Set (Space k)} (hA : MeasurableSet A) :
    density1 (density1 A) = density1 A := by
  exact density1_congr_ae (density1_ae_eq hA)

/-- An open set that `A` fills up to a null set consists of points of density one. -/
theorem subset_density1_of_isOpen {A U : Set (Space k)} (hU : IsOpen U)
    (h : volume (U \ A) = 0) : U ⊆ density1 A := by
  intro z hz
  obtain ⟨ρ, hρ, hsub⟩ := exists_eball_subset (hU.mem_nhds hz)
  change Tendsto (fun r : ℝ => volume (A ∩ eball z r) / volume (eball z r)) (𝓝[>] 0) (𝓝 1)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have h1 : volume (A ∩ eball z r) = volume (eball z r) := by
    refine le_antisymm (measure_mono inter_subset_right) ?_
    calc volume (eball z r) ≤ volume (A ∩ eball z r ∪ U \ A) := by
          refine measure_mono fun w hw => ?_
          by_cases hwA : w ∈ A
          · exact Or.inl ⟨hwA, hw⟩
          · exact Or.inr ⟨hsub (eball_mono z hr.1.le hr.2.le hw), hwA⟩
      _ ≤ volume (A ∩ eball z r) + volume (U \ A) := measure_union_le _ _
      _ = volume (A ∩ eball z r) := by rw [h, add_zero]
  rw [h1, ENNReal.div_self (volume_eball_pos z hr.1).ne' (volume_eball_lt_top z r).ne]

/-- An open set that `A` meets in a null set contains no point of density one. -/
theorem disjoint_density1_of_isOpen {A U : Set (Space k)} (hU : IsOpen U)
    (h : volume (A ∩ U) = 0) : Disjoint (density1 A) U := by
  rw [Set.disjoint_left]
  intro z hzA hzU
  obtain ⟨ρ, hρ, hsub⟩ := exists_eball_subset (hU.mem_nhds hzU)
  have hz1 : Tendsto (fun r : ℝ => volume (A ∩ eball z r) / volume (eball z r))
      (𝓝[>] 0) (𝓝 1) := hzA
  have h0 : Tendsto (fun r : ℝ => volume (A ∩ eball z r) / volume (eball z r))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    have : volume (A ∩ eball z r) = 0 :=
      measure_mono_null (inter_subset_inter_right _
        (fun w hw => hsub (eball_mono z hr.1.le hr.2.le hw))) h
    rw [this, ENNReal.zero_div]
  exact one_ne_zero (tendsto_nhds_unique hz1 h0)

theorem density1_subset_closure (A : Set (Space k)) : density1 A ⊆ closure A := by
  intro z hz
  by_contra hzc
  have hdisj := disjoint_density1_of_isOpen (A := A) isClosed_closure.isOpen_compl
    (measure_mono_null (fun w hw => (hw.2 (subset_closure hw.1)).elim) measure_empty)
  exact Set.disjoint_left.1 hdisj hz hzc

/-- Points of density one are carried by measure-preserving Euclidean isometries. -/
theorem density1_image (A : Set (Space k)) (S : Space k ≃ᵐ Space k)
    (hdot : ∀ z w : Space k, dot (S w - S z) (S w - S z) = dot (w - z) (w - z))
    (hvol : MeasurePreserving S volume volume) :
    density1 (S '' A) = S '' density1 A := by
  have hpre : ∀ z r, S ⁻¹' eball (S z) r = eball z r := fun z r => by
    ext w
    change dot (S w - S z) (S w - S z) < r ^ 2 ↔ dot (w - z) (w - z) < r ^ 2
    rw [hdot]
  have hvolS : ∀ X : Set (Space k), volume (S ⁻¹' X) = volume X := fun X => by
    have := S.map_apply (μ := volume) X
    rw [hvol.map_eq] at this
    exact this.symm
  have key : ∀ z r, volume (S '' A ∩ eball (S z) r) = volume (A ∩ eball z r) := fun z r => by
    rw [← hvolS, preimage_inter, hpre, MeasurableEquiv.preimage_image]
  have keyV : ∀ z r, volume (eball (S z) r) = volume (eball z r) := fun z r => by
    rw [← hvolS, hpre]
  ext x
  obtain ⟨z, rfl⟩ := S.surjective x
  rw [S.injective.mem_set_image]
  change Tendsto _ _ _ ↔ Tendsto _ _ _
  simp only [key, keyV]

/-! ## Gaussian and Lebesgue null sets -/

private lemma pi_ac {n : ℕ} (μ ν : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) : Measure.pi μ ≪ Measure.pi ν := by
  induction n with
  | zero =>
    intro s hs
    rw [Measure.pi_of_empty ν] at hs
    rw [Measure.pi_of_empty μ]
    exact hs
  | succ n ih =>
    rw [← (MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove μ 0)).map_eq,
      ← (MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove ν 0)).map_eq]
    exact ((h 0).prod (ih _ _ fun j => h _)).map (MeasurableEquiv.measurable _)

private lemma gaussianPlane_ac : gaussianPlane ≪ (volume : Measure ℂ) := by
  rw [← (MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod).map_eq]
  exact ((gaussianReal_absolutelyContinuous 0 one_ne_zero).prod
    (gaussianReal_absolutelyContinuous 0 one_ne_zero)).map (MeasurableEquiv.measurable _)

private lemma ac_gaussianPlane : (volume : Measure ℂ) ≪ gaussianPlane := by
  rw [← (MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod).map_eq]
  exact ((gaussianReal_absolutelyContinuous' 0 one_ne_zero).prod
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero)).map (MeasurableEquiv.measurable _)

theorem stdGauss_absolutelyContinuous (k : ℕ) : stdGauss k ≪ (volume : Measure (Space k)) := by
  exact gaussianPlane_ac.prod (pi_ac _ _ fun _ => gaussianReal_absolutelyContinuous 0 one_ne_zero)

theorem volume_absolutelyContinuous_stdGauss (k : ℕ) :
    (volume : Measure (Space k)) ≪ stdGauss k := by
  exact ac_gaussianPlane.prod (pi_ac _ _ fun _ => gaussianReal_absolutelyContinuous' 0 one_ne_zero)

/-- The Gaussian perimeter depends only on the Lebesgue class of the set. -/
theorem gaussPerimeter_congr_ae {A B : Set (Space k)} (h : A =ᵐ[volume] B) :
    gaussPerimeter A = gaussPerimeter B := by
  have h' : A =ᵐ[stdGauss k] B := (stdGauss_absolutelyContinuous k).ae_le h
  unfold gaussPerimeter
  simp_rw [Measure.restrict_congr_set h']

end DoubleArc

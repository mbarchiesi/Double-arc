import DoubleArcRigidity.Density
import DoubleArcRigidity.Isometries

/-!
# Circular fibres, polar coordinates, and the rearranged set

Polar coordinates and Tonelli's theorem, and step R0.

Route.
* `beta E r y` is a quarter of the Lebesgue measure of
  `{θ ∈ [0, 2π) | pt r θ y ∈ E}`, which is at most `2π`, so `toReal` is harmless.
  Measurability in `(r, y)`: the set `{(p, θ) | θ ∈ Ico 0 (2π) ∧ pt p.1 θ p.2 ∈ E}` is
  measurable in the product, then `measurable_measure_prodMk_left`.
* The fibre of `Fmu E` over `(r, y)`, `r > 0`, is `{θ | arccos |cos θ| < beta E r y}`,
  because `‖(pt r θ y).1‖ = r` and `(pt r θ y).1.re = r cos θ`. Since
  `0 ≤ beta E r y ≤ π/2`, its part in `[0, π/2]` is `[0, β)`, and it is symmetric under
  `θ ↦ -θ` and `θ ↦ π - θ`, so its part in `[0, 2π)` has measure `4β`
  (`volume_inter_Ico_two_pi`).
* Polar coordinates: `Complex.lintegral_comp_polarCoord_symm`, on the domain
  `Ioi 0 ×ˢ Ioo (-π) π`, and Tonelli's theorem (`lintegral_polar`); the angle interval
  `(-π, π)` and `[0, 2π)` differ by the period `2π` and a null set. The volume of
  `Space k` is `volume.prod volume`. For the Gaussian measure: `gaussianReal` has density
  `gaussianPDFReal` with respect to `volume`, and the product of the two densities at
  `r e^{iθ}` does not depend on `θ` (`pdf_polar`).
* `standing_Fset` (R0) puts the pieces together: `Fset E = density1 (Fmu E)` is Borel
  (`measurableSet_density1`), `n`-symmetric (`isNSymm_Fmu`, `isNSymm_density1`), has
  the Gaussian measure of `E` (`density1_ae_eq`, `stdGauss_absolutelyContinuous`,
  `stdGauss_Fmu`) and the perimeter of `Fmu E` (`gaussPerimeter_congr_ae`), which by
  the assumed Theorem 1 is at most that of `E`. Since `Fmu E` is a competitor for `E`,
  the perimeters are equal, so `Fset E` is a minimizer. Idempotence of `density1` gives
  `Fset E = density1 (Fset E)`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-! ## The function `β` -/

private lemma continuous_pt₃ {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    {h : α → Fin k → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun q => pt (f q) (g q) (h q)) := by
  unfold pt; fun_prop

private lemma pt_fst_re (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.re = r * Real.cos θ := by
  simp [pt, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma pt_fst_im (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.im = r * Real.sin θ := by
  simp [pt, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma pt_norm {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (y : Fin k → ℝ) : ‖(pt r θ y).1‖ = r := by
  simp [pt, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

private lemma pt_eq_of {r θ r' θ' : ℝ} (y : Fin k → ℝ) (h1 : r * Real.cos θ = r' * Real.cos θ')
    (h2 : r * Real.sin θ = r' * Real.sin θ') : pt r θ y = pt r' θ' y := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · rw [pt_fst_re, pt_fst_re, h1]
  · rw [pt_fst_im, pt_fst_im, h2]

private lemma pt_neg (r θ : ℝ) (y : Fin k → ℝ) :
    pt r (-θ) y = (conj (pt r θ y).1, (pt r θ y).2) := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · simp [pt_fst_re, Real.cos_neg]
  · simp [pt_fst_im, Real.sin_neg]

private lemma pt_pi_sub (r θ : ℝ) (y : Fin k → ℝ) :
    pt r (π - θ) y = (-(conj (pt r θ y).1), (pt r θ y).2) := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · simp [pt_fst_re, Real.cos_pi_sub]
  · simp [pt_fst_im, Real.sin_pi_sub]

private lemma pt_add_two_pi (r θ : ℝ) (y : Fin k → ℝ) : pt r (θ + 2 * π) y = pt r θ y :=
  pt_eq_of y (by rw [Real.cos_add_two_pi]) (by rw [Real.sin_add_two_pi])

private lemma periodic_pt_mem (A : Set (Space k)) (r : ℝ) (y : Fin k → ℝ) :
    Function.Periodic (fun θ => θ ∈ {θ : ℝ | pt r θ y ∈ A}) (2 * π) := by
  intro θ
  simp only [mem_ofPred_eq, pt_add_two_pi]

private lemma volume_preimage_sub_const (c : ℝ) (A : Set ℝ) :
    volume ((fun θ => θ - c) ⁻¹' A) = volume A := by
  simp [sub_eq_add_neg]

private lemma volume_preimage_const_sub (c : ℝ) (A : Set ℝ) :
    volume ((fun θ => c - θ) ⁻¹' A) = volume A := by
  have : (fun θ => c - θ) ⁻¹' A = Neg.neg ⁻¹' ((fun h => h + c) ⁻¹' A) := by
    ext θ; simp [neg_add_eq_sub]
  rw [this, Measure.measure_preimage_neg, measure_preimage_add_right]

private lemma volume_inter_Ico_split {S : Set ℝ} (hS : MeasurableSet S) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    volume (S ∩ Ico a c) = volume (S ∩ Ico a b) + volume (S ∩ Ico b c) := by
  rw [← Ico_union_Ico_eq_Ico hab hbc, inter_union_distrib_left,
    measure_union (Disjoint.mono inter_subset_right inter_subset_right Ico_disjoint_Ico_same)
      (hS.inter measurableSet_Ico)]

/-- A set of angles symmetric under `θ ↦ -θ` and `θ ↦ π - θ` has, on `[0, 2π)`, four times
the measure of its part in the first quadrant. -/
private lemma volume_inter_Ico_two_pi {S : Set ℝ} (hS : MeasurableSet S)
    (hneg : ∀ θ, θ ∈ S ↔ -θ ∈ S) (hpi : ∀ θ, θ ∈ S ↔ π - θ ∈ S) :
    volume (S ∩ Ico 0 (2 * π)) = 4 * volume (S ∩ Icc 0 (π / 2)) := by
  have hπ := Real.pi_pos
  have hsub : ∀ θ, θ - π ∈ S ↔ θ ∈ S := fun θ => by
    rw [hpi θ, hneg (π - θ), neg_sub]
  have h1 : volume (S ∩ Ico 0 (π / 2)) = volume (S ∩ Icc 0 (π / 2)) :=
    measure_congr (EventuallyEqSet.rfl.inter Ico_ae_eq_Icc)
  have h2 : volume (S ∩ Ico (π / 2) π) = volume (S ∩ Icc 0 (π / 2)) := by
    have : S ∩ Ico (π / 2) π = (fun θ => π - θ) ⁻¹' (S ∩ Ioc 0 (π / 2)) := by
      ext θ
      simp only [mem_inter_iff, mem_Ico, mem_preimage, mem_Ioc, ← hpi θ]
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
    rw [this, volume_preimage_const_sub]
    exact measure_congr (EventuallyEqSet.rfl.inter Ioc_ae_eq_Icc)
  have h3 : volume (S ∩ Ico π (2 * π)) = volume (S ∩ Ico 0 π) := by
    have : S ∩ Ico π (2 * π) = (fun θ => θ - π) ⁻¹' (S ∩ Ico 0 π) := by
      ext θ
      simp only [mem_inter_iff, mem_Ico, mem_preimage, hsub θ]
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
    rw [this, volume_preimage_sub_const]
  rw [volume_inter_Ico_split hS (by linarith : (0:ℝ) ≤ π) (by linarith), h3,
    volume_inter_Ico_split hS (by linarith : (0:ℝ) ≤ π / 2) (by linarith), h1, h2]
  ring

private lemma beta_set_eq (E : Set (Space k)) (r : ℝ) (y : Fin k → ℝ) :
    {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt r θ y ∈ E} = {θ : ℝ | pt r θ y ∈ E} ∩ Ico 0 (2 * π) :=
  Set.ext fun _ => and_comm

private lemma volume_fibre_lt_top (E : Set (Space k)) (r : ℝ) (y : Fin k → ℝ) :
    volume ({θ : ℝ | pt r θ y ∈ E} ∩ Ico 0 (2 * π)) < ⊤ :=
  (measure_mono inter_subset_right).trans_lt (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)

private lemma ofReal_four_beta (E : Set (Space k)) (r : ℝ) (y : Fin k → ℝ) :
    ENNReal.ofReal (4 * beta E r y) = volume ({θ : ℝ | pt r θ y ∈ E} ∩ Ico 0 (2 * π)) := by
  rw [beta, beta_set_eq, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),
    ENNReal.ofReal_toReal (volume_fibre_lt_top E r y).ne]

theorem beta_nonneg (E : Set (Space k)) (r : ℝ) (y : Fin k → ℝ) : 0 ≤ beta E r y := by
  unfold beta
  exact div_nonneg ENNReal.toReal_nonneg (by norm_num)

theorem beta_le (E : Set (Space k)) (r : ℝ) (y : Fin k → ℝ) : beta E r y ≤ π / 2 := by
  have h0 : {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt r θ y ∈ E} ⊆ Ico 0 (2 * π) := fun θ hθ => hθ.1
  have h1 : volume {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt r θ y ∈ E} ≤ ENNReal.ofReal (2 * π) :=
    (measure_mono h0).trans (by rw [Real.volume_Ico]; simp)
  have h2 : (volume {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt r θ y ∈ E}).toReal ≤ 2 * π :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  unfold beta
  linarith

theorem measurable_beta {E : Set (Space k)} (hE : MeasurableSet E) :
    Measurable (fun p : ℝ × (Fin k → ℝ) => beta E p.1 p.2) := by
  have hT : MeasurableSet
      {q : (ℝ × (Fin k → ℝ)) × ℝ | q.2 ∈ Ico 0 (2 * π) ∧ pt q.1.1 q.2 q.1.2 ∈ E} :=
    (measurableSet_Ico.preimage measurable_snd).inter
      (hE.preimage (continuous_pt₃ (by fun_prop) (by fun_prop) (by fun_prop)).measurable)
  exact (measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hT).ennreal_toReal.div_const 4

/-- `β` sees the fibre only up to a null set of angles. -/
theorem beta_congr {A B : Set (Space k)} {r : ℝ} {y : Fin k → ℝ}
    (h : ∀ᵐ θ : ℝ, (pt r θ y ∈ A ↔ pt r θ y ∈ B)) : beta A r y = beta B r y := by
  have : {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt r θ y ∈ A} =ᵐ[volume]
      {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt r θ y ∈ B} := by
    filter_upwards [h] with θ hθ
    exact and_congr_right fun _ => hθ
  simp only [beta, measure_congr this]

/-- For an `n`-symmetric set, `β` is the measure of the quadrant section. -/
theorem beta_eq_volume_quadSection {E : Set (Space k)} (hE : MeasurableSet E)
    (hsymm : IsNSymm E) (r : ℝ) (y : Fin k → ℝ) :
    beta E r y = (volume (quadSection E r y)).toReal := by
  have hS : MeasurableSet {θ : ℝ | pt r θ y ∈ E} :=
    hE.preimage (continuous_pt₃ continuous_const continuous_id continuous_const).measurable
  have h4 := volume_inter_Ico_two_pi hS
    (fun θ => by
      show pt r θ y ∈ E ↔ pt r (-θ) y ∈ E
      rw [pt_neg]; exact hsymm.2.1 _)
    (fun θ => by
      show pt r θ y ∈ E ↔ pt r (π - θ) y ∈ E
      rw [pt_pi_sub]; exact hsymm.1 _)
  have hq : quadSection E r y = {θ : ℝ | pt r θ y ∈ E} ∩ Icc 0 (π / 2) :=
    Set.ext fun _ => and_comm
  rw [beta, beta_set_eq, h4, hq, ENNReal.toReal_mul]
  simp

/-! ## The rearrangement `F_μ` -/

theorem pt_mem_Fmu_iff (E : Set (Space k)) {r : ℝ} (hr : 0 < r) (θ : ℝ) (y : Fin k → ℝ) :
    pt r θ y ∈ Fmu E ↔ Real.arccos |Real.cos θ| < beta E r y := by
  have hn : ‖(pt r θ y).1‖ = r := pt_norm hr.le θ y
  have hne : (pt r θ y).1 ≠ 0 := by rw [← norm_pos_iff, hn]; exact hr
  have hq : |(pt r θ y).1.re| / ‖(pt r θ y).1‖ = |Real.cos θ| := by
    rw [hn, pt_fst_re, abs_mul, abs_of_pos hr]; field_simp
  show (pt r θ y).1 ≠ 0 ∧ Real.arccos (|(pt r θ y).1.re| / ‖(pt r θ y).1‖) <
    beta E ‖(pt r θ y).1‖ (pt r θ y).2 ↔ _
  rw [hq, hn]
  exact ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩

private lemma beta_flip {E : Set (Space k)} (hE : IsNSymm E) (j : Fin k) (r : ℝ)
    (y : Fin k → ℝ) : beta E r (flip j y) = beta E r y := by
  have : {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt r θ (flip j y) ∈ E} =
      {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt r θ y ∈ E} := by
    ext θ; exact and_congr_right fun _ => (hE.2.2 j (pt r θ y)).symm
  simp only [beta, this]

/-- `F_μ` has the same circular distribution as `E`. -/
theorem beta_Fmu (E : Set (Space k)) {r : ℝ} (hr : 0 < r) (y : Fin k → ℝ) :
    beta (Fmu E) r y = beta E r y := by
  have hπ := Real.pi_pos
  have hb0 := beta_nonneg E r y
  have hb1 := beta_le E r y
  set b := beta E r y with hb
  have hfib : {θ : ℝ | pt r θ y ∈ Fmu E} = {θ : ℝ | Real.arccos |Real.cos θ| < b} :=
    Set.ext fun θ => pt_mem_Fmu_iff E hr θ y
  have hS : MeasurableSet {θ : ℝ | Real.arccos |Real.cos θ| < b} :=
    measurableSet_lt (Real.continuous_arccos.comp Real.continuous_cos.abs).measurable
      measurable_const
  have h4 := volume_inter_Ico_two_pi hS
    (fun θ => by simp only [mem_ofPred_eq, Real.cos_neg])
    (fun θ => by simp only [mem_ofPred_eq, Real.cos_pi_sub, abs_neg])
  have hset : {θ : ℝ | Real.arccos |Real.cos θ| < b} ∩ Icc 0 (π / 2) = Ico 0 b := by
    ext θ
    simp only [mem_inter_iff, mem_Icc, mem_Ico, mem_ofPred_eq]
    constructor
    · rintro ⟨h, h0, h1⟩
      have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
      rw [abs_of_nonneg hc, Real.arccos_cos h0 (by linarith)] at h
      exact ⟨h0, h⟩
    · rintro ⟨h0, h⟩
      have h1 : θ ≤ π / 2 := by linarith
      have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
      refine ⟨?_, h0, h1⟩
      rw [abs_of_nonneg hc, Real.arccos_cos h0 (by linarith)]
      exact h
  rw [beta, beta_set_eq, hfib, h4, hset, Real.volume_Ico, sub_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hb0]
  simp


theorem measurableSet_Fmu {E : Set (Space k)} (hE : MeasurableSet E) :
    MeasurableSet (Fmu E) := by
  have hp : Measurable (fun z : Space k => (‖z.1‖, z.2)) :=
    (continuous_norm.comp continuous_fst |>.prodMk continuous_snd).measurable
  have hb' := (measurable_beta hE).comp hp
  have hb : Measurable (fun z : Space k => beta E ‖z.1‖ z.2) := hb'
  have hre : Measurable (fun z : Space k => |z.1.re|) :=
    (Complex.continuous_re.comp continuous_fst).abs.measurable
  have hn : Measurable (fun z : Space k => ‖z.1‖) :=
    (continuous_norm.comp continuous_fst).measurable
  have ha : Measurable (fun z : Space k => Real.arccos (|z.1.re| / ‖z.1‖)) :=
    Real.continuous_arccos.measurable.comp (hre.div hn)
  have h0 : MeasurableSet {z : Space k | z.1 ≠ 0} :=
    measurable_fst (measurableSet_singleton 0).compl
  have h1 : MeasurableSet {z : Space k | Real.arccos (|z.1.re| / ‖z.1‖) < beta E ‖z.1‖ z.2} :=
    measurableSet_lt ha hb
  have heq : Fmu E = {z : Space k | z.1 ≠ 0} ∩
      {z : Space k | Real.arccos (|z.1.re| / ‖z.1‖) < beta E ‖z.1‖ z.2} :=
    Set.ext fun _ => Iff.rfl
  rw [heq]
  exact h0.inter h1

theorem isNSymm_Fmu {E : Set (Space k)} (hE : IsNSymm E) : IsNSymm (Fmu E) := by
  refine ⟨fun z => ?_, fun z => ?_, fun j z => ?_⟩
  · simp [Fmu]
  · simp [Fmu]
  · simp only [Fmu, mem_ofPred_eq, beta_flip hE]

/-! ## Polar coordinates -/

private lemma polarCoord_symm_eq (q : ℝ × ℝ) (y : Fin k → ℝ) :
    ((Complex.polarCoord.symm q, y) : Space k) = pt q.1 q.2 y := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · simp [pt_fst_re, Complex.cos_ofReal_re]
  · simp [pt_fst_im, Complex.sin_ofReal_re]

/-- Polar coordinates in the plane factor, Tonelli in the other variables. -/
private lemma lintegral_polar (ν : Measure (Fin k → ℝ)) [SFinite ν] {f : Space k → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂((volume : Measure ℂ).prod ν) =
      ∫⁻ p in Ioi (0:ℝ) ×ˢ (univ : Set (Fin k → ℝ)), ENNReal.ofReal p.1 *
        (∫⁻ θ in Ioo (-π) π, f (pt p.1 θ p.2)) ∂((volume : Measure ℝ).prod ν) := by
  have hm : Measurable (fun q : (ℝ × ℝ) × (Fin k → ℝ) => f (pt q.1.1 q.1.2 q.2)) :=
    hf.comp (continuous_pt₃ (by fun_prop) (by fun_prop) (by fun_prop)).measurable
  have hm' : Measurable (fun q : (ℝ × (Fin k → ℝ)) × ℝ => f (pt q.1.1 q.2 q.1.2)) :=
    hf.comp (continuous_pt₃ (by fun_prop) (by fun_prop) (by fun_prop)).measurable
  have hm2 : Measurable (fun q : ℝ × ℝ => ∫⁻ y, f (pt q.1 q.2 y) ∂ν) :=
    hm.lintegral_prod_right'
  have hm3 : Measurable (fun p : ℝ × (Fin k → ℝ) =>
      ∫⁻ θ, f (pt p.1 θ p.2) ∂((volume : Measure ℝ).restrict (Ioo (-π) π))) :=
    hm'.lintegral_prod_right'
  have hL : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1 * ∫⁻ y, f (pt q.1 q.2 y) ∂ν) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul hm2
  have hR : Measurable (fun p : ℝ × (Fin k → ℝ) => ENNReal.ofReal p.1 *
      ∫⁻ θ, f (pt p.1 θ p.2) ∂((volume : Measure ℝ).restrict (Ioo (-π) π))) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul hm3
  rw [lintegral_prod _ hf.aemeasurable, ← Complex.lintegral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
    ← Measure.prod_restrict, Measure.restrict_univ]
  simp only [smul_eq_mul, polarCoord_symm_eq]
  rw [lintegral_prod _ hL.aemeasurable, lintegral_prod _ hR.aemeasurable]
  refine lintegral_congr fun r => ?_
  have hθy : Measurable (fun q : ℝ × (Fin k → ℝ) => ENNReal.ofReal r * f (pt r q.1 q.2)) :=
    measurable_const.mul
      (hf.comp (continuous_pt₃ continuous_const (by fun_prop) (by fun_prop)).measurable)
  calc _ = ∫⁻ θ in Ioo (-π) π, ∫⁻ y, ENNReal.ofReal r * f (pt r θ y) ∂ν := by
        refine lintegral_congr fun θ => ?_
        rw [lintegral_const_mul]
        exact hf.comp (continuous_pt₃ continuous_const continuous_const continuous_id).measurable
    _ = ∫⁻ y, (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * f (pt r θ y)) ∂ν :=
        lintegral_lintegral_swap hθy.aemeasurable
    _ = _ := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul]
        exact hf.comp (continuous_pt₃ continuous_const continuous_id continuous_const).measurable

private lemma lintegral_indicator_pt {D : Set (Space k)} (hD : MeasurableSet D) (μ : Measure ℝ)
    (r : ℝ) (y : Fin k → ℝ) :
    ∫⁻ θ, D.indicator 1 (pt r θ y) ∂μ = μ {θ : ℝ | pt r θ y ∈ D} := by
  have hS : MeasurableSet {θ : ℝ | pt r θ y ∈ D} :=
    hD.preimage (continuous_pt₃ continuous_const continuous_id continuous_const).measurable
  rw [← lintegral_indicator_one hS]
  refine lintegral_congr fun θ => ?_
  by_cases h : pt r θ y ∈ D <;> simp [h]

private lemma ae_notMem_of_periodic {S : Set ℝ}
    (hper : Function.Periodic (fun θ => θ ∈ S) (2 * π))
    (h0 : volume (S ∩ Ioo (-π) π) = 0) : ∀ᵐ θ : ℝ, θ ∉ S := by
  have h1 : volume (S ∩ Ico (-π) π) = 0 := by
    rw [← h0]; exact measure_congr (EventuallyEqSet.rfl.inter Ioo_ae_eq_Ico).symm
  have hp : (0:ℝ) < 2 * π := Real.two_pi_pos
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ n : ℤ, (fun θ => θ - n * (2 * π)) ⁻¹' (S ∩ Ico (-π) π))
    (fun θ hθ => ?_)
    (measure_iUnion_null fun n => by rw [volume_preimage_sub_const]; exact h1)
  have hθ' : θ ∈ S := not_not.1 hθ
  refine mem_iUnion.2 ⟨toIcoDiv hp (-π) θ, ?_, ?_⟩
  · exact cast (hper.sub_int_mul_eq (x := θ) (toIcoDiv hp (-π) θ)).symm hθ'
  · have h := toIcoMod_mem_Ico hp (-π) θ
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, show -π + 2 * π = π by ring] at h
    exact h

private lemma volume_Ioo_eq_Ico {S : Set ℝ} (hS : MeasurableSet S)
    (hper : Function.Periodic (fun θ => θ ∈ S) (2 * π)) :
    volume (S ∩ Ioo (-π) π) = volume (S ∩ Ico 0 (2 * π)) := by
  have hπ := Real.pi_pos
  have h1 : volume (S ∩ Ioo (-π) π) = volume (S ∩ Ico (-π) π) :=
    measure_congr (EventuallyEqSet.rfl.inter Ioo_ae_eq_Ico)
  have h2 : S ∩ Ico (-π) 0 = (fun θ => θ - (-(2 * π))) ⁻¹' (S ∩ Ico π (2 * π)) := by
    ext θ
    have hS2 : θ + 2 * π ∈ S ↔ θ ∈ S := Iff.of_eq (hper θ)
    simp only [mem_inter_iff, mem_Ico, mem_preimage, sub_neg_eq_add, hS2]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
  rw [h1, volume_inter_Ico_split hS (by linarith : -π ≤ 0) hπ.le, h2, volume_preimage_sub_const,
    volume_inter_Ico_split hS hπ.le (by linarith : π ≤ 2 * π), add_comm]

/-! ### The Gaussian measure in polar coordinates -/

private lemma measurable_gdens :
    Measurable (fun x : ℂ => ENNReal.ofReal (gaussianPDFReal 0 1 x.re * gaussianPDFReal 0 1 x.im)) :=
  ENNReal.measurable_ofReal.comp
    (((measurable_gaussianPDFReal 0 1).comp Complex.measurable_re).mul
      ((measurable_gaussianPDFReal 0 1).comp Complex.measurable_im))

private lemma gaussianPlane_eq : gaussianPlane = (volume : Measure ℂ).withDensity
    (fun x : ℂ => ENNReal.ofReal (gaussianPDFReal 0 1 x.re * gaussianPDFReal 0 1 x.im)) := by
  have hpdf : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  unfold gaussianPlane
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity hpdf hpdf]
  ext s hs
  rw [Measure.map_apply (MeasurableEquiv.measurable _) hs,
    withDensity_apply _ (hs.preimage (MeasurableEquiv.measurable _)), withDensity_apply _ hs,
    ← (Complex.volume_preserving_equiv_real_prod.symm).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.measurableEmbedding _), ← Measure.volume_eq_prod]
  refine lintegral_congr fun p => ?_
  simp [gaussianPDF, Complex.measurableEquivRealProd_symm_apply,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

private lemma gaussY_ac :
    (Measure.pi fun _ : Fin k => gaussianReal 0 1) ≪ (volume : Measure (Fin k → ℝ)) := by
  have : IsProbabilityMeasure gaussianPlane := by unfold gaussianPlane; infer_instance
  refine Measure.AbsolutelyContinuous.mk fun s _ h0 => ?_
  have h1 : (volume : Measure (Space k)) (univ ×ˢ s) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, h0, mul_zero]
  have h2 := stdGauss_absolutelyContinuous k h1
  rwa [stdGauss, Measure.prod_prod, measure_univ, one_mul] at h2

private lemma pdf_polar (r θ : ℝ) :
    gaussianPDFReal 0 1 (r * Real.cos θ) * gaussianPDFReal 0 1 (r * Real.sin θ) =
      gaussianPDFReal 0 1 r * gaussianPDFReal 0 1 0 := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  have h : -(r * Real.cos θ) ^ 2 / 2 + -(r * Real.sin θ) ^ 2 / 2 =
      -r ^ 2 / 2 + -(0:ℝ) ^ 2 / 2 := by
    linear_combination (-r ^ 2 / 2) * Real.sin_sq_add_cos_sq θ
  calc _ = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ * (Real.exp (-(r * Real.cos θ) ^ 2 / 2) *
        Real.exp (-(r * Real.sin θ) ^ 2 / 2)) := by ring
    _ = (√(2 * π))⁻¹ * (√(2 * π))⁻¹ * (Real.exp (-r ^ 2 / 2) * Real.exp (-(0:ℝ) ^ 2 / 2)) := by
        rw [← Real.exp_add, h, Real.exp_add]
    _ = _ := by ring

private lemma lintegral_gdens_fibre {A : Set (Space k)} (hA : MeasurableSet A) (r : ℝ)
    (y : Fin k → ℝ) :
    ∫⁻ θ in Ioo (-π) π, A.indicator (fun z : Space k =>
        ENNReal.ofReal (gaussianPDFReal 0 1 z.1.re * gaussianPDFReal 0 1 z.1.im)) (pt r θ y) =
      ENNReal.ofReal (gaussianPDFReal 0 1 r * gaussianPDFReal 0 1 0) *
        ENNReal.ofReal (4 * beta A r y) := by
  have hS : MeasurableSet {θ : ℝ | pt r θ y ∈ A} :=
    hA.preimage (continuous_pt₃ continuous_const continuous_id continuous_const).measurable
  rw [ofReal_four_beta, ← volume_Ioo_eq_Ico hS (periodic_pt_mem A r y),
    ← Measure.restrict_apply hS, ← lintegral_indicator_const hS]
  refine lintegral_congr fun θ => ?_
  by_cases h : pt r θ y ∈ A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show θ ∈ {θ : ℝ | pt r θ y ∈ A} from h)]
    show ENNReal.ofReal (_ * _) = ENNReal.ofReal _
    rw [pt_fst_re, pt_fst_im, pdf_polar]
  · rw [Set.indicator_of_notMem h,
      Set.indicator_of_notMem (show θ ∉ {θ : ℝ | pt r θ y ∈ A} from h)]

private lemma stdGauss_eq_lintegral {A : Set (Space k)} (hA : MeasurableSet A) :
    stdGauss k A = ∫⁻ z, A.indicator (fun z : Space k =>
        ENNReal.ofReal (gaussianPDFReal 0 1 z.1.re * gaussianPDFReal 0 1 z.1.im)) z
      ∂((volume : Measure ℂ).prod (Measure.pi fun _ : Fin k => gaussianReal 0 1)) := by
  rw [stdGauss, gaussianPlane_eq, prod_withDensity_left measurable_gdens, withDensity_apply _ hA,
    ← lintegral_indicator hA]

private lemma stdGauss_polar {A : Set (Space k)} (hA : MeasurableSet A) :
    stdGauss k A = ∫⁻ p in Ioi (0:ℝ) ×ˢ (univ : Set (Fin k → ℝ)), ENNReal.ofReal p.1 *
      (ENNReal.ofReal (gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 0) *
        ENNReal.ofReal (4 * beta A p.1 p.2))
      ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin k => gaussianReal 0 1)) := by
  have hg : Measurable (fun z : Space k =>
      ENNReal.ofReal (gaussianPDFReal 0 1 z.1.re * gaussianPDFReal 0 1 z.1.im)) :=
    measurable_gdens.comp measurable_fst
  rw [stdGauss_eq_lintegral hA, lintegral_polar _ (hg.indicator hA)]
  refine lintegral_congr fun p => ?_
  rw [lintegral_gdens_fibre hA]

/-- Two Borel sets whose circular fibres agree up to null sets of angles, for almost
every `(r, y)`, agree up to a Lebesgue null set. -/
theorem ae_eq_of_fibres {A B : Set (Space k)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ᵐ p : ℝ × (Fin k → ℝ), 0 < p.1 →
      ∀ᵐ θ : ℝ, (pt p.1 θ p.2 ∈ A ↔ pt p.1 θ p.2 ∈ B)) :
    A =ᵐ[volume] B := by
  have hDm : MeasurableSet {z : Space k | ¬(z ∈ A ↔ z ∈ B)} := (hA.iff hB).compl
  have hI1 : Measurable ({z : Space k | ¬(z ∈ A ↔ z ∈ B)}.indicator (1 : Space k → ℝ≥0∞)) :=
    measurable_one.indicator hDm
  rw [eventuallyEqSet_iff, ae_iff, ← lintegral_indicator_one hDm, Measure.volume_eq_prod,
    lintegral_polar _ hI1, ← Measure.volume_eq_prod]
  refine (lintegral_congr_ae (g := fun _ => 0) (ae_restrict_of_ae ?_)).trans lintegral_zero
  filter_upwards [h] with p hp
  rcases le_or_gt p.1 0 with h0 | h0
  · simp [ENNReal.ofReal_of_nonpos h0]
  · have : ∫⁻ θ in Ioo (-π) π, {z : Space k | ¬(z ∈ A ↔ z ∈ B)}.indicator 1 (pt p.1 θ p.2) = 0 := by
      refine (lintegral_congr_ae (g := fun _ => 0) (ae_restrict_of_ae ?_)).trans lintegral_zero
      filter_upwards [hp h0] with θ hθ
      simp [hθ]
    simp only [this, mul_zero]

/-- Conversely: if two Borel sets agree up to a Lebesgue null set, then for almost
every `(r, y)` their circular fibres agree up to a null set of angles. -/
theorem fibres_ae_eq {A B : Set (Space k)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : A =ᵐ[volume] B) :
    ∀ᵐ p : ℝ × (Fin k → ℝ), 0 < p.1 →
      ∀ᵐ θ : ℝ, (pt p.1 θ p.2 ∈ A ↔ pt p.1 θ p.2 ∈ B) := by
  have hDm : MeasurableSet {z : Space k | ¬(z ∈ A ↔ z ∈ B)} := (hA.iff hB).compl
  have hI1 : Measurable ({z : Space k | ¬(z ∈ A ↔ z ∈ B)}.indicator (1 : Space k → ℝ≥0∞)) :=
    measurable_one.indicator hDm
  rw [eventuallyEqSet_iff, ae_iff, ← lintegral_indicator_one hDm, Measure.volume_eq_prod,
    lintegral_polar _ hI1, ← Measure.volume_eq_prod] at h
  have hm' : Measurable (fun q : (ℝ × (Fin k → ℝ)) × ℝ =>
      {z : Space k | ¬(z ∈ A ↔ z ∈ B)}.indicator 1 (pt q.1.1 q.2 q.1.2)) :=
    hI1.comp (continuous_pt₃ (by fun_prop) (by fun_prop) (by fun_prop)).measurable
  have h2 : Measurable (fun p : ℝ × (Fin k → ℝ) => ∫⁻ θ in Ioo (-π) π,
      {z : Space k | ¬(z ∈ A ↔ z ∈ B)}.indicator 1 (pt p.1 θ p.2)) :=
    hm'.lintegral_prod_right'
  have hF : Measurable (fun p : ℝ × (Fin k → ℝ) => ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π,
      {z : Space k | ¬(z ∈ A ↔ z ∈ B)}.indicator 1 (pt p.1 θ p.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul h2
  have h3 := (ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)).1
    ((lintegral_eq_zero_iff hF).1 h)
  filter_upwards [h3] with p hp hp0
  have h1 : ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π,
      {z : Space k | ¬(z ∈ A ↔ z ∈ B)}.indicator 1 (pt p.1 θ p.2) = 0 := hp ⟨hp0, trivial⟩
  have hI : ∫⁻ θ in Ioo (-π) π,
      {z : Space k | ¬(z ∈ A ↔ z ∈ B)}.indicator 1 (pt p.1 θ p.2) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (ENNReal.ofReal_pos.2 hp0).ne'
    · exact h
  have hS : MeasurableSet {θ : ℝ | pt p.1 θ p.2 ∈ {z : Space k | ¬(z ∈ A ↔ z ∈ B)}} :=
    hDm.preimage (continuous_pt₃ continuous_const continuous_id continuous_const).measurable
  rw [lintegral_indicator_pt hDm, Measure.restrict_apply hS] at hI
  filter_upwards [ae_notMem_of_periodic (periodic_pt_mem _ p.1 p.2) hI] with θ hθ
  exact not_not.1 hθ

/-- Two Borel sets with the same circular distribution have the same Gaussian measure. -/
theorem stdGauss_eq_of_beta_eq {A B : Set (Space k)} (hA : MeasurableSet A)
    (hB : MeasurableSet B)
    (h : ∀ᵐ p : ℝ × (Fin k → ℝ), 0 < p.1 → beta A p.1 p.2 = beta B p.1 p.2) :
    stdGauss k A = stdGauss k B := by
  have hac : ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin k => gaussianReal 0 1)) ≪
      (volume : Measure (ℝ × (Fin k → ℝ))) := by
    rw [Measure.volume_eq_prod]
    exact Measure.AbsolutelyContinuous.prod (Measure.AbsolutelyContinuous.refl _) gaussY_ac
  rw [stdGauss_polar hA, stdGauss_polar hB]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hac.ae_le h] with p hp
  rcases le_or_gt p.1 0 with h0 | h0
  · simp [ENNReal.ofReal_of_nonpos h0]
  · rw [hp h0]

theorem stdGauss_Fmu {E : Set (Space k)} (hE : MeasurableSet E) :
    stdGauss k (Fmu E) = stdGauss k E := by
  exact stdGauss_eq_of_beta_eq (measurableSet_Fmu hE) hE
    (ae_of_all _ fun p hp => beta_Fmu E hp p.2)

/-! ## Step R0 -/

/-- R0: `F = F_μ^(1)` satisfies the standing hypotheses, it is the rearrangement up to
a null set, and the rearrangement has the perimeter of `E`. -/
theorem standing_Fset (h1 : Assumed_Theorem_1) {E : Set (Space k)} (hE : Standing E) :
    Standing (Fset E) ∧ Fset E =ᵐ[volume] Fmu E ∧
      gaussPerimeter (Fmu E) = gaussPerimeter E ∧ stdGauss k (Fset E) = stdGauss k E := by
  obtain ⟨⟨hEm, hEs, hEp, hEmin⟩, -⟩ := hE
  have hFm : MeasurableSet (Fmu E) := measurableSet_Fmu hEm
  have hae : Fset E =ᵐ[volume] Fmu E := density1_ae_eq hFm
  have hgF : stdGauss k (Fmu E) = stdGauss k E := stdGauss_Fmu hEm
  have hgFset : stdGauss k (Fset E) = stdGauss k E := by
    rw [← hgF]
    exact measure_congr (hae.filter_mono (stdGauss_absolutelyContinuous k).ae_le)
  have hle : gaussPerimeter (Fmu E) ≤ gaussPerimeter E := (h1 k E hEm hEs hEp).2.1
  have hge : gaussPerimeter E ≤ gaussPerimeter (Fmu E) := hEmin _ hFm (isNSymm_Fmu hEs) hgF
  have hper : gaussPerimeter (Fmu E) = gaussPerimeter E := le_antisymm hle hge
  have hperF : gaussPerimeter (Fset E) = gaussPerimeter E :=
    (gaussPerimeter_congr_ae hae).trans hper
  have hFsm : MeasurableSet (Fset E) := measurableSet_density1 hFm
  have hFs : IsNSymm (Fset E) := isNSymm_density1 (isNSymm_Fmu hEs)
  refine ⟨⟨⟨hFsm, hFs, by rw [hperF]; exact hEp, fun W hW hWs hWg => ?_⟩, ?_⟩, hae, hper, hgFset⟩
  · rw [hperF]; exact hEmin W hW hWs (hWg.trans hgFset)
  · exact (density1_idem hFm).symm

end DoubleArc

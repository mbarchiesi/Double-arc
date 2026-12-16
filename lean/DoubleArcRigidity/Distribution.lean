import DoubleArcRigidity.Defs2
import DoubleArcRigidity.Fibres
import DoubleArcRigidity.Local

/-!
# Step 1: `F` has the circular distribution of `E` at every `(r, y)`

Steps T0, T1a, T1b, T1c, T1 (equation (5.2) of the paper).

Route.
* T0 (`Fset_eq_of_transInv`, `rot_image_of_transInv`, `Omega_eq_empty_of_rot`). If `E`
  is invariant under the translations along `e₁` and `e₂`, then `z ∈ E ↔ (0, z.2) ∈ E`,
  every circular fibre is empty or full, `β ∈ {0, π/2}`, and
  `Fmu E = E ∖ {z | z.1.re = 0}`; the removed set is Lebesgue null, so
  `Fset E = density1 (Fmu E) = density1 E = E` (`density1_congr_ae`). If `E` is
  invariant under the rotations, `pt r θ y = rot θ (pt r 0 y)` shows that every fibre
  is empty or full.
* T1a (`circle_frontier_finite_or_subset`). `T = {θ | pt r θ y ∈ frontier E}` is closed.
  If `θ₀` is an accumulation point of `T`, take the analytic defining function `f` at
  `pt r θ₀ y` (`exists_definingFunction`); `θ ↦ f (pt r θ y)` is analytic near `θ₀`
  with zeros accumulating at `θ₀`, so it vanishes near `θ₀`
  (`AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`) and `θ₀` is interior to
  `T`. So the interior of `T` is open and closed; if it is empty, `T ∩ [0, 2π]` is a
  compact set without accumulation points, hence finite.
* T1b. `continuousAt_beta_of_finite`: for `θ` outside a finite set, `pt r θ y` is in
  one of the open sets `E`, `ext E`, so the indicator of the fibre converges
  pointwise as `(ρ, η) → (r, y)`; dominated convergence on `[0, 2π)`.
  `pt_mem_Fset_iff_of_continuousAt`: `z ↦ arccos (|z.1.re| / ‖z.1‖) - beta E ‖z.1‖ z.2`
  is continuous at `pt r θ y` with value `θ - beta E r y ≠ 0`, so a neighbourhood of
  `pt r θ y` lies in `Fmu E` or misses it; then `subset_density1_of_isOpen`,
  `disjoint_density1_of_isOpen`. `beta_Fset_of_continuousAt`:
  `beta_eq_volume_quadSection`, and the quadrant section of `Fset E` is `[0, β)` up to
  finitely many angles.
* T1c. Let the whole circle lie in `frontier E`, and `E` not be invariant under both
  translations. `fderiv_eq_zero_of_transInv`: `p + t • e ∈ frontier A` for all `t`,
  so `f (p + t • e) = 0` near `t = 0`. At every `p` on the circle and every defining
  function `f` at `p`: `fderiv ℝ f p (rotField p) = 0` (`f` vanishes along the circle).
  `radial_fderiv_sign`: at the angle `π/4` this says that `fderiv ℝ f p e₁` and
  `fderiv ℝ f p e₂` are equal. If one direction is `TransInv`, both derivatives vanish
  there, against `NormalPos`/`NormalNeg` for the other direction, so the other one is
  `TransInv` too, which is excluded; otherwise the two signs agree. At any point of the
  circle the radial derivative then has the same sign: use `e₁` if `cos θ ≠ 0` and `e₂`
  if `cos θ = 0`, after a reflection if that coordinate is negative
  (`IsDefiningFunction.comp_equiv`, `exists_cle_refl₁`, `exists_cle_refl₂`).
  `circles_near`: `IsDefiningFunction.uniform_transversal` with `X z = (σ * z.1, 0)` and
  `c q t = (exp (σ * t) * q.1, q.2)`, `σ = ±1`, and compactness of the circle: the
  neighbouring circles lie in `E` on one side and in `ext E` on the other.
  `beta_eq_zero_of_circle_subset`: only the circles in `ext E` are used. A circle inside
  the open set `ext E` has a neighbourhood of fibres with `β = 0`, which misses `Fmu E`,
  so the circle misses `Fset E` (`notMem_Fset_of_ext`). These circles tend to the given
  one and `Fset E` is open, so no point of the given circle is in `Fset E`; and none is
  in `E`, which is open and has the circle in its frontier.
* T1 (`beta_Fset`): if `E` is invariant under both translations, T0; otherwise T1a and
  then T1b or T1c. `Fset E` is Borel, `n`-symmetric and open by `standing_Fset` and the
  assumed Theorem 2.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-! ## T0: the doubly cylindrical case, and rotationally invariant sets -/

private lemma beta_of_forall_mem {E : Set (Space k)} {r : ℝ} {y : Fin k → ℝ}
    (h : ∀ θ, pt r θ y ∈ E) : beta E r y = π / 2 := by
  have : {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt r θ y ∈ E} = Ico 0 (2 * π) :=
    Set.ext fun θ => ⟨fun h' => h'.1, fun h' => ⟨h', h θ⟩⟩
  rw [beta, this, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal Real.two_pi_pos.le]
  ring

private lemma beta_of_forall_notMem {E : Set (Space k)} {r : ℝ} {y : Fin k → ℝ}
    (h : ∀ θ, pt r θ y ∉ E) : beta E r y = 0 := by
  have : {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt r θ y ∈ E} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun θ h' => h θ h'.2
  rw [beta, this, measure_empty, ENNReal.toReal_zero, zero_div]

private lemma mem_iff_of_transInv {E : Set (Space k)} (h₁ : TransInv E e₁)
    (h₂ : TransInv E e₂) (z : Space k) : z ∈ E ↔ ((0 : ℂ), z.2) ∈ E := by
  have hz : z = (((0 : ℂ), z.2) + z.1.re • e₁) + z.1.im • e₂ := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [e₁, e₂]
  have := (h₂.mem_iff (((0 : ℂ), z.2) + z.1.re • e₁) z.1.im).trans (h₁.mem_iff _ _)
  rwa [← hz] at this

private lemma volume_re_eq_zero : volume {z : Space k | z.1.re = 0} = 0 := by
  let L : Space k →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℝ))
  have hd : ∀ q ∈ (univ : Set (Space k)), fderiv ℝ L q ≠ 0 := by
    intro q _ h
    rw [L.fderiv] at h
    have := congrArg (fun φ : Space k →L[ℝ] ℝ => φ e₁) h
    simp [L, e₁] at this
  have h := volume_zero_set isOpen_univ L.contDiff.contDiffOn hd
  have hs : {z : Space k | z.1.re = 0} = {q | q ∈ (univ : Set (Space k)) ∧ L q = 0} :=
    Set.ext fun z => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  rw [hs]
  exact h

theorem Fset_eq_of_transInv {E : Set (Space k)} (hprec : E = density1 E)
    (h₁ : TransInv E e₁) (h₂ : TransInv E e₂) : Fset E = E := by
  have hF : Fmu E = E \ {z : Space k | z.1.re = 0} := by
    ext z
    simp only [Fmu, Set.mem_ofPred_eq, Set.mem_sdiff]
    by_cases hz : ((0 : ℂ), z.2) ∈ E
    · have hb : beta E ‖z.1‖ z.2 = π / 2 :=
        beta_of_forall_mem fun θ => (mem_iff_of_transInv h₁ h₂ _).2 hz
      rw [hb, Real.arccos_lt_pi_div_two]
      have hzE : z ∈ E := (mem_iff_of_transInv h₁ h₂ z).2 hz
      constructor
      · rintro ⟨-, h⟩
        refine ⟨hzE, fun h0 => ?_⟩
        rw [h0, abs_zero, zero_div] at h
        exact lt_irrefl _ h
      · rintro ⟨-, h0⟩
        have hne : z.1 ≠ 0 := fun h => h0 (by rw [h, Complex.zero_re])
        exact ⟨hne, div_pos (abs_pos.2 h0) (norm_pos_iff.2 hne)⟩
    · have hb : beta E ‖z.1‖ z.2 = 0 :=
        beta_of_forall_notMem fun θ h => hz ((mem_iff_of_transInv h₁ h₂ (pt ‖z.1‖ θ z.2)).1 h)
      rw [hb]
      have hzE : z ∉ E := fun h => hz ((mem_iff_of_transInv h₁ h₂ z).1 h)
      constructor
      · rintro ⟨-, h⟩
        exact absurd h (not_lt.2 (Real.arccos_nonneg _))
      · rintro ⟨h, -⟩
        exact absurd h hzE
  rw [Fset, hF, density1_congr_ae (sdiff_null_ae_eq_self volume_re_eq_zero), ← hprec]

private lemma rot_rot (a b : ℝ) (z : Space k) : rot a (rot b z) = rot (a + b) z := by
  refine Prod.ext ?_ rfl
  simp only [rot]
  rw [← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private lemma rot_zero (z : Space k) : rot 0 z = z := by
  refine Prod.ext ?_ rfl
  simp [rot]

theorem rot_image_of_transInv {E : Set (Space k)} (h₁ : TransInv E e₁) (h₂ : TransInv E e₂)
    (t : ℝ) : rot t '' E = E := by
  ext w
  rw [Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_iff_of_transInv h₁ h₂] at hz ⊢
    exact hz
  · intro hw
    refine ⟨rot (-t) w, ?_, ?_⟩
    · rw [mem_iff_of_transInv h₁ h₂] at hw ⊢
      exact hw
    · rw [rot_rot, add_neg_cancel, rot_zero]

private lemma rot_mem_iff {E : Set (Space k)} (hrot : ∀ t : ℝ, rot t '' E = E) (t : ℝ)
    (z : Space k) : rot t z ∈ E ↔ z ∈ E := by
  constructor
  · intro h
    have : rot (-t) (rot t z) ∈ rot (-t) '' E := Set.mem_image_of_mem _ h
    rwa [hrot, rot_rot, neg_add_cancel, rot_zero] at this
  · intro h
    have : rot t z ∈ rot t '' E := Set.mem_image_of_mem _ h
    rwa [hrot] at this

private lemma pt_eq_rot (r θ : ℝ) (y : Fin k → ℝ) : pt r θ y = rot θ (pt r 0 y) := by
  refine Prod.ext ?_ rfl
  simp only [pt, rot]
  push_cast
  simp only [zero_mul, Complex.exp_zero, mul_one]
  ring

/-- A rotationally invariant set has empty `Ω`. -/
theorem Omega_eq_empty_of_rot {E : Set (Space k)} (hrot : ∀ t : ℝ, rot t '' E = E) :
    Omega E = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
  rw [Omega, Set.mem_ofPred_eq] at hp
  obtain ⟨-, hb0, hbπ⟩ := hp
  have key : ∀ θ, pt p.1 θ p.2 ∈ E ↔ pt p.1 0 p.2 ∈ E := fun θ => by
    rw [pt_eq_rot p.1 θ, rot_mem_iff hrot]
  by_cases h : pt p.1 0 p.2 ∈ E
  · rw [beta_of_forall_mem fun θ => (key θ).2 h] at hbπ
    exact lt_irrefl _ hbπ
  · rw [beta_of_forall_notMem fun θ hθ => h ((key θ).1 hθ)] at hb0
    exact lt_irrefl _ hb0

/-! ## T1a -/

private lemma continuous_pt_θ (r : ℝ) (y : Fin k → ℝ) : Continuous (fun θ : ℝ => pt r θ y) := by
  unfold pt; fun_prop

private lemma continuous_pt_p (θ : ℝ) :
    Continuous (fun p : ℝ × (Fin k → ℝ) => pt p.1 θ p.2) := by
  unfold pt; fun_prop

private lemma pt_re' (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.re = r * Real.cos θ := by
  simp [pt, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma pt_im' (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.im = r * Real.sin θ := by
  simp [pt, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma pt_norm' {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (y : Fin k → ℝ) : ‖(pt r θ y).1‖ = r := by
  simp [pt, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

private lemma pt_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) (y : Fin k → ℝ) : pt r θ y ≠ 0 := by
  intro h
  have := pt_norm' hr.le θ y
  rw [h] at this
  simp at this
  exact hr.ne this

private lemma analyticAt_pt (r : ℝ) (y : Fin k → ℝ) (θ₀ : ℝ) :
    AnalyticAt ℝ (fun θ : ℝ => pt r θ y) θ₀ := by
  have hc : AnalyticAt ℂ (fun w : ℂ => (r : ℂ) * Complex.exp (w * Complex.I)) (θ₀ : ℂ) :=
    analyticAt_const.mul ((analyticAt_id.mul analyticAt_const).cexp')
  have h1 : AnalyticAt ℝ (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) θ₀ :=
    hc.restrictScalars.comp (Complex.ofRealCLM.analyticAt θ₀)
  exact h1.prod analyticAt_const

private lemma IsDefiningFunction.mem_frontier_iff' {A U : Set (Space k)} {f : Space k → ℝ}
    (hf : IsDefiningFunction A U f) {q : Space k} (hq : q ∈ U) :
    q ∈ frontier A ↔ f q = 0 := by
  have h := Set.ext_iff.1 hf.2.2.2.2 q
  rw [Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  exact ⟨fun h' => (h.1 ⟨h', hq⟩).2, fun h' => (h.2 ⟨hq, h'⟩).1⟩

private lemma eventually_frontier_of_accPt (h2 : Assumed_Theorem_2) {E : Set (Space k)}
    (hE : Standing E) {r : ℝ} (hr : 0 < r) (y : Fin k → ℝ) {θ₀ : ℝ}
    (hacc : ∃ᶠ θ in 𝓝[≠] θ₀, pt r θ y ∈ frontier E) :
    ∀ᶠ θ in 𝓝 θ₀, pt r θ y ∈ frontier E := by
  have hcont := continuous_pt_θ r y
  have hT : IsClosed ((fun θ : ℝ => pt r θ y) ⁻¹' frontier E) :=
    isClosed_frontier.preimage hcont
  have h0 : pt r θ₀ y ∈ frontier E := by
    have : θ₀ ∈ closure ((fun θ : ℝ => pt r θ y) ⁻¹' frontier E) :=
      mem_closure_iff_frequently.2 (hacc.filter_mono nhdsWithin_le_nhds)
    rw [hT.closure_eq, Set.mem_preimage] at this
    exact this
  obtain ⟨U, f, hpU, hf, han⟩ := exists_definingFunction h2 hE h0 (pt_ne_zero hr θ₀ y)
  have hU : ∀ᶠ θ in 𝓝 θ₀, pt r θ y ∈ U :=
    hcont.continuousAt.preimage_mem_nhds (hf.1.mem_nhds hpU)
  have hg : AnalyticAt ℝ (f ∘ fun θ => pt r θ y) θ₀ := (han _ hpU).comp_of_eq (analyticAt_pt r y θ₀) rfl
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
  · filter_upwards [h, hU] with θ hθ hθU
    exact (hf.mem_frontier_iff' hθU).2 hθ
  · exfalso
    obtain ⟨θ, hθF, hne, hθU⟩ := (hacc.and_eventually (h.and (nhdsWithin_le_nhds hU))).exists
    exact hne ((hf.mem_frontier_iff' hθU).1 hθF)

/-- T1a: a circle meets the boundary of a minimizer in finitely many points, or lies
in it. -/
theorem circle_frontier_finite_or_subset (h2 : Assumed_Theorem_2) {E : Set (Space k)}
    (hE : Standing E) {r : ℝ} (hr : 0 < r) (y : Fin k → ℝ) :
    {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ pt r θ y ∈ frontier E}.Finite ∨
      ∀ θ : ℝ, pt r θ y ∈ frontier E := by
  set T : Set ℝ := (fun θ => pt r θ y) ⁻¹' frontier E with hTdef
  have hloc : ∀ θ₀, AccPt θ₀ (𝓟 T) → θ₀ ∈ interior T := fun θ₀ h => by
    rw [mem_interior_iff_mem_nhds]
    exact eventually_frontier_of_accPt h2 hE hr y (accPt_iff_frequently_nhdsNE.1 h)
  have hcl : IsClosed (interior T) := by
    refine closure_subset_iff_isClosed.1 fun θ₀ hθ₀ => ?_
    by_cases hin : θ₀ ∈ interior T
    · exact hin
    · refine hloc θ₀ (accPt_iff_nhds.2 fun V hV => ?_)
      obtain ⟨θ₁, hθ₁V, hθ₁T⟩ := mem_closure_iff_nhds.1 hθ₀ V hV
      exact ⟨θ₁, ⟨hθ₁V, interior_subset hθ₁T⟩, fun h => hin (h ▸ hθ₁T)⟩
  rcases isClopen_iff.1 ⟨hcl, isOpen_interior⟩ with h | h
  · left
    by_contra hinf
    obtain ⟨θ₀, -, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      (fun θ hθ => hθ.1)
    have hacc' : AccPt θ₀ (𝓟 T) := hacc.mono (principal_mono.2 fun θ hθ => hθ.2)
    have := hloc θ₀ hacc'
    rw [h] at this
    exact Set.notMem_empty _ this
  · right
    intro θ
    have : θ ∈ interior T := by rw [h]; exact Set.mem_univ θ
    have h' : θ ∈ T := interior_subset this
    exact h'

/-! ## T1b: finitely many boundary points on the circle -/

theorem continuousAt_beta_of_finite {E : Set (Space k)} (hE : IsOpen E) {r : ℝ}
    (hr : 0 < r) (y : Fin k → ℝ)
    (hfin : {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ pt r θ y ∈ frontier E}.Finite) :
    ContinuousAt (fun p : ℝ × (Fin k → ℝ) => beta E p.1 p.2) (r, y) := by
  have _ := hr
  set μ : Measure ℝ := volume.restrict (Ico 0 (2 * π)) with hμ
  set F : ℝ × (Fin k → ℝ) → ℝ → ℝ := fun p θ =>
    ((fun θ => pt p.1 θ p.2) ⁻¹' E).indicator 1 θ with hFdef
  have hS : ∀ p : ℝ × (Fin k → ℝ), MeasurableSet ((fun θ => pt p.1 θ p.2) ⁻¹' E) :=
    fun p => hE.measurableSet.preimage (continuous_pt_θ p.1 p.2).measurable
  have hβ : ∀ p : ℝ × (Fin k → ℝ), beta E p.1 p.2 = (∫ θ, F p θ ∂μ) / 4 := by
    intro p
    rw [hFdef, integral_indicator_one (hS p), Measure.real, hμ,
      Measure.restrict_apply (hS p), beta]
    congr 3
    exact Set.ext fun θ => and_comm
  have hcont : ContinuousAt (fun p => ∫ θ, F p θ ∂μ) (r, y) := by
    refine continuousAt_of_dominated (bound := fun _ => 1) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun p =>
        (measurable_const.indicator (hS p)).aestronglyMeasurable
    · refine Eventually.of_forall fun p => Eventually.of_forall fun θ => ?_
      refine le_trans (norm_indicator_le_norm_self _ _) ?_
      simp
    · exact integrable_const 1
    · have hnull : volume {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ pt r θ y ∈ frontier E} = 0 :=
        hfin.measure_zero _
      rw [hμ, ae_restrict_iff' measurableSet_Ico]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with θ hθ hθI
      have hnf : pt r θ y ∉ frontier E := fun h => hθ ⟨Ico_subset_Icc_self hθI, h⟩
      have hc := (continuous_pt_p (k := k) θ).continuousAt (x := (r, y))
      by_cases hin : pt r θ y ∈ E
      · refine (continuousAt_const : ContinuousAt (fun _ : ℝ × (Fin k → ℝ) => (1 : ℝ)) (r, y)).congr ?_
        filter_upwards [hc.preimage_mem_nhds (hE.mem_nhds hin)] with p hp
        rw [hFdef]
        simp only
        rw [Set.indicator_of_mem (s := (fun θ => pt p.1 θ p.2) ⁻¹' E) hp]
        rfl
      · have hncl : pt r θ y ∉ closure E := by
          intro hcl
          apply hnf
          rw [frontier, Set.mem_sdiff, hE.interior_eq]
          exact ⟨hcl, hin⟩
        refine (continuousAt_const : ContinuousAt (fun _ : ℝ × (Fin k → ℝ) => (0 : ℝ)) (r, y)).congr ?_
        filter_upwards [hc.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hncl)]
          with p hp
        have hp' : pt p.1 θ p.2 ∉ E := fun h => hp (subset_closure h)
        rw [hFdef]
        simp only
        rw [Set.indicator_of_notMem (s := (fun θ => pt p.1 θ p.2) ⁻¹' E) hp']
  have : (fun p : ℝ × (Fin k → ℝ) => beta E p.1 p.2) = fun p => (∫ θ, F p θ ∂μ) / 4 :=
    funext hβ
  rw [this]
  exact hcont.div_const 4

theorem pt_mem_Fset_iff_of_continuousAt (E : Set (Space k)) {r : ℝ} (hr : 0 < r)
    (y : Fin k → ℝ)
    (hcont : ContinuousAt (fun p : ℝ × (Fin k → ℝ) => beta E p.1 p.2) (r, y)) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (π / 2)) (hne : θ ≠ beta E r y) :
    pt r θ y ∈ Fset E ↔ θ < beta E r y := by
  unfold Fset
  set p := pt r θ y with hp
  set φ : Space k → ℝ := fun z => Real.arccos (|z.1.re| / ‖z.1‖) - beta E ‖z.1‖ z.2 with hφ
  have hnorm : ‖p.1‖ = r := pt_norm' hr.le θ y
  have hp1 : p.1 ≠ 0 := by rw [← norm_pos_iff, hnorm]; exact hr
  have hn0 : ‖p.1‖ ≠ 0 := by rw [hnorm]; exact hr.ne'
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hφp : φ p = θ - beta E r y := by
    simp only [hφ]
    rw [hnorm, hp, pt_re', abs_of_pos (mul_pos hr hcos), mul_div_cancel_left₀ _ hr.ne',
      Real.arccos_cos hθ.1.le (by linarith [hθ.2, Real.pi_pos])]
    rfl
  have hφc : ContinuousAt φ p := by
    have h1 : ContinuousAt (fun z : Space k => ‖z.1‖) p :=
      (continuous_norm.comp continuous_fst).continuousAt
    have h2 : ContinuousAt (fun z : Space k => Real.arccos (|z.1.re| / ‖z.1‖)) p :=
      Real.continuous_arccos.continuousAt.comp
        (ContinuousAt.div (continuous_abs.comp (Complex.continuous_re.comp continuous_fst)).continuousAt
          h1 hn0)
    have h3 : ContinuousAt (fun z : Space k => beta E ‖z.1‖ z.2) p :=
      ContinuousAt.comp (g := fun q : ℝ × (Fin k → ℝ) => beta E q.1 q.2)
        (f := fun z : Space k => (‖z.1‖, z.2)) (by rw [hnorm]; exact hcont)
        (h1.prodMk continuous_snd.continuousAt)
    exact h2.sub h3
  have hne0 : ∀ᶠ z in 𝓝 p, z.1 ≠ 0 := continuous_fst.continuousAt.eventually_ne hp1
  constructor
  · intro hmem
    by_contra hlt
    have hgt : beta E r y < θ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
    have hpos : ∀ᶠ z in 𝓝 p, 0 < φ z := hφc.eventually (lt_mem_nhds (by rw [hφp]; linarith))
    obtain ⟨V, hVsub, hVo, hpV⟩ := eventually_nhds_iff.1 hpos
    have hempty : Fmu E ∩ V = ∅ := Set.eq_empty_iff_forall_notMem.2 fun z hz => by
      rw [Set.mem_inter_iff] at hz
      have h1 := hVsub z hz.2
      have h2 := hz.1
      rw [Fmu, Set.mem_ofPred_eq] at h2
      simp only [hφ] at h1
      linarith [h2.2]
    have hdisj : Disjoint (density1 (Fmu E)) V :=
      disjoint_density1_of_isOpen hVo (by rw [hempty, measure_empty])
    exact Set.disjoint_left.1 hdisj hmem hpV
  · intro hlt
    have hneg : ∀ᶠ z in 𝓝 p, φ z < 0 ∧ z.1 ≠ 0 :=
      (hφc.eventually (gt_mem_nhds (by rw [hφp]; linarith))).and hne0
    obtain ⟨V, hVsub, hVo, hpV⟩ := eventually_nhds_iff.1 hneg
    refine subset_density1_of_isOpen hVo ?_ hpV
    have hempty : V \ Fmu E = ∅ := Set.eq_empty_iff_forall_notMem.2 fun z hz => by
      rw [Set.mem_sdiff] at hz
      apply hz.2
      rw [Fmu, Set.mem_ofPred_eq]
      have h1 := hVsub z hz.1
      simp only [hφ] at h1
      exact ⟨h1.2, by linarith [h1.1]⟩
    rw [hempty, measure_empty]

theorem beta_Fset_of_continuousAt {E : Set (Space k)} (hF : MeasurableSet (Fset E))
    (hsymm : IsNSymm (Fset E)) {r : ℝ} (hr : 0 < r) (y : Fin k → ℝ)
    (hcont : ContinuousAt (fun p : ℝ × (Fin k → ℝ) => beta E p.1 p.2) (r, y)) :
    beta (Fset E) r y = beta E r y := by
  rw [beta_eq_volume_quadSection hF hsymm r y]
  have hβ0 := beta_nonneg E r y
  have hβ1 := beta_le E r y
  have hae : quadSection (Fset E) r y =ᵐ[volume] Ioo 0 (beta E r y) := by
    have hfin : ({0, π / 2, beta E r y} : Set ℝ).Finite := Set.toFinite _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero volume)] with θ hθ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hθ
    obtain ⟨h0, hπ, hβ⟩ := hθ
    rw [quadSection, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨ha, hb⟩, hmem⟩
      have hθI : θ ∈ Ioo 0 (π / 2) := ⟨lt_of_le_of_ne ha (Ne.symm h0), lt_of_le_of_ne hb hπ⟩
      exact ⟨hθI.1, (pt_mem_Fset_iff_of_continuousAt E hr y hcont hθI hβ).1 hmem⟩
    · rintro ⟨ha, hb⟩
      have hθI : θ ∈ Ioo 0 (π / 2) := ⟨ha, lt_of_lt_of_le hb hβ1⟩
      exact ⟨⟨ha.le, hθI.2.le⟩, (pt_mem_Fset_iff_of_continuousAt E hr y hcont hθI hβ).2 hb⟩
  rw [measure_congr hae, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hβ0]

/-! ## T1c: the circle lies in the boundary -/

private lemma fderiv_eq_zero_of_curve {A U : Set (Space k)} {f : Space k → ℝ}
    (hf : IsDefiningFunction A U f) {p : Space k} (hpU : p ∈ U) {γ : ℝ → Space k} {t₀ : ℝ}
    {v : Space k} (hγ0 : γ t₀ = p) (hγ : HasDerivAt γ v t₀)
    (hfr : ∀ᶠ t in 𝓝 t₀, γ t ∈ frontier A) : fderiv ℝ f p v = 0 := by
  have hfd : HasFDerivAt f (fderiv ℝ f p) (γ t₀) := by
    rw [hγ0]
    exact ((hf.2.1.contDiffAt (hf.1.mem_nhds hpU)).differentiableAt one_ne_zero).hasFDerivAt
  have hφ : HasDerivAt (f ∘ γ) (fderiv ℝ f p v) t₀ := hfd.comp_hasDerivAt t₀ hγ
  have hU : ∀ᶠ t in 𝓝 t₀, γ t ∈ U :=
    hγ.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hf.1.mem_nhds hpU)
  have h0 : f ∘ γ =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
    filter_upwards [hfr, hU] with t h1 h2
    exact (hf.mem_frontier_iff' h2).1 h1
  have hz : HasDerivAt (f ∘ γ) 0 t₀ := (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq h0
  exact hφ.unique hz

/-- Along a direction of translation invariance the derivative of a defining function
vanishes at boundary points. -/
theorem fderiv_eq_zero_of_transInv {A U : Set (Space k)} {f : Space k → ℝ} {e : Space k}
    (h : TransInv A e) (hf : IsDefiningFunction A U f) {p : Space k} (hp : p ∈ frontier A)
    (hpU : p ∈ U) : fderiv ℝ f p e = 0 := by
  have hfr : ∀ t : ℝ, p + t • e ∈ frontier A := fun t => by
    have h1 := (Homeomorph.addRight (t • e)).image_frontier A
    have h2 : ⇑(Homeomorph.addRight (t • e)) '' A = A := h t
    rw [h2] at h1
    rw [← h1]
    exact ⟨p, hp, rfl⟩
  have hγ : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  exact fderiv_eq_zero_of_curve hf hpU (by simp) hγ (Eventually.of_forall hfr)

private lemma hasDerivAt_pt_θ (r θ : ℝ) (y : Fin k → ℝ) :
    HasDerivAt (fun t : ℝ => pt r t y) (rotField (pt r θ y)) θ := by
  have h1 : HasDerivAt (fun w : ℂ => (r : ℂ) * Complex.exp (w * Complex.I))
      ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * (1 * Complex.I))) (θ : ℂ) :=
    (((hasDerivAt_id (θ : ℂ)).mul_const Complex.I).cexp).const_mul (r : ℂ)
  have h2 := h1.comp_ofReal
  have h3 := h2.prodMk (hasDerivAt_const θ y)
  convert h3 using 1
  · rfl
  refine Prod.ext ?_ rfl
  show Complex.I * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
    (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * (1 * Complex.I))
  ring

private lemma fderiv_rotField_eq_zero {E : Set (Space k)} {r : ℝ} {y : Fin k → ℝ}
    (hC : ∀ θ : ℝ, pt r θ y ∈ frontier E) (θ : ℝ) {U : Set (Space k)} {f : Space k → ℝ}
    (hpU : pt r θ y ∈ U) (hf : IsDefiningFunction E U f) :
    fderiv ℝ f (pt r θ y) (rotField (pt r θ y)) = 0 :=
  fderiv_eq_zero_of_curve hf hpU rfl (hasDerivAt_pt_θ r θ y) (Eventually.of_forall hC)

private lemma rotField_pt_eq (r θ : ℝ) (y : Fin k → ℝ) :
    rotField (pt r θ y) = (-(r * Real.sin θ)) • e₁ + (r * Real.cos θ) • e₂ := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp only [rotField, e₁, e₂, Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.smul_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.one_re, smul_eq_mul, pt_im', pt_re']
    ring
  · simp only [rotField, e₁, e₂, Prod.fst_add, Prod.smul_fst, Complex.add_im, Complex.smul_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_im, smul_eq_mul, pt_im', pt_re']
    ring
  · simp [rotField, e₁, e₂]

private lemma radial_pt_eq (r θ : ℝ) (y : Fin k → ℝ) :
    (((pt r θ y).1, 0) : Space k) = (r * Real.cos θ) • e₁ + (r * Real.sin θ) • e₂ := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp only [e₁, e₂, Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.smul_re,
      Complex.I_re, Complex.one_re, smul_eq_mul, pt_re']
    ring
  · simp only [e₁, e₂, Prod.fst_add, Prod.smul_fst, Complex.add_im, Complex.smul_im,
      Complex.I_im, Complex.one_im, smul_eq_mul, pt_im']
    ring
  · simp [e₁, e₂]

private lemma sign_of_normal {E : Set (Space k)} {e : Space k} {c : Space k → ℝ} {σ : ℝ}
    (hN : ∀ q ∈ frontier E, 0 < c q → ∃ (U : Set (Space k)) (f : Space k → ℝ),
      q ∈ U ∧ IsDefiningFunction E U f ∧ 0 < σ * fderiv ℝ f q e) :
    ∀ q ∈ frontier E, 0 < c q → ∀ (U : Set (Space k)) (f : Space k → ℝ), q ∈ U →
      IsDefiningFunction E U f → 0 < σ * fderiv ℝ f q e := by
  intro q hq hc U f hqU hf
  obtain ⟨V, g, hqV, hg, hpos⟩ := hN q hq hc
  obtain ⟨c', hc', hfg⟩ := hg.fderiv_eq_smul hf hq hqV hqU
  rw [hfg, smul_apply, smul_eq_mul, show σ * (c' * fderiv ℝ g q e) = c' * (σ * fderiv ℝ g q e)
    by ring]
  exact mul_pos hc' hpos

private lemma image_eq_of_refl {A : Set (Space k)} {S : Space k → Space k} (L : Space k ≃L[ℝ] Space k)
    (hL : ∀ z, L z = S z) (hS : ∀ z, S (S z) = z) (hA : ∀ z, z ∈ A ↔ S z ∈ A) : L '' A = A := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hL]
    exact (hA w).1 hw
  · intro hz
    exact ⟨S z, (hA z).1 hz, by rw [hL, hS]⟩

/-- Transport of a defining function by a linear symmetry of `A`. -/
private lemma exists_def_of_symm {A U : Set (Space k)} {f : Space k → ℝ}
    (hf : IsDefiningFunction A U f) {p : Space k} (hp : p ∈ frontier A) (hpU : p ∈ U)
    (L : Space k ≃L[ℝ] Space k) (hLA : L '' A = A) :
    ∃ (U' : Set (Space k)) (g : Space k → ℝ), L p ∈ U' ∧ IsDefiningFunction A U' g ∧
      L p ∈ frontier A ∧ ∀ v, fderiv ℝ g (L p) (L v) = fderiv ℝ f p v := by
  have hg := hf.comp_equiv L
  rw [hLA] at hg
  have hLpU : L p ∈ L '' U := ⟨p, hpU, rfl⟩
  refine ⟨L '' U, f ∘ L.symm, hLpU, hg, ?_, fun v => fderiv_comp_equiv hf.1 hf.2.1 L hpU v⟩
  rw [hg.mem_frontier_iff' hLpU]
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact (hf.mem_frontier_iff' hpU).1 hp

private lemma radial_sign_aux {E : Set (Space k)} (hsymm : IsNSymm E) {σ r : ℝ} (hr : 0 < r)
    {y : Fin k → ℝ} (hC : ∀ θ : ℝ, pt r θ y ∈ frontier E)
    (hS₁ : ∀ q ∈ frontier E, 0 < (fun z : Space k => z.1.re) q →
      ∀ (U : Set (Space k)) (f : Space k → ℝ), q ∈ U →
      IsDefiningFunction E U f → 0 < σ * fderiv ℝ f q e₁)
    (hS₂ : ∀ q ∈ frontier E, 0 < (fun z : Space k => z.1.im) q →
      ∀ (U : Set (Space k)) (f : Space k → ℝ), q ∈ U →
      IsDefiningFunction E U f → 0 < σ * fderiv ℝ f q e₂)
    (θ : ℝ) {U : Set (Space k)} {f : Space k → ℝ} (hpU : pt r θ y ∈ U)
    (hf : IsDefiningFunction E U f) :
    0 < σ * fderiv ℝ f (pt r θ y) ((pt r θ y).1, 0) := by
  set p := pt r θ y with hp
  have hrot := fderiv_rotField_eq_zero hC θ hpU hf
  rw [rotField_pt_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hrot
  rw [radial_pt_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  set a := fderiv ℝ f p e₁ with ha
  set b := fderiv ℝ f p e₂ with hb
  set c := Real.cos θ with hc
  set s := Real.sin θ with hs
  set R := r * c * a + r * s * b with hR
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hRc : R * c = r * a := by linear_combination s * hrot + (r * a) * hsc
  have hRs : R * s = r * b := by linear_combination (-c) * hrot + (r * b) * hsc
  have hfr : p ∈ frontier E := hC θ
  rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
  · -- reflect in `x₁ = 0`
    obtain ⟨L, hL⟩ := exists_cle_refl₁ (k := k)
    have hLA : L '' E = E := image_eq_of_refl L hL
      (fun z => Prod.ext (by simp [refl₁]) rfl) hsymm.1
    obtain ⟨U', g, hU', hg, hgfr, hgd⟩ := exists_def_of_symm hf hfr hpU L hLA
    have hLe : L e₁ = -e₁ := by rw [hL]; simp [refl₁, e₁]
    have h1 := hgd e₁
    rw [hLe, map_neg] at h1
    have hre : 0 < (L p).1.re := by
      rw [hL]; simp only [refl₁, Complex.neg_re, Complex.conj_re]
      rw [hp, pt_re']; nlinarith
    have h2 := hS₁ (L p) hgfr hre U' g hU' hg
    rw [← ha] at h1
    have h3 : σ * a = -(σ * fderiv ℝ g (L p) e₁) := by rw [← h1]; ring
    have e1 : σ * R * c = r * (σ * a) := by rw [mul_assoc, hRc]; ring
    have e2 : r * (σ * a) < 0 := mul_neg_of_pos_of_neg hr (by linarith)
    by_contra hneg
    nlinarith
  · have hs2 : s ^ 2 = 1 := by rw [hc0] at hsc; linarith
    rcases lt_trichotomy s 0 with hs0 | hs0 | hs0
    · obtain ⟨L, hL⟩ := exists_cle_refl₂ (k := k)
      have hLA : L '' E = E := image_eq_of_refl L hL
        (fun z => Prod.ext (by simp [refl₂]) rfl) hsymm.2.1
      obtain ⟨U', g, hU', hg, hgfr, hgd⟩ := exists_def_of_symm hf hfr hpU L hLA
      have hLe : L e₂ = -e₂ := by rw [hL]; simp [refl₂, e₂]
      have h1 := hgd e₂
      rw [hLe, map_neg] at h1
      have him : 0 < (L p).1.im := by
        rw [hL]; simp only [refl₂, Complex.conj_im]
        rw [hp, pt_im']; nlinarith
      have h2 := hS₂ (L p) hgfr him U' g hU' hg
      rw [← hb] at h1
      have h3 : σ * b = -(σ * fderiv ℝ g (L p) e₂) := by rw [← h1]; ring
      have e1 : σ * R * s = r * (σ * b) := by rw [mul_assoc, hRs]; ring
      have e2 : r * (σ * b) < 0 := mul_neg_of_pos_of_neg hr (by linarith)
      by_contra hneg
      nlinarith
    · rw [hs0] at hs2; norm_num at hs2
    · have him : 0 < p.1.im := by rw [hp, pt_im']; exact mul_pos hr hs0
      have h2 := hS₂ p hfr him U f hpU hf
      have e1 : σ * R * s = r * (σ * b) := by rw [mul_assoc, hRs]; ring
      have e2 : 0 < r * (σ * b) := mul_pos hr h2
      by_contra hneg
      nlinarith
  · have hre : 0 < p.1.re := by rw [hp, pt_re']; exact mul_pos hr hc0
    have h2 := hS₁ p hfr hre U f hpU hf
    have e1 : σ * R * c = r * (σ * a) := by rw [mul_assoc, hRc]; ring
    have e2 : 0 < r * (σ * a) := mul_pos hr h2
    by_contra hneg
    nlinarith

/-- If a circle lies in the boundary and `E` is not doubly cylindrical, the radial
derivative of the defining functions has one strict sign along the circle. -/
theorem radial_fderiv_sign (h2 : Assumed_Theorem_2) {E : Set (Space k)} (hE : Standing E)
    (h₁ : SignCases E e₁ (fun z => z.1.re)) (h₂ : SignCases E e₂ (fun z => z.1.im))
    (hD : ¬(TransInv E e₁ ∧ TransInv E e₂)) {r : ℝ} (hr : 0 < r) (y : Fin k → ℝ)
    (hC : ∀ θ : ℝ, pt r θ y ∈ frontier E) :
    (∀ (θ : ℝ) (U : Set (Space k)) (f : Space k → ℝ), pt r θ y ∈ U →
        IsDefiningFunction E U f → 0 < fderiv ℝ f (pt r θ y) ((pt r θ y).1, 0)) ∨
    (∀ (θ : ℝ) (U : Set (Space k)) (f : Space k → ℝ), pt r θ y ∈ U →
        IsDefiningFunction E U f → fderiv ℝ f (pt r θ y) ((pt r θ y).1, 0) < 0) := by
  have hsymm : IsNSymm E := hE.isMin.2.1
  set θ₀ : ℝ := π / 4 with hθ₀
  have hc0 : Real.cos θ₀ = √2 / 2 := Real.cos_pi_div_four
  have hs0 : Real.sin θ₀ = √2 / 2 := Real.sin_pi_div_four
  have hsq : 0 < √2 / 2 := by positivity
  set p₀ := pt r θ₀ y with hp₀
  obtain ⟨U₀, f₀, hpU₀, hf₀, -⟩ :=
    exists_definingFunction h2 hE (hC θ₀) (pt_ne_zero hr θ₀ y)
  have hrot := fderiv_rotField_eq_zero hC θ₀ hpU₀ hf₀
  rw [rotField_pt_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hc0, hs0] at hrot
  have hab : fderiv ℝ f₀ p₀ e₁ = fderiv ℝ f₀ p₀ e₂ := by
    have : (r * (√2 / 2)) * (fderiv ℝ f₀ p₀ e₂ - fderiv ℝ f₀ p₀ e₁) = 0 := by
      linear_combination hrot
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_pos hr hsq).ne'
    · linarith
  have hre0 : 0 < p₀.1.re := by rw [hp₀, pt_re', hc0]; exact mul_pos hr hsq
  have him0 : 0 < p₀.1.im := by rw [hp₀, pt_im', hs0]; exact mul_pos hr hsq
  -- the three alternatives at `p₀`
  have hA : ∀ {e : Space k} {c : Space k → ℝ}, SignCases E e c → 0 < c p₀ →
      (TransInv E e ∧ fderiv ℝ f₀ p₀ e = 0) ∨
      (NormalPos E e c ∧ 0 < fderiv ℝ f₀ p₀ e) ∨ (NormalNeg E e c ∧ fderiv ℝ f₀ p₀ e < 0) := by
    intro e c h hc
    rcases h with h | h | h
    · exact Or.inl ⟨h, fderiv_eq_zero_of_transInv h hf₀ (hC θ₀) hpU₀⟩
    · refine Or.inr (Or.inl ⟨h, ?_⟩)
      have := sign_of_normal (σ := 1) (fun q hq hcq => by
        obtain ⟨U, f, h1, h2, h3⟩ := h q hq hcq
        exact ⟨U, f, h1, h2, by rwa [one_mul]⟩) p₀ (hC θ₀) hc U₀ f₀ hpU₀ hf₀
      rwa [one_mul] at this
    · refine Or.inr (Or.inr ⟨h, ?_⟩)
      have := sign_of_normal (σ := -1) (fun q hq hcq => by
        obtain ⟨U, f, h1, h2, h3⟩ := h q hq hcq
        exact ⟨U, f, h1, h2, by linarith⟩) p₀ (hC θ₀) hc U₀ f₀ hpU₀ hf₀
      linarith
  have hP : ∀ {e : Space k} {c : Space k → ℝ}, NormalPos E e c →
      ∀ q ∈ frontier E, 0 < c q → ∀ (U : Set (Space k)) (f : Space k → ℝ), q ∈ U →
        IsDefiningFunction E U f → 0 < 1 * fderiv ℝ f q e := fun h =>
    sign_of_normal (σ := 1) (fun q hq hcq => by
      obtain ⟨U, f, h1, h2, h3⟩ := h q hq hcq
      exact ⟨U, f, h1, h2, by rwa [one_mul]⟩)
  have hN : ∀ {e : Space k} {c : Space k → ℝ}, NormalNeg E e c →
      ∀ q ∈ frontier E, 0 < c q → ∀ (U : Set (Space k)) (f : Space k → ℝ), q ∈ U →
        IsDefiningFunction E U f → 0 < -1 * fderiv ℝ f q e := fun h =>
    sign_of_normal (σ := -1) (fun q hq hcq => by
      obtain ⟨U, f, h1, h2, h3⟩ := h q hq hcq
      exact ⟨U, f, h1, h2, by linarith⟩)
  rcases hA h₁ hre0 with ⟨ht₁, ha⟩ | ⟨hp₁, ha⟩ | ⟨hn₁, ha⟩ <;>
    rcases hA h₂ him0 with ⟨ht₂, hb⟩ | ⟨hp₂, hb⟩ | ⟨hn₂, hb⟩
  · exact absurd ⟨ht₁, ht₂⟩ hD
  all_goals try (exfalso; linarith)
  · left
    intro θ U f hpU hf
    have := radial_sign_aux hsymm hr hC (hP hp₁) (hP hp₂) θ hpU hf
    rwa [one_mul] at this
  · right
    intro θ U f hpU hf
    have := radial_sign_aux hsymm hr hC (hN hn₁) (hN hn₂) θ hpU hf
    linarith

private lemma pt_periodic (θ : ℝ) :
    ∃ θ' ∈ Icc 0 (2 * π), ∀ (ρ : ℝ) (y : Fin k → ℝ), pt ρ θ y = pt ρ θ' y := by
  have hper : Function.Periodic (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) (2 * π) := by
    intro x
    have := Complex.exp_mul_I_periodic (x : ℂ)
    simp only at this ⊢
    push_cast
    exact this
  obtain ⟨θ', hθ', heq⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  refine ⟨θ', Ico_subset_Icc_self hθ', fun ρ y => ?_⟩
  simp only [pt]
  rw [heq]

private lemma circles_near_aux (h2 : Assumed_Theorem_2) {E : Set (Space k)} (hE : Standing E)
    {σ r : ℝ} (hr : 0 < r) {y : Fin k → ℝ} (hC : ∀ θ : ℝ, pt r θ y ∈ frontier E)
    (hpos : ∀ (θ : ℝ) (U : Set (Space k)) (f : Space k → ℝ), pt r θ y ∈ U →
      IsDefiningFunction E U f → 0 < σ * fderiv ℝ f (pt r θ y) ((pt r θ y).1, 0)) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, ∀ θ : ℝ,
      pt (r * Real.exp (σ * t)) θ y ∈ ext E ∧ pt (r * Real.exp (σ * -t)) θ y ∈ E := by
  set X : Space k → Space k := fun z => ((σ : ℂ) * z.1, 0) with hX
  set c : Space k → ℝ → Space k := fun q t => ((Real.exp (σ * t) : ℂ) * q.1, q.2) with hc
  have hXc : Continuous X := by fun_prop
  have hc0 : ∀ q, c q 0 = q := fun q => Prod.ext (by simp [hc]) rfl
  have hcd : ∀ q t, HasDerivAt (c q) (X (c q t)) t := by
    intro q t
    have h1 := (((hasDerivAt_id t).const_mul σ).exp.ofReal_comp).mul_const q.1
    have h3 := h1.prodMk (hasDerivAt_const t q.2)
    convert h3 using 1
    · rfl
    refine Prod.ext ?_ rfl
    simp only [hX, hc, id]
    push_cast
    ring
  have hccont : Continuous (fun qt : Space k × ℝ => c qt.1 qt.2) := by
    simp only [hc]; fun_prop
  have hcpt : ∀ θ t, c (pt r θ y) t = pt (r * Real.exp (σ * t)) θ y := by
    intro θ t
    refine Prod.ext ?_ rfl
    simp only [hc, pt]
    push_cast
    ring
  have hloc : ∀ θ ∈ Icc 0 (2 * π), ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), θ),
      (fun (t θ' : ℝ) => 0 < t → pt (r * Real.exp (σ * t)) θ' y ∈ ext E ∧
        pt (r * Real.exp (σ * -t)) θ' y ∈ E) z.1 z.2 := by
    intro θ _
    obtain ⟨U, f, hpU, hf, -⟩ := exists_definingFunction h2 hE (hC θ) (pt_ne_zero hr θ y)
    have hv : 0 < fderiv ℝ f (pt r θ y) (X (pt r θ y)) := by
      have : X (pt r θ y) = σ • (((pt r θ y).1, 0) : Space k) :=
        Prod.ext (by simp [hX, Complex.real_smul]) (by simp [hX])
      rw [this, map_smul, smul_eq_mul]
      exact hpos θ U f hpU hf
    obtain ⟨V, hV, t₀, ht₀, hVt⟩ := hf.uniform_transversal (hC θ) hpU hXc hc0 hcd hccont hv
    have h1 : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), θ), z.1 < t₀ :=
      (continuous_fst.tendsto ((0 : ℝ), θ)).eventually (gt_mem_nhds ht₀)
    have h2' : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), θ), pt r z.2 y ∈ V :=
      ((continuous_pt_θ r y).comp continuous_snd).continuousAt.preimage_mem_nhds hV
    filter_upwards [h1, h2'] with z hz1 hz2 hzpos
    have := hVt (pt r z.2 y) ⟨hC z.2, hz2⟩ z.1 ⟨hzpos, hz1⟩
    rw [hcpt, hcpt] at this
    exact this
  have hev := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun (t θ' : ℝ) => 0 < t → pt (r * Real.exp (σ * t)) θ' y ∈ ext E ∧
        pt (r * Real.exp (σ * -t)) θ' y ∈ E) hloc
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun t ht θ => ?_⟩
  obtain ⟨θ', hθ', hθeq⟩ := pt_periodic (k := k) θ
  rw [hθeq, hθeq]
  refine hεP ?_ θ' hθ' ht.1
  rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
  exact ht.2

/-- The neighbouring circles on one side lie in `E`, on the other side in the
exterior. -/
theorem circles_near (h2 : Assumed_Theorem_2) {E : Set (Space k)} (hE : Standing E)
    (h₁ : SignCases E e₁ (fun z => z.1.re)) (h₂ : SignCases E e₂ (fun z => z.1.im))
    (hD : ¬(TransInv E e₁ ∧ TransInv E e₂)) {r : ℝ} (hr : 0 < r) (y : Fin k → ℝ)
    (hC : ∀ θ : ℝ, pt r θ y ∈ frontier E) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      ((∀ t ∈ Ioo 0 t₀, ∀ θ : ℝ,
          pt (r * Real.exp (-t)) θ y ∈ E ∧ pt (r * Real.exp t) θ y ∈ ext E) ∨
       (∀ t ∈ Ioo 0 t₀, ∀ θ : ℝ,
          pt (r * Real.exp t) θ y ∈ E ∧ pt (r * Real.exp (-t)) θ y ∈ ext E)) := by
  rcases radial_fderiv_sign h2 hE h₁ h₂ hD hr y hC with hpos | hneg
  · obtain ⟨t₀, ht₀, h⟩ := circles_near_aux h2 hE (σ := 1) hr hC
      (fun θ U f hpU hf => by rw [one_mul]; exact hpos θ U f hpU hf)
    refine ⟨t₀, ht₀, Or.inl fun t ht θ => ?_⟩
    have := h t ht θ
    simp only [one_mul] at this
    exact ⟨this.2, this.1⟩
  · obtain ⟨t₀, ht₀, h⟩ := circles_near_aux h2 hE (σ := -1) hr hC
      (fun θ U f hpU hf => by have := hneg θ U f hpU hf; linarith)
    refine ⟨t₀, ht₀, Or.inr fun t ht θ => ?_⟩
    have := h t ht θ
    simp only [neg_one_mul, neg_neg] at this
    exact ⟨this.2, this.1⟩

private lemma notMem_Fset_of_ext {E : Set (Space k)} {ρ : ℝ} (hρ : 0 < ρ) {y : Fin k → ℝ}
    (h : ∀ θ, pt ρ θ y ∈ ext E) (θ : ℝ) : pt ρ θ y ∉ Fset E := by
  have hopen : IsOpen (ext E) := isClosed_closure.isOpen_compl
  have hc : Continuous (fun z : (ℝ × (Fin k → ℝ)) × ℝ => pt z.1.1 z.2 z.1.2) := by
    unfold pt; fun_prop
  have hloc : ∀ θ ∈ Icc 0 (2 * π), ∀ᶠ z : (ℝ × (Fin k → ℝ)) × ℝ in 𝓝 ((ρ, y), θ),
      (fun (x : ℝ × (Fin k → ℝ)) (θ' : ℝ) => pt x.1 θ' x.2 ∈ ext E) z.1 z.2 :=
    fun θ _ => hc.continuousAt.preimage_mem_nhds (hopen.mem_nhds (h θ))
  have hev := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (ρ, y))
    (P := fun (x : ℝ × (Fin k → ℝ)) (θ' : ℝ) => pt x.1 θ' x.2 ∈ ext E) hloc
  obtain ⟨N, hNsub, hNo, hN⟩ := eventually_nhds_iff.1 hev
  have hb : ∀ x ∈ N, beta E x.1 x.2 = 0 := fun x hx => beta_of_forall_notMem fun θ' hθ' => by
    obtain ⟨θ'', h'', heq⟩ := pt_periodic (k := k) θ'
    rw [heq] at hθ'
    exact hNsub x hx θ'' h'' (subset_closure hθ')
  set W : Set (Space k) := (fun z : Space k => ((‖z.1‖, z.2) : ℝ × (Fin k → ℝ))) ⁻¹' N with hW
  have hWo : IsOpen W := hNo.preimage (by fun_prop)
  have hpW : pt ρ θ y ∈ W := by
    rw [hW, Set.mem_preimage, pt_norm' hρ.le]
    exact hN
  have hempty : Fmu E ∩ W = ∅ := Set.eq_empty_iff_forall_notMem.2 fun z hz => by
    rw [Set.mem_inter_iff] at hz
    obtain ⟨h1, h2⟩ := hz
    rw [Fmu, Set.mem_ofPred_eq] at h1
    rw [hW, Set.mem_preimage] at h2
    have := hb _ h2
    simp only at this
    rw [this] at h1
    linarith [Real.arccos_nonneg (|z.1.re| / ‖z.1‖), h1.2]
  have hdisj : Disjoint (density1 (Fmu E)) W :=
    disjoint_density1_of_isOpen hWo (by rw [hempty, measure_empty])
  exact fun hmem => Set.disjoint_left.1 hdisj hmem hpW

/-- T1c: if the circle lies in the boundary of `E` and `E` is not doubly cylindrical,
both `E` and `F` have empty fibre on it. -/
theorem beta_eq_zero_of_circle_subset (h2 : Assumed_Theorem_2) {E : Set (Space k)}
    (hE : Standing E) (hF : IsOpen (Fset E)) (h₁ : SignCases E e₁ (fun z => z.1.re))
    (h₂ : SignCases E e₂ (fun z => z.1.im)) (hD : ¬(TransInv E e₁ ∧ TransInv E e₂)) {r : ℝ}
    (hr : 0 < r) (y : Fin k → ℝ) (hC : ∀ θ : ℝ, pt r θ y ∈ frontier E) :
    beta (Fset E) r y = 0 ∧ beta E r y = 0 := by
  have hEo : IsOpen E := (h2 k E hE.isMin hE.precise).1
  have hnot : ∀ θ, pt r θ y ∉ E := fun θ h => by
    have := hC θ
    rw [frontier, Set.mem_sdiff, hEo.interior_eq] at this
    exact this.2 h
  refine ⟨?_, beta_of_forall_notMem hnot⟩
  obtain ⟨t₀, ht₀, hcases⟩ := circles_near h2 hE h₁ h₂ hD hr y hC
  have hext : ∃ s : ℝ, ∀ t ∈ Ioo 0 t₀, ∀ θ, pt (r * Real.exp (s * t)) θ y ∈ ext E := by
    rcases hcases with h | h
    · exact ⟨1, fun t ht θ => by rw [one_mul]; exact (h t ht θ).2⟩
    · exact ⟨-1, fun t ht θ => by rw [neg_one_mul]; exact (h t ht θ).2⟩
  obtain ⟨s, hs⟩ := hext
  refine beta_of_forall_notMem fun θ hθ => ?_
  have hcont : Continuous (fun t : ℝ => pt (r * Real.exp (s * t)) θ y) := by
    unfold pt; fun_prop
  have hlim : Tendsto (fun t : ℝ => pt (r * Real.exp (s * t)) θ y) (𝓝[>] 0)
      (𝓝 (pt r θ y)) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), pt (r * Real.exp (s * t)) θ y ∈ Fset E :=
    hlim.eventually (hF.mem_nhds hθ)
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 t₀ := Ioo_mem_nhdsGT ht₀
  obtain ⟨t, ht1, ht2⟩ := (hev.and hI).exists
  exact notMem_Fset_of_ext (mul_pos hr (Real.exp_pos _)) (hs t ht2) θ ht1

/-! ## T1 -/

/-- T1, equation (5.2): `F` has the circular distribution of `E` at every `(r, y)`. -/
theorem beta_Fset (h1 : Assumed_Theorem_1) (h2 : Assumed_Theorem_2) (h8 : Assumed_Lemma_8)
    {E : Set (Space k)} (hE : Standing E) {r : ℝ} (hr : 0 < r) (y : Fin k → ℝ) :
    beta (Fset E) r y = beta E r y := by
  by_cases hT : TransInv E e₁ ∧ TransInv E e₂
  · rw [Fset_eq_of_transInv hE.precise hT.1 hT.2]
  · obtain ⟨hst, -, -, -⟩ := standing_Fset h1 hE
    obtain ⟨h₁, h₂⟩ := lemma8_cases h8 hE
    have hEo : IsOpen E := (h2 k E hE.isMin hE.precise).1
    rcases circle_frontier_finite_or_subset h2 hE hr y with hfin | hsub
    · exact beta_Fset_of_continuousAt hst.isMin.1 hst.isMin.2.1 hr y
        (continuousAt_beta_of_finite hEo hr y hfin)
    · have hFo : IsOpen (Fset E) := (h2 k (Fset E) hst.isMin hst.precise).1
      obtain ⟨h1', h2'⟩ := beta_eq_zero_of_circle_subset h2 hE hFo h₁ h₂ hT hr y hsub
      rw [h1', h2']

/-- `Ω_μ` is the same set whether computed from `E` or from `F`. -/
theorem Omega_Fset (h1 : Assumed_Theorem_1) (h2 : Assumed_Theorem_2) (h8 : Assumed_Lemma_8)
    {E : Set (Space k)} (hE : Standing E) : Omega (Fset E) = Omega E := by
  ext p
  simp only [Omega, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, h⟩
    rw [beta_Fset h1 h2 h8 hE hp] at h
    exact ⟨hp, h⟩
  · rintro ⟨hp, h⟩
    rw [← beta_Fset h1 h2 h8 hE hp] at h
    exact ⟨hp, h⟩

end DoubleArc

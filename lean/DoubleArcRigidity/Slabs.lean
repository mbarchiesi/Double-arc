import DoubleArcRigidity.Defs2
import DoubleArcRigidity.Distribution

/-!
# The slab cases

Step T2: the conclusions of Theorem 3 for the slabs and their exteriors,
which are the exceptional sets of the assumed Proposition 6. Everything here is an
explicit computation; no minimality is used.

Route.
* `Omega_slab_re_lt`. The set is `n`-symmetric, so `β` is the measure of its quadrant
  section (`beta_eq_volume_quadSection`), which is `{θ ∈ [0, π/2] | r cos θ < a}`. For
  `0 < r ≤ a` it contains `(0, π/2)`, so `β = π/2`. For `r > a` it is
  `(arccos (a / r), π/2]`, so `0 < β < π/2`. The other three are the same with `sin` in
  place of `cos`, or with the complementary inequality (then the fibre is empty for
  `r ≤ a`).
* `alternativeII_slab_re_lt`. The frontier of `{|z.1.re| < a}` is `{|z.1.re| = a}`,
  because the coordinate is an open map (`frontier_abs_lt_S`); its part in the open
  quadrant is `{z | z.1.re = a ∧ 0 < z.1.im}`, whose image under `proj`
  is `{p | a < p.1}` (`‖z.1‖ ^ 2 = a ^ 2 + z.1.im ^ 2`). On `U = {z | 0 < z.1.re}` the
  function `f z = z.1.re - a` is a defining function, and
  `fderiv ℝ f p (rotField p) = (Complex.I * p.1).re = -p.1.im ≠ 0`. For the exterior
  take `a - z.1.re`; for the slabs in `x₂` take `U = {z | 0 < z.1.im}` and
  `±(z.1.im - a)`, with `(Complex.I * p.1).im = p.1.re`.
* `alternativeI_slab_y_lt`: `rot t` does not change `z.2` and is a bijection, so the
  set is invariant; then `Omega_eq_empty_of_rot`.
* `slab_conclusion`: the six cases.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-! ## Private helpers -/

private lemma pt_re_S (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.re = r * Real.cos θ := by
  simp [pt, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma pt_im_S (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.im = r * Real.sin θ := by
  simp [pt, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma mem_quadSection_S {A : Set (Space k)} {r θ : ℝ} {y : Fin k → ℝ} :
    θ ∈ quadSection A r y ↔ θ ∈ Icc 0 (π / 2) ∧ pt r θ y ∈ A := Iff.rfl

private lemma mem_quadrant_S {z : Space k} : z ∈ quadrant k ↔ 0 < z.1.re ∧ 0 < z.1.im :=
  Iff.rfl

/-- Sets defined by a condition on `|x₁|` and `|x₂|` are `n`-symmetric. -/
private lemma isNSymm_of_abs_S (P : ℝ → ℝ → Prop) :
    IsNSymm {z : Space k | P |z.1.re| |z.1.im|} := by
  refine ⟨fun z => ?_, fun z => ?_, fun j z => Iff.rfl⟩
  · simp only [mem_ofPred_eq, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im, abs_neg]
  · simp only [mem_ofPred_eq, Complex.conj_re, Complex.conj_im, abs_neg]

/-- `Ω` from the values of `β`. -/
private lemma Omega_eq_of_beta_S {A : Set (Space k)} {a : ℝ} (ha : 0 < a)
    (hle : ∀ r y, 0 < r → r ≤ a → beta A r y = 0 ∨ beta A r y = π / 2)
    (hgt : ∀ r y, a < r → 0 < beta A r y ∧ beta A r y < π / 2) :
    Omega A = {p | a < p.1} := by
  ext ⟨r, y⟩
  simp only [Omega, mem_ofPred_eq]
  constructor
  · rintro ⟨hr, h0, h1⟩
    by_contra hra
    rcases hle r y hr (not_lt.1 hra) with h | h
    · rw [h] at h0; exact lt_irrefl _ h0
    · rw [h] at h1; exact lt_irrefl _ h1
  · intro hra
    exact ⟨ha.trans hra, hgt r y hra⟩

private lemma beta_eq_zero_S {A : Set (Space k)} (hA : MeasurableSet A) (hs : IsNSymm A)
    {r : ℝ} {y : Fin k → ℝ} (h : ∀ θ, pt r θ y ∉ A) : beta A r y = 0 := by
  rw [beta_eq_volume_quadSection hA hs]
  have : quadSection A r y = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun θ hθ => h θ (mem_quadSection_S.1 hθ).2
  rw [this, measure_empty, ENNReal.toReal_zero]

private lemma beta_eq_half_pi_S {A : Set (Space k)} (hA : MeasurableSet A) (hs : IsNSymm A)
    {r : ℝ} {y : Fin k → ℝ} (h : ∀ θ ∈ Ioo 0 (π / 2), pt r θ y ∈ A) : beta A r y = π / 2 := by
  have hπ := Real.pi_pos
  refine le_antisymm (beta_le A r y) ?_
  rw [beta_eq_volume_quadSection hA hs]
  have hsub : Ioo 0 (π / 2) ⊆ quadSection A r y := fun θ hθ =>
    mem_quadSection_S.2 ⟨Ioo_subset_Icc_self hθ, h θ hθ⟩
  have hsub' : quadSection A r y ⊆ Icc 0 (π / 2) := fun θ hθ => (mem_quadSection_S.1 hθ).1
  have hfin : volume (quadSection A r y) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono hsub')
  have := ENNReal.toReal_mono hfin (measure_mono hsub)
  rwa [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by linarith)] at this

private lemma beta_Ioc_S {A : Set (Space k)} (hA : MeasurableSet A) (hs : IsNSymm A)
    {r : ℝ} {y : Fin k → ℝ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < π / 2)
    (h : ∀ θ ∈ Icc 0 (π / 2), pt r θ y ∈ A ↔ c < θ) :
    0 < beta A r y ∧ beta A r y < π / 2 := by
  have hq : quadSection A r y = Ioc c (π / 2) := by
    ext θ
    rw [mem_quadSection_S, mem_Ioc]
    constructor
    · rintro ⟨hθ, hA'⟩; exact ⟨(h θ hθ).1 hA', (mem_Icc.1 hθ).2⟩
    · rintro ⟨h1, h2⟩
      have hθ : θ ∈ Icc 0 (π / 2) := mem_Icc.2 ⟨by linarith, h2⟩
      exact ⟨hθ, (h θ hθ).2 h1⟩
  rw [beta_eq_volume_quadSection hA hs, hq, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  constructor <;> linarith

private lemma beta_Ico_S {A : Set (Space k)} (hA : MeasurableSet A) (hs : IsNSymm A)
    {r : ℝ} {y : Fin k → ℝ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < π / 2)
    (h : ∀ θ ∈ Icc 0 (π / 2), pt r θ y ∈ A ↔ θ < c) :
    0 < beta A r y ∧ beta A r y < π / 2 := by
  have hq : quadSection A r y = Ico 0 c := by
    ext θ
    rw [mem_quadSection_S, mem_Ico]
    constructor
    · rintro ⟨hθ, hA'⟩; exact ⟨(mem_Icc.1 hθ).1, (h θ hθ).1 hA'⟩
    · rintro ⟨h1, h2⟩
      have hθ : θ ∈ Icc 0 (π / 2) := mem_Icc.2 ⟨h1, by linarith⟩
      exact ⟨hθ, (h θ hθ).2 h2⟩
  rw [beta_eq_volume_quadSection hA hs, hq, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
  constructor <;> linarith

private lemma cos_lt_iff_S {θ x : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π) (hx : x ∈ Icc (-1 : ℝ) 1) :
    Real.cos θ < x ↔ Real.arccos x < θ := by
  have hc : Real.cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  conv_rhs => rw [← Real.arccos_cos hθ0 hθ1]
  exact (Real.strictAntiOn_arccos.lt_iff_gt hx hc).symm

private lemma lt_cos_iff_S {θ x : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ π) (hx : x ∈ Icc (-1 : ℝ) 1) :
    x < Real.cos θ ↔ θ < Real.arccos x := by
  have hc : Real.cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  conv_rhs => rw [← Real.arccos_cos hθ0 hθ1]
  exact (Real.strictAntiOn_arccos.lt_iff_gt hc hx).symm

/-- `0 ≤ cos θ` and `0 ≤ sin θ` on the closed first quadrant. -/
private lemma cos_sin_nonneg_S {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    0 ≤ Real.cos θ ∧ 0 ≤ Real.sin θ := by
  have hπ := Real.pi_pos
  obtain ⟨h0, h1⟩ := mem_Icc.1 hθ
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩,
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)⟩

/-! ## Helpers for alternative (ii) -/

/-- The coordinate `x₁` as a continuous linear functional. -/
private def reL_S : Space k →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℝ))

/-- The coordinate `x₂` as a continuous linear functional. -/
private def imL_S : Space k →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℝ))

private lemma reL_S_apply (z : Space k) : reL_S z = z.1.re := by
  simp [reL_S]

private lemma imL_S_apply (z : Space k) : imL_S z = z.1.im := by
  simp [imL_S]

private lemma frontier_abs_lt_S {f : Space k → ℝ} (hf : IsOpenMap f) (hc : Continuous f)
    {a : ℝ} (ha : 0 < a) : frontier {z | |f z| < a} = {z | |f z| = a} := by
  have h1 : {z | |f z| < a} = f ⁻¹' Ioo (-a) a := by
    ext z; rw [mem_preimage, mem_Ioo, mem_ofPred_eq, abs_lt]
  rw [h1, ← hf.preimage_frontier_eq_frontier_preimage hc, frontier_Ioo (by linarith)]
  ext z
  show f z ∈ ({-a, a} : Set ℝ) ↔ |f z| = a
  rw [abs_eq ha.le, mem_insert_iff, mem_singleton_iff, or_comm]

private lemma frontier_abs_gt_S {f : Space k → ℝ} (hf : IsOpenMap f) (hc : Continuous f)
    {a : ℝ} (ha : 0 < a) : frontier {z | a < |f z|} = {z | |f z| = a} := by
  have h1 : {z | a < |f z|} = f ⁻¹' (Icc (-a) a)ᶜ := by
    ext z; rw [mem_preimage, mem_compl_iff, mem_Icc, mem_ofPred_eq, ← not_le, abs_le]
  rw [h1, ← hf.preimage_frontier_eq_frontier_preimage hc, frontier_compl,
    frontier_Icc (by linarith)]
  ext z
  show f z ∈ ({-a, a} : Set ℝ) ↔ |f z| = a
  rw [abs_eq ha.le, mem_insert_iff, mem_singleton_iff, or_comm]

private lemma isOpenMap_re_S : IsOpenMap (fun z : Space k => z.1.re) :=
  Complex.isOpenMap_re.comp isOpenMap_fst

private lemma isOpenMap_im_S : IsOpenMap (fun z : Space k => z.1.im) :=
  Complex.isOpenMap_im.comp isOpenMap_fst

private lemma fderiv_affine_S (L : Space k →L[ℝ] ℝ) (c : ℝ) (p : Space k) :
    fderiv ℝ (fun z => L z + c) p = L :=
  (L.hasFDerivAt.add_const c).fderiv

private lemma proj_image_re_S {a : ℝ} (ha : 0 < a) :
    proj '' {z : Space k | reL_S z = a ∧ z ∈ quadrant k} = {p | a < p.1} := by
  ext ⟨r, y⟩
  show _ ↔ a < r
  constructor
  · rintro ⟨z, hz, hzp⟩
    rw [mem_ofPred_eq, reL_S_apply, mem_quadrant_S] at hz
    simp only [proj, Prod.mk.injEq] at hzp
    rw [← hzp.1, Complex.norm_def, Complex.normSq_apply, Real.lt_sqrt ha.le, ← hz.1]
    nlinarith [hz.2.2]
  · intro hr
    have hb : 0 < r ^ 2 - a ^ 2 := by nlinarith
    refine ⟨(⟨a, Real.sqrt (r ^ 2 - a ^ 2)⟩, y), ?_, ?_⟩
    · rw [mem_ofPred_eq, reL_S_apply, mem_quadrant_S]
      exact ⟨rfl, ha, Real.sqrt_pos.2 hb⟩
    · simp only [proj, Prod.mk.injEq, and_true]
      rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt hb.le,
        show a * a + (r ^ 2 - a ^ 2) = r ^ 2 by ring, Real.sqrt_sq (by linarith)]

private lemma proj_image_im_S {a : ℝ} (ha : 0 < a) :
    proj '' {z : Space k | imL_S z = a ∧ z ∈ quadrant k} = {p | a < p.1} := by
  ext ⟨r, y⟩
  show _ ↔ a < r
  constructor
  · rintro ⟨z, hz, hzp⟩
    rw [mem_ofPred_eq, imL_S_apply, mem_quadrant_S] at hz
    simp only [proj, Prod.mk.injEq] at hzp
    rw [← hzp.1, Complex.norm_def, Complex.normSq_apply, Real.lt_sqrt ha.le, ← hz.1]
    nlinarith [hz.2.1]
  · intro hr
    have hb : 0 < r ^ 2 - a ^ 2 := by nlinarith
    refine ⟨(⟨Real.sqrt (r ^ 2 - a ^ 2), a⟩, y), ?_, ?_⟩
    · rw [mem_ofPred_eq, imL_S_apply, mem_quadrant_S]
      exact ⟨rfl, Real.sqrt_pos.2 hb, ha⟩
    · simp only [proj, Prod.mk.injEq, and_true]
      rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt hb.le,
        show r ^ 2 - a ^ 2 + a * a = r ^ 2 by ring, Real.sqrt_sq (by linarith)]

/-- Alternative (ii) for a set whose boundary is `{|F| = a}`, with an affine defining
function `L + c` on `{F > 0}`. -/
private lemma alternativeII_of_S {A : Set (Space k)} {a : ℝ} (ha : 0 < a)
    (F L : Space k →L[ℝ] ℝ) (c : ℝ)
    (hΩ : Omega A = {p | a < p.1})
    (hfr : frontier A = {z | |F z| = a})
    (hpos : ∀ z ∈ quadrant k, 0 < F z)
    (hproj : proj '' {z | F z = a ∧ z ∈ quadrant k} = {p | a < p.1})
    (hA : ∀ z, 0 < F z → (z ∈ A ↔ L z + c < 0))
    (hzero : ∀ z, 0 < F z → (F z = a ↔ L z + c = 0))
    (hrot : ∀ p ∈ quadrant k, L (rotField p) ≠ 0) :
    AlternativeII A := by
  have hq : frontier A ∩ quadrant k = {z | F z = a ∧ z ∈ quadrant k} := by
    ext z
    rw [hfr, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [abs_of_pos (hpos z h2)] at h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, abs_of_pos ha], h2⟩
  refine ⟨⟨(a + 1, 0), by rw [hΩ, mem_ofPred_eq]; linarith⟩, by rw [hq, hproj, hΩ],
    fun p hp => ?_⟩
  have hpq : p ∈ quadrant k := hp.2
  refine ⟨{z | 0 < F z}, fun z => L z + c, hpos p hpq, ?_, ?_⟩
  · refine ⟨isOpen_lt continuous_const F.continuous, (L.contDiff.add contDiff_const).contDiffOn,
      fun q _ => ?_, ?_, ?_⟩
    · rw [fderiv_affine_S]
      intro h0
      exact hrot p hpq (by rw [h0, zero_apply])
    · ext z
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, (hA z h2).1 h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨(hA z h1).2 h2, h1⟩
    · ext z
      rw [hfr]
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        rw [abs_of_pos h2] at h1
        exact ⟨h2, (hzero z h2).1 h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [abs_of_pos h1]; exact (hzero z h1).2 h2, h1⟩
  · rw [fderiv_affine_S]; exact hrot p hpq

/-- The rotations preserve a set defined through `z.2` only. -/
private lemma rot_image_of_snd_S {A : Set (Space k)}
    (hA : ∀ z w : Space k, z.2 = w.2 → (z ∈ A ↔ w ∈ A)) (t : ℝ) : rot t '' A = A := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hA (rot t w) w rfl).2 hw
  · intro hz
    refine ⟨rot (-t) z, (hA (rot (-t) z) z rfl).2 hz, ?_⟩
    refine Prod.ext ?_ rfl
    show Complex.exp ((t : ℂ) * Complex.I) * (Complex.exp (((-t : ℝ) : ℂ) * Complex.I) * z.1)
      = z.1
    rw [← mul_assoc, ← Complex.exp_add,
      show ((t : ℂ) * Complex.I + ((-t : ℝ) : ℂ) * Complex.I) = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]

/-! ## `Ω` of the slabs in `x₁` and `x₂` -/

theorem Omega_slab_re_lt {a : ℝ} (ha : 0 < a) :
    Omega {z : Space k | |z.1.re| < a} = {p | a < p.1} := by
  have hπ := Real.pi_pos
  have hA : MeasurableSet {z : Space k | |z.1.re| < a} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hs : IsNSymm {z : Space k | |z.1.re| < a} := isNSymm_of_abs_S (fun u _ => u < a)
  refine Omega_eq_of_beta_S ha (fun r y hr hra => Or.inr ?_) (fun r y hra => ?_)
  · refine beta_eq_half_pi_S hA hs (fun θ hθ => ?_)
    obtain ⟨h0, h1⟩ := mem_Ioo.1 hθ
    show |(pt r θ y).1.re| < a
    have hc0 := (cos_sin_nonneg_S (Ioo_subset_Icc_self hθ)).1
    have hc1 : Real.cos θ < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h1.le h0
      rwa [Real.cos_zero] at this
    rw [pt_re_S, abs_of_nonneg (mul_nonneg hr.le hc0)]
    nlinarith
  · have hr : 0 < r := ha.trans hra
    have hx0 : 0 < a / r := div_pos ha hr
    have hx1 : a / r < 1 := (div_lt_one hr).2 hra
    refine beta_Ioc_S hA hs (Real.arccos_pos.2 hx1) (Real.arccos_lt_pi_div_two.2 hx0)
      (fun θ hθ => ?_)
    show |(pt r θ y).1.re| < a ↔ _
    have hc0 := (cos_sin_nonneg_S hθ).1
    rw [pt_re_S, abs_of_nonneg (mul_nonneg hr.le hc0),
      ← cos_lt_iff_S (x := a / r) (mem_Icc.1 hθ).1 (by linarith [(mem_Icc.1 hθ).2])
        ⟨by linarith, hx1.le⟩, lt_div_iff₀ hr, mul_comm r (Real.cos θ)]

theorem Omega_slab_re_gt {a : ℝ} (ha : 0 < a) :
    Omega {z : Space k | a < |z.1.re|} = {p | a < p.1} := by
  have hπ := Real.pi_pos
  have hA : MeasurableSet {z : Space k | a < |z.1.re|} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hs : IsNSymm {z : Space k | a < |z.1.re|} := isNSymm_of_abs_S (fun u _ => a < u)
  refine Omega_eq_of_beta_S ha (fun r y hr hra => Or.inl ?_) (fun r y hra => ?_)
  · refine beta_eq_zero_S hA hs (fun θ hθ => ?_)
    replace hθ : a < |(pt r θ y).1.re| := hθ
    have : |(pt r θ y).1.re| ≤ r := by
      rw [pt_re_S, abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (Real.abs_cos_le_one θ)
    linarith
  · have hr : 0 < r := ha.trans hra
    have hx0 : 0 < a / r := div_pos ha hr
    have hx1 : a / r < 1 := (div_lt_one hr).2 hra
    refine beta_Ico_S hA hs (Real.arccos_pos.2 hx1) (Real.arccos_lt_pi_div_two.2 hx0)
      (fun θ hθ => ?_)
    show a < |(pt r θ y).1.re| ↔ _
    have hc0 := (cos_sin_nonneg_S hθ).1
    rw [pt_re_S, abs_of_nonneg (mul_nonneg hr.le hc0),
      ← lt_cos_iff_S (x := a / r) (mem_Icc.1 hθ).1 (by linarith [(mem_Icc.1 hθ).2])
        ⟨by linarith, hx1.le⟩, div_lt_iff₀ hr, mul_comm r (Real.cos θ)]

theorem Omega_slab_im_lt {a : ℝ} (ha : 0 < a) :
    Omega {z : Space k | |z.1.im| < a} = {p | a < p.1} := by
  have hπ := Real.pi_pos
  have hA : MeasurableSet {z : Space k | |z.1.im| < a} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hs : IsNSymm {z : Space k | |z.1.im| < a} := isNSymm_of_abs_S (fun _ v => v < a)
  refine Omega_eq_of_beta_S ha (fun r y hr hra => Or.inr ?_) (fun r y hra => ?_)
  · refine beta_eq_half_pi_S hA hs (fun θ hθ => ?_)
    obtain ⟨h0, h1⟩ := mem_Ioo.1 hθ
    show |(pt r θ y).1.im| < a
    have hc0 := (cos_sin_nonneg_S (Ioo_subset_Icc_self hθ)).2
    have hc1 : Real.sin θ < 1 := by
      have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h1
      rwa [Real.sin_pi_div_two] at this
    rw [pt_im_S, abs_of_nonneg (mul_nonneg hr.le hc0)]
    nlinarith
  · have hr : 0 < r := ha.trans hra
    have hx0 : 0 < a / r := div_pos ha hr
    have hx1 : a / r < 1 := (div_lt_one hr).2 hra
    refine beta_Ico_S hA hs (Real.arcsin_pos.2 hx0) (Real.arcsin_lt_pi_div_two.2 hx1)
      (fun θ hθ => ?_)
    show |(pt r θ y).1.im| < a ↔ _
    have hc0 := (cos_sin_nonneg_S hθ).2
    rw [pt_im_S, abs_of_nonneg (mul_nonneg hr.le hc0),
      Real.lt_arcsin_iff_sin_lt ⟨by linarith [(mem_Icc.1 hθ).1], (mem_Icc.1 hθ).2⟩
        ⟨by linarith, hx1.le⟩, lt_div_iff₀ hr, mul_comm r (Real.sin θ)]

theorem Omega_slab_im_gt {a : ℝ} (ha : 0 < a) :
    Omega {z : Space k | a < |z.1.im|} = {p | a < p.1} := by
  have hπ := Real.pi_pos
  have hA : MeasurableSet {z : Space k | a < |z.1.im|} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hs : IsNSymm {z : Space k | a < |z.1.im|} := isNSymm_of_abs_S (fun _ v => a < v)
  refine Omega_eq_of_beta_S ha (fun r y hr hra => Or.inl ?_) (fun r y hra => ?_)
  · refine beta_eq_zero_S hA hs (fun θ hθ => ?_)
    replace hθ : a < |(pt r θ y).1.im| := hθ
    have : |(pt r θ y).1.im| ≤ r := by
      rw [pt_im_S, abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (Real.abs_sin_le_one θ)
    linarith
  · have hr : 0 < r := ha.trans hra
    have hx0 : 0 < a / r := div_pos ha hr
    have hx1 : a / r < 1 := (div_lt_one hr).2 hra
    refine beta_Ioc_S hA hs (Real.arcsin_pos.2 hx0) (Real.arcsin_lt_pi_div_two.2 hx1)
      (fun θ hθ => ?_)
    show a < |(pt r θ y).1.im| ↔ _
    have hc0 := (cos_sin_nonneg_S hθ).2
    rw [pt_im_S, abs_of_nonneg (mul_nonneg hr.le hc0),
      Real.arcsin_lt_iff_lt_sin ⟨by linarith, hx1.le⟩
        ⟨by linarith [(mem_Icc.1 hθ).1], (mem_Icc.1 hθ).2⟩, div_lt_iff₀ hr,
      mul_comm r (Real.sin θ)]

theorem isOpen_isPreconnected_halfspace (a : ℝ) :
    IsOpen {p : ℝ × (Fin k → ℝ) | a < p.1} ∧
      IsPreconnected {p : ℝ × (Fin k → ℝ) | a < p.1} := by
  refine ⟨isOpen_lt continuous_const continuous_fst, ?_⟩
  exact (convex_halfSpace_gt (LinearMap.fst ℝ ℝ (Fin k → ℝ)).isLinear a).isPreconnected

/-! ## Alternative (ii) for the slabs in `x₁` and `x₂` -/

theorem alternativeII_slab_re_lt {a : ℝ} (ha : 0 < a) :
    AlternativeII {z : Space k | |z.1.re| < a} := by
  refine alternativeII_of_S ha reL_S reL_S (-a) (Omega_slab_re_lt ha)
    (by simpa only [reL_S_apply] using frontier_abs_lt_S isOpenMap_re_S (by fun_prop) ha)
    (fun z hz => by rw [reL_S_apply]; exact (mem_quadrant_S.1 hz).1) (proj_image_re_S ha)
    (fun z hz => ?_) (fun z _ => ?_) (fun p hp => ?_)
  · show |z.1.re| < a ↔ _
    rw [reL_S_apply] at hz ⊢
    rw [abs_of_pos hz]
    constructor <;> intro h <;> linarith
  · rw [reL_S_apply]
    constructor <;> intro h <;> linarith
  · rw [reL_S_apply]
    simp only [rotField, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, ne_eq, neg_eq_zero]
    exact (mem_quadrant_S.1 hp).2.ne'

theorem alternativeII_slab_re_gt {a : ℝ} (ha : 0 < a) :
    AlternativeII {z : Space k | a < |z.1.re|} := by
  refine alternativeII_of_S ha reL_S (-reL_S) a (Omega_slab_re_gt ha)
    (by simpa only [reL_S_apply] using frontier_abs_gt_S isOpenMap_re_S (by fun_prop) ha)
    (fun z hz => by rw [reL_S_apply]; exact (mem_quadrant_S.1 hz).1) (proj_image_re_S ha)
    (fun z hz => ?_) (fun z _ => ?_) (fun p hp => ?_)
  · show a < |z.1.re| ↔ _
    rw [reL_S_apply] at hz
    rw [neg_apply, reL_S_apply, abs_of_pos hz]
    constructor <;> intro h <;> linarith
  · rw [neg_apply, reL_S_apply]
    constructor <;> intro h <;> linarith
  · rw [neg_apply, reL_S_apply]
    simp only [rotField, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, ne_eq, neg_neg]
    exact (mem_quadrant_S.1 hp).2.ne'

theorem alternativeII_slab_im_lt {a : ℝ} (ha : 0 < a) :
    AlternativeII {z : Space k | |z.1.im| < a} := by
  refine alternativeII_of_S ha imL_S imL_S (-a) (Omega_slab_im_lt ha)
    (by simpa only [imL_S_apply] using frontier_abs_lt_S isOpenMap_im_S (by fun_prop) ha)
    (fun z hz => by rw [imL_S_apply]; exact (mem_quadrant_S.1 hz).2) (proj_image_im_S ha)
    (fun z hz => ?_) (fun z _ => ?_) (fun p hp => ?_)
  · show |z.1.im| < a ↔ _
    rw [imL_S_apply] at hz ⊢
    rw [abs_of_pos hz]
    constructor <;> intro h <;> linarith
  · rw [imL_S_apply]
    constructor <;> intro h <;> linarith
  · rw [imL_S_apply]
    simp only [rotField, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_add]
    exact (mem_quadrant_S.1 hp).1.ne'

theorem alternativeII_slab_im_gt {a : ℝ} (ha : 0 < a) :
    AlternativeII {z : Space k | a < |z.1.im|} := by
  refine alternativeII_of_S ha imL_S (-imL_S) a (Omega_slab_im_gt ha)
    (by simpa only [imL_S_apply] using frontier_abs_gt_S isOpenMap_im_S (by fun_prop) ha)
    (fun z hz => by rw [imL_S_apply]; exact (mem_quadrant_S.1 hz).2) (proj_image_im_S ha)
    (fun z hz => ?_) (fun z _ => ?_) (fun p hp => ?_)
  · show a < |z.1.im| ↔ _
    rw [imL_S_apply] at hz
    rw [neg_apply, imL_S_apply, abs_of_pos hz]
    constructor <;> intro h <;> linarith
  · rw [neg_apply, imL_S_apply]
    constructor <;> intro h <;> linarith
  · rw [neg_apply, imL_S_apply]
    simp only [rotField, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_add, ne_eq, neg_eq_zero]
    exact (mem_quadrant_S.1 hp).1.ne'

/-! ## Alternative (i) for the slabs in `y` -/

theorem alternativeI_slab_y_lt (j : Fin k) (a : ℝ) :
    AlternativeI {z : Space k | |z.2 j| < a} := by
  have hrot := rot_image_of_snd_S (A := {z : Space k | |z.2 j| < a})
    (fun z w h => by rw [mem_ofPred_eq, mem_ofPred_eq, h])
  exact ⟨hrot, Omega_eq_empty_of_rot hrot⟩

theorem alternativeI_slab_y_gt (j : Fin k) (a : ℝ) :
    AlternativeI {z : Space k | a < |z.2 j|} := by
  have hrot := rot_image_of_snd_S (A := {z : Space k | a < |z.2 j|})
    (fun z w h => by rw [mem_ofPred_eq, mem_ofPred_eq, h])
  exact ⟨hrot, Omega_eq_empty_of_rot hrot⟩

/-! ## T2 -/

/-- T2: the conclusions of Theorem 3 for the exceptional sets of Proposition 6. -/
theorem slab_conclusion {A : Set (Space k)}
    (h : ∃ a : ℝ, 0 < a ∧
      (A = {z | |z.1.re| < a} ∨ A = {z | a < |z.1.re|} ∨
       A = {z | |z.1.im| < a} ∨ A = {z | a < |z.1.im|} ∨
       ∃ j : Fin k, A = {z | |z.2 j| < a} ∨ A = {z | a < |z.2 j|})) :
    IsOpen (Omega A) ∧ IsPreconnected (Omega A) ∧ (AlternativeI A ∨ AlternativeII A) := by
  obtain ⟨a, ha, h⟩ := h
  have hhalf := isOpen_isPreconnected_halfspace (k := k) a
  rcases h with rfl | rfl | rfl | rfl | ⟨j, rfl | rfl⟩
  · rw [Omega_slab_re_lt ha]
    exact ⟨hhalf.1, hhalf.2, Or.inr (alternativeII_slab_re_lt ha)⟩
  · rw [Omega_slab_re_gt ha]
    exact ⟨hhalf.1, hhalf.2, Or.inr (alternativeII_slab_re_gt ha)⟩
  · rw [Omega_slab_im_lt ha]
    exact ⟨hhalf.1, hhalf.2, Or.inr (alternativeII_slab_im_lt ha)⟩
  · rw [Omega_slab_im_gt ha]
    exact ⟨hhalf.1, hhalf.2, Or.inr (alternativeII_slab_im_gt ha)⟩
  · have hI := alternativeI_slab_y_lt j a
    rw [hI.2]
    exact ⟨isOpen_empty, isPreconnected_empty, Or.inl hI⟩
  · have hI := alternativeI_slab_y_gt j a
    rw [hI.2]
    exact ⟨isOpen_empty, isPreconnected_empty, Or.inl hI⟩

end DoubleArc

import DoubleArcRigidity.Density
import DoubleArcRigidity.Isometries

/-!
# Local structure of the boundary

Steps R1 to R5.

Route.
* `IsDefiningFunction.ext_eq`: `closure A = A ∪ frontier A`
  (`closure_eq_self_union_frontier`).
* `exists_straightening`: the map `Ψ q = q + (f q - ℓ q) • w` has strict derivative
  `v ↦ v + (fderiv ℝ f p v - ℓ v) • w` at `p`, which is invertible because
  `fderiv ℝ f p w ≠ 0` and `ℓ w = 1`; then
  `HasStrictFDerivAt.toOpenPartialHomeomorph`, restricted to `U`. In this chart `f`
  becomes the coordinate `ℓ` (`ℓ (Ψ q) = f q`), and every linear functional that
  vanishes on `w` is unchanged.
* `exists_nhds_sides`: choose `w` with `fderiv ℝ f p w ≠ 0` and `ℓ` with `ℓ w = 1`,
  and pull back a ball centred at `Ψ p`: the two sides are the images under `Ψ.symm`
  of the convex sets `{b ∈ ball | ℓ b < 0}` and `{b ∈ ball | 0 < ℓ b}`.
* `volume_zero_set`: in the chart the zero set becomes a subset of the hyperplane
  `{ℓ = 0}`, which is null, and the image of a null set under a differentiable map is
  null (`MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`).
  This is enough locally, by `measure_null_of_locally_null`.
* `exists_definingFunction` (R1): the assumed Theorem 2 gives `U₀`, `f₀` with
  `frontier A ∩ U₀ = {f₀ = 0}`. Take `V` from `exists_nhds_sides`. Each side is
  preconnected and misses `frontier A`, so it lies in `A` or in `ext A` (`A` is open).
  Both sides in `A`: then `p ∈ density1 A = A` by `subset_density1_of_isOpen` and
  `volume_zero_set`, but `A` is open and `p ∈ frontier A`. Both in `ext A`: then
  `p ∉ closure A`. So exactly one side is `A ∩ V`; take `f₀` or `-f₀`.
* `IsDefiningFunction.fderiv_eq_smul`: if `fderiv ℝ f p v > 0` then `p + t • v ∈ ext A`
  for small `t > 0`, hence `g (p + t • v) > 0` and `fderiv ℝ g p v ≥ 0`. Two linear
  functionals `a, b` with `a v > 0 → b v ≥ 0` satisfy `b = c • a` with `c ≥ 0`, and
  `c ≠ 0` because `fderiv ℝ g p ≠ 0`.
* `IsDefiningFunction.uniform_transversal` (R2): the set `W` of the points `q ∈ U` with
  `fderiv ℝ f q (X q) > 0` is open and contains `p`; by continuity of `c` there are `V`
  and `t₀` with `c q t ∈ W` for `q ∈ V`, `|t| < t₀`; then `t ↦ f (c q t)` is strictly
  increasing on `(-t₀, t₀)`, and it vanishes at `0` if `q ∈ frontier A`.
* `fderiv_e₁_eq_zero` (R3): with `L` from `exists_cle_refl₁`, `f ∘ L.symm` is another
  defining function of `A = refl₁ '' A` near `p = refl₁ p`; compare the two with
  `IsDefiningFunction.fderiv_eq_smul` at the vector `e₁`, which `refl₁` sends to `-e₁`.
* `zero_notMem_frontier` (R4): at the origin all the partial derivatives vanish.
* `eq_empty_or_univ` (R5): `Space k ∖ {0}` is connected
  (`isConnected_compl_singleton_of_one_lt_rank`) and misses `frontier A`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-! ## Charts -/

/-- On the domain of a defining function, the exterior of `A` is `{f > 0}`. -/
theorem IsDefiningFunction.ext_eq {A U : Set (Space k)} {f : Space k → ℝ}
    (hf : IsDefiningFunction A U f) : ext A ∩ U = {q | q ∈ U ∧ 0 < f q} := by
  obtain ⟨-, -, -, hAU, hFU⟩ := hf
  ext q
  simp only [ext, closure_eq_self_union_frontier, mem_inter_iff, mem_compl_iff, mem_union,
    not_or, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hqA, hqF⟩, hqU⟩
    refine ⟨hqU, ?_⟩
    rcases lt_trichotomy (f q) 0 with h | h | h
    · have : q ∈ {q | q ∈ U ∧ f q < 0} := ⟨hqU, h⟩
      rw [← hAU] at this
      exact absurd this.1 hqA
    · have : q ∈ {q | q ∈ U ∧ f q = 0} := ⟨hqU, h⟩
      rw [← hFU] at this
      exact absurd this.1 hqF
    · exact h
  · rintro ⟨hqU, h⟩
    refine ⟨⟨fun hqA => ?_, fun hqF => ?_⟩, hqU⟩
    · have : q ∈ A ∩ U := ⟨hqA, hqU⟩
      rw [hAU] at this
      exact absurd this.2 (not_lt.2 h.le)
    · have : q ∈ frontier A ∩ U := ⟨hqF, hqU⟩
      rw [hFU] at this
      exact absurd this.2 h.ne'

/-- The shear `v ↦ v + a v • w`, invertible when `1 + a w ≠ 0`. -/
private def shearEquiv (a : Space k →L[ℝ] ℝ) (w : Space k) (h : 1 + a w ≠ 0) :
    Space k ≃L[ℝ] Space k :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.id ℝ (Space k) + a.smulRight w)
    (ContinuousLinearMap.id ℝ (Space k) - ((1 + a w)⁻¹ • a).smulRight w)
    (by
      refine ContinuousLinearMap.ext fun u => ?_
      show u - ((1 + a w)⁻¹ * a u) • w + a (u - ((1 + a w)⁻¹ * a u) • w) • w = u
      have hc : (1 + a w) * ((1 + a w)⁻¹ * a u) = a u := mul_inv_cancel_left₀ h _
      have key : a (u - ((1 + a w)⁻¹ * a u) • w) = (1 + a w)⁻¹ * a u := by
        rw [map_sub, map_smul, smul_eq_mul]
        linear_combination -hc
      rw [key, sub_add_cancel])
    (by
      refine ContinuousLinearMap.ext fun v => ?_
      show v + a v • w - ((1 + a w)⁻¹ * a (v + a v • w)) • w = v
      have key : (1 + a w)⁻¹ * a (v + a v • w) = a v := by
        rw [map_add, map_smul, smul_eq_mul,
          show a v + a v * a w = (1 + a w) * a v by ring, inv_mul_cancel_left₀ h]
      rw [key, add_sub_cancel_right])

private theorem shearEquiv_coe (a : Space k →L[ℝ] ℝ) (w : Space k) (h : 1 + a w ≠ 0) :
    (shearEquiv a w h : Space k →L[ℝ] Space k) =
      ContinuousLinearMap.id ℝ (Space k) + a.smulRight w := rfl

/-- The derivative of the straightening map. -/
private theorem hasStrictFDerivAt_straight {U : Set (Space k)} {f : Space k → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {q : Space k} (hq : q ∈ U) (w : Space k)
    (ℓ : Space k →L[ℝ] ℝ) :
    HasStrictFDerivAt (fun x => x + (f x - ℓ x) • w)
      (ContinuousLinearMap.id ℝ (Space k) + (fderiv ℝ f q - ℓ).smulRight w) q := by
  have hfa : ContDiffAt ℝ 1 f q := hf.contDiffAt (hU.mem_nhds hq)
  have h1 : HasStrictFDerivAt f (fderiv ℝ f q) q :=
    hfa.hasStrictFDerivAt (hfa.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  exact (hasStrictFDerivAt_id q).add ((h1.sub ℓ.hasStrictFDerivAt).smul_const w)

/-- Straightening: near a point where the derivative of `f` along `w` is not zero, the
map `q ↦ q + (f q - ℓ q) • w` is a local homeomorphism. -/
theorem exists_straightening {U : Set (Space k)} {f : Space k → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {p : Space k} (hp : p ∈ U) (w : Space k)
    (ℓ : Space k →L[ℝ] ℝ) (hℓ : ℓ w = 1) (hw : fderiv ℝ f p w ≠ 0) :
    ∃ Ψ : OpenPartialHomeomorph (Space k) (Space k),
      p ∈ Ψ.source ∧ Ψ.source ⊆ U ∧ ∀ q ∈ Ψ.source, Ψ q = q + (f q - ℓ q) • w := by
  have hne : 1 + (fderiv ℝ f p - ℓ) w ≠ 0 := by
    simpa [hℓ] using hw
  have hS := hasStrictFDerivAt_straight hU hf hp w ℓ
  rw [← shearEquiv_coe _ _ hne] at hS
  refine ⟨(hS.toOpenPartialHomeomorph _).restrOpen U hU, ?_, ?_, ?_⟩
  · exact ⟨hS.mem_toOpenPartialHomeomorph_source, hp⟩
  · exact inter_subset_right
  · intro q _
    rfl

/-- A regular point of a level set has a neighbourhood that the level set cuts into two
connected sides. -/
theorem exists_nhds_sides {U : Set (Space k)} {f : Space k → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {p : Space k} (hp : p ∈ U) (hd : fderiv ℝ f p ≠ 0) :
    ∃ V : Set (Space k), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      IsPreconnected {q | q ∈ V ∧ f q < f p} ∧ IsPreconnected {q | q ∈ V ∧ f p < f q} ∧
      {q | q ∈ V ∧ f q < f p}.Nonempty ∧ {q | q ∈ V ∧ f p < f q}.Nonempty := by
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ f p w ≠ 0 := by
    by_contra! H
    exact hd (ContinuousLinearMap.ext H)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Space k →L[ℝ] ℝ, ℓ w = 1 :=
    ⟨(fderiv ℝ f p w)⁻¹ • fderiv ℝ f p, by simp [hw]⟩
  obtain ⟨Ψ, hpΨ, hΨU, hΨ⟩ := exists_straightening hU hf hp w ℓ hℓ hw
  have hℓΨ : ∀ q ∈ Ψ.source, ℓ (Ψ q) = f q := by
    intro q hq
    rw [hΨ q hq, map_add, map_smul, hℓ, smul_eq_mul, mul_one]
    ring
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ψ.open_target (Ψ p) (Ψ.map_source hpΨ)
  have himage : ∀ S : Set ℝ,
      {q | q ∈ Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ p) r ∧ f q ∈ S} = Ψ.symm '' (Metric.ball (Ψ p) r ∩ ℓ ⁻¹' S) := by
    intro S
    ext q
    constructor
    · rintro ⟨⟨hqs, hqB⟩, hS⟩
      exact ⟨Ψ q, ⟨hqB, by rw [mem_preimage, hℓΨ q hqs]; exact hS⟩, Ψ.left_inv hqs⟩
    · rintro ⟨b, ⟨hbB, hS⟩, rfl⟩
      have hbt : b ∈ Ψ.target := hball hbB
      have hs := Ψ.map_target hbt
      refine ⟨⟨hs, ?_⟩, ?_⟩
      · show Ψ (Ψ.symm b) ∈ Metric.ball (Ψ p) r
        rw [Ψ.right_inv hbt]
        exact hbB
      · rw [← hℓΨ _ hs, Ψ.right_inv hbt]
        exact hS
  have hconn : ∀ S : Set ℝ, Convex ℝ S →
      IsPreconnected {q | q ∈ Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ p) r ∧ f q ∈ S} := by
    intro S hS
    rw [himage S]
    exact ((convex_ball _ _).inter (hS.linear_preimage (ℓ : Space k →ₗ[ℝ] ℝ))).isPreconnected.image
      _ (Ψ.continuousOn_symm.mono fun b hb => hball hb.1)
  have hT : Tendsto (fun t : ℝ => Ψ p + t • w) (𝓝 0) (𝓝 (Ψ p)) := by
    have hc : Continuous (fun t : ℝ => Ψ p + t • w) := by fun_prop
    simpa using hc.tendsto 0
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), Ψ p + t • w ∈ Metric.ball (Ψ p) r := hT.eventually (Metric.ball_mem_nhds _ hr)
  have hℓt : ∀ t : ℝ, ℓ (Ψ p + t • w) = f p + t := by
    intro t
    rw [map_add, map_smul, hℓ, smul_eq_mul, mul_one, hℓΨ p hpΨ]
  have hne : ∀ S : Set ℝ, (∃ t, f p + t ∈ S ∧ Ψ p + t • w ∈ Metric.ball (Ψ p) r) →
      {q | q ∈ Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ p) r ∧ f q ∈ S}.Nonempty := by
    rintro S ⟨t, htS, htB⟩
    rw [himage S]
    exact ⟨_, ⟨Ψ p + t • w, ⟨htB, by rw [mem_preimage, hℓt]; exact htS⟩, rfl⟩⟩
  have e1 : {q | q ∈ Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ p) r ∧ f q < f p} =
      {q | q ∈ Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ p) r ∧ f q ∈ Iio (f p)} := by
    ext q
    simp only [Set.mem_ofPred_eq, mem_Iio]
  have e2 : {q | q ∈ Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ p) r ∧ f p < f q} =
      {q | q ∈ Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ p) r ∧ f q ∈ Ioi (f p)} := by
    ext q
    simp only [Set.mem_ofPred_eq, mem_Ioi]
  refine ⟨Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ p) r, Ψ.isOpen_inter_preimage Metric.isOpen_ball,
    Set.mem_inter hpΨ (Set.mem_preimage.2 (Metric.mem_ball_self hr)),
    inter_subset_left.trans hΨU, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    exact hconn (Iio (f p)) (convex_Iio _)
  · rw [e2]
    exact hconn (Ioi (f p)) (convex_Ioi _)
  · rw [e1]
    refine hne (Iio (f p)) ?_
    obtain ⟨t, ht, htB⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Iio 0)).exists
    exact ⟨t, by simp only [mem_Iio] at htB ⊢; linarith, ht⟩
  · rw [e2]
    refine hne (Ioi (f p)) ?_
    obtain ⟨t, ht, htB⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)).exists
    exact ⟨t, by simp only [mem_Ioi] at htB ⊢; linarith, ht⟩

private theorem isAddHaarMeasure_volume_space :
    Measure.IsAddHaarMeasure (volume : Measure (Space k)) :=
  Measure.prod.instIsAddHaarMeasure _ _

private theorem volume_singleton_zero : volume ({0} : Set (Space k)) = 0 := by
  have := isAddHaarMeasure_volume_space (k := k)
  rw [← Submodule.bot_coe (R := ℝ)]
  exact Measure.addHaar_submodule volume _ bot_ne_top

/-- A regular level set is Lebesgue null. -/
theorem volume_zero_set {U : Set (Space k)} {f : Space k → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hd : ∀ q ∈ U, fderiv ℝ f q ≠ 0) :
    volume {q | q ∈ U ∧ f q = 0} = 0 := by
  have := isAddHaarMeasure_volume_space (k := k)
  apply measure_null_of_locally_null
  rintro p ⟨hpU, -⟩
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ f p w ≠ 0 := by
    by_contra! H
    exact hd p hpU (ContinuousLinearMap.ext H)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Space k →L[ℝ] ℝ, ℓ w = 1 :=
    ⟨(fderiv ℝ f p w)⁻¹ • fderiv ℝ f p, by simp [hw]⟩
  have hcont : ContinuousOn (fun x => fderiv ℝ f x w) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hU' : IsOpen (U ∩ (fun x => fderiv ℝ f x w) ⁻¹' {0}ᶜ) :=
    hcont.isOpen_inter_preimage hU isOpen_compl_singleton
  obtain ⟨Ψ, hpΨ, hΨU, hΨ⟩ :=
    exists_straightening hU' (hf.mono inter_subset_left) ⟨hpU, hw⟩ w ℓ hℓ hw
  refine ⟨_, inter_mem_nhdsWithin _ (Ψ.open_source.mem_nhds hpΨ), ?_⟩
  have hsub : {q | q ∈ U ∧ f q = 0} ∩ Ψ.source ⊆
      Ψ.symm '' (Ψ.target ∩ (LinearMap.ker (ℓ : Space k →ₗ[ℝ] ℝ) : Set (Space k))) := by
    rintro q ⟨⟨-, hq0⟩, hqs⟩
    refine ⟨Ψ q, ⟨Ψ.map_source hqs, ?_⟩, Ψ.left_inv hqs⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΨ q hqs, map_add,
      map_smul, hℓ, smul_eq_mul, mul_one, hq0]
    ring
  have hker : LinearMap.ker (ℓ : Space k →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro h
    have : w ∈ LinearMap.ker (ℓ : Space k →ₗ[ℝ] ℝ) := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hℓ] at this
    exact one_ne_zero this
  have hdiff : DifferentiableOn ℝ Ψ.symm
      (Ψ.target ∩ (LinearMap.ker (ℓ : Space k →ₗ[ℝ] ℝ) : Set (Space k))) := by
    intro b hb
    have hbt := hb.1
    have hx := Ψ.map_target hbt
    have hxU := hΨU hx
    have hne : 1 + (fderiv ℝ f (Ψ.symm b) - ℓ) w ≠ 0 := by
      have := hxU.2
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff] at this
      simpa [hℓ] using this
    have hS := (hasStrictFDerivAt_straight hU (hf) hxU.1 w ℓ).hasFDerivAt
    rw [← shearEquiv_coe _ _ hne] at hS
    have hS' : HasFDerivAt Ψ ((shearEquiv _ w hne : Space k →L[ℝ] Space k)) (Ψ.symm b) :=
      hS.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ψ.open_source.mem_nhds hx) fun y hy => hΨ y hy)
    exact (Ψ.hasFDerivAt_symm hbt hS').differentiableAt.differentiableWithinAt
  exact measure_mono_null hsub
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff
      (measure_mono_null inter_subset_right (Measure.addHaar_submodule volume _ hker)))

/-! ## Step R1 -/

/-- A function on `V` that vanishes exactly on the boundary, with `A` on its negative side
and the exterior on its positive side, is a defining function. -/
private theorem isDefiningFunction_of_sides {A V : Set (Space k)} {g : Space k → ℝ}
    (hAo : IsOpen A) (hVo : IsOpen V) (hg : ContDiffOn ℝ 1 g V)
    (hd : ∀ q ∈ V, fderiv ℝ g q ≠ 0) (hfr : ∀ q ∈ V, q ∈ frontier A ↔ g q = 0)
    (hneg : {q | q ∈ V ∧ g q < 0} ⊆ A) (hpos : {q | q ∈ V ∧ 0 < g q} ⊆ ext A) :
    IsDefiningFunction A V g := by
  refine ⟨hVo, hg, hd, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨hqA, hqV⟩
      refine ⟨hqV, ?_⟩
      rcases lt_trichotomy (g q) 0 with h | h | h
      · exact h
      · have : q ∈ A ∩ frontier A := ⟨hqA, (hfr q hqV).2 h⟩
        rw [hAo.inter_frontier_eq] at this
        exact absurd this (notMem_empty q)
      · exact absurd (subset_closure hqA) (hpos ⟨hqV, h⟩)
    · rintro ⟨hqV, h⟩
      exact ⟨hneg ⟨hqV, h⟩, hqV⟩
  · ext q
    constructor
    · rintro ⟨hqF, hqV⟩
      exact ⟨hqV, (hfr q hqV).1 hqF⟩
    · rintro ⟨hqV, h⟩
      exact ⟨(hfr q hqV).2 h, hqV⟩

/-- Sign of a real function near a simple zero with positive derivative. -/
private theorem eventually_sign_of_hasDerivAt {φ : ℝ → ℝ} {d : ℝ} (hφ : HasDerivAt φ d 0)
    (h0 : φ 0 = 0) (hd : 0 < d) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ t) ∧ (∀ᶠ t in 𝓝[<] (0 : ℝ), φ t < 0) := by
  constructor
  · filter_upwards [hφ.tendsto_slope_zero_right.eventually (lt_mem_nhds hd),
      self_mem_nhdsWithin] with t ht htpos
    simp only [zero_add, h0, sub_zero, smul_eq_mul] at ht
    have htpos' : 0 < t := htpos
    by_contra hneg
    have := mul_nonpos_iff.2 (Or.inl ⟨inv_nonneg.2 htpos'.le, not_lt.1 hneg⟩)
    linarith
  · filter_upwards [hφ.tendsto_slope_zero_left.eventually (lt_mem_nhds hd),
      self_mem_nhdsWithin] with t ht htneg
    simp only [zero_add, h0, sub_zero, smul_eq_mul] at ht
    have htneg' : t < 0 := htneg
    by_contra hpos
    have := mul_nonpos_iff.2 (Or.inr ⟨inv_nonpos.2 htneg'.le, not_lt.1 hpos⟩)
    linarith

/-- A real function vanishing at `0` and positive just to the right of `0` has a nonnegative
derivative there. -/
private theorem nonneg_of_hasDerivAt {φ : ℝ → ℝ} {d : ℝ} (hφ : HasDerivAt φ d 0)
    (h0 : φ 0 = 0) (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ t) : 0 ≤ d := by
  refine ge_of_tendsto hφ.tendsto_slope_zero_right ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht htpos
  have htpos' : 0 < t := htpos
  simp only [zero_add, h0, sub_zero, smul_eq_mul]
  exact (mul_pos (inv_pos.2 htpos') ht).le

/-- R2 at one point, with `f p = 0` given. -/
private theorem IsDefiningFunction.eventually_aux {A U : Set (Space k)} {f : Space k → ℝ}
    (hf : IsDefiningFunction A U f) {p : Space k} (hpU : p ∈ U) (hfp : f p = 0)
    {c : ℝ → Space k} {v : Space k} (hc0 : c 0 = p) (hc : HasDerivAt c v 0)
    (hv : 0 < fderiv ℝ f p v) :
    (∀ᶠ t in 𝓝[>] 0, c t ∈ ext A) ∧ (∀ᶠ t in 𝓝[<] 0, c t ∈ A) := by
  have hfd : HasFDerivAt f (fderiv ℝ f p) (c 0) := by
    rw [hc0]
    exact ((hf.2.1.contDiffAt (hf.1.mem_nhds hpU)).differentiableAt one_ne_zero).hasFDerivAt
  have hφ : HasDerivAt (f ∘ c) (fderiv ℝ f p v) 0 := hfd.comp_hasDerivAt 0 hc
  have hcU : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U :=
    hc.continuousAt.preimage_mem_nhds (by rw [hc0]; exact hf.1.mem_nhds hpU)
  obtain ⟨h1, h2⟩ := eventually_sign_of_hasDerivAt hφ (by simp [hc0, hfp]) hv
  constructor
  · filter_upwards [h1, nhdsWithin_le_nhds hcU] with t ht htU
    have : c t ∈ {q | q ∈ U ∧ 0 < f q} := ⟨htU, ht⟩
    rw [← hf.ext_eq] at this
    exact this.1
  · filter_upwards [h2, nhdsWithin_le_nhds hcU] with t ht htU
    have : c t ∈ {q | q ∈ U ∧ f q < 0} := ⟨htU, ht⟩
    rw [← hf.2.2.2.1] at this
    exact this.1

/-- Two nonzero linear functionals with `a v > 0 → b v ≥ 0` are positively proportional. -/
private theorem exists_pos_smul_of_pos {a b : Space k →L[ℝ] ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (key : ∀ v, 0 < a v → 0 ≤ b v) : ∃ c : ℝ, 0 < c ∧ b = c • a := by
  obtain ⟨u₀, hu₀⟩ : ∃ u, a u ≠ 0 := by
    by_contra! H
    exact ha (ContinuousLinearMap.ext H)
  have hau : a ((a u₀)⁻¹ • u₀) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]
  set u := (a u₀)⁻¹ • u₀ with hu
  have hc0 : 0 ≤ b u := key u (by rw [hau]; exact one_pos)
  have lim : ∀ x : ℝ, (∀ t : ℝ, 0 < t → 0 ≤ x + t * b u) → 0 ≤ x := by
    intro x hx
    have hcont : Continuous (fun t : ℝ => x + t * b u) := by fun_prop
    have hT : Tendsto (fun t : ℝ => x + t * b u) (𝓝[>] 0) (𝓝 x) := by
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    exact ge_of_tendsto hT (eventually_nhdsWithin_of_forall fun t ht => hx t ht)
  have hba : b = b u • a := by
    refine ContinuousLinearMap.ext fun v => ?_
    show b v = b u • a v
    rw [smul_eq_mul]
    have h1 : 0 ≤ b v - b u * a v := by
      refine lim _ fun t ht => ?_
      have := key (v - (a v - t) • u) (by
        rw [map_sub, map_smul, hau, smul_eq_mul]
        linarith)
      rw [map_sub, map_smul, smul_eq_mul] at this
      linarith
    have h2 : 0 ≤ -(b v - b u * a v) := by
      refine lim _ fun t ht => ?_
      have := key (-v - (-a v - t) • u) (by
        rw [map_sub, map_smul, map_neg, hau, smul_eq_mul]
        linarith)
      rw [map_sub, map_smul, map_neg, smul_eq_mul] at this
      linarith
    linarith
  refine ⟨b u, lt_of_le_of_ne hc0 fun h => hb ?_, hba⟩
  rw [hba, ← h, zero_smul]

/-- R1: at every boundary point other than the origin a minimizer has an analytic
one-sided defining function. -/
theorem exists_definingFunction (h2 : Assumed_Theorem_2) {A : Set (Space k)}
    (hA : Standing A) {p : Space k} (hp : p ∈ frontier A) (hp0 : p ≠ 0) :
    ∃ (U : Set (Space k)) (f : Space k → ℝ),
      p ∈ U ∧ IsDefiningFunction A U f ∧ AnalyticOnNhd ℝ f U := by
  obtain ⟨hAo, hreg⟩ := h2 k A hA.isMin hA.precise
  obtain ⟨U₀, f₀, hU₀, hpU₀, han, hd, hfr⟩ := hreg p hp hp0
  have hC : ContDiffOn ℝ 1 f₀ U₀ := han.contDiffOn_of_completeSpace
  obtain ⟨V, hVo, hpV, hVU, hc₁, hc₂, -, -⟩ := exists_nhds_sides hU₀ hC hpU₀ (hd p hpU₀)
  have hfp : f₀ p = 0 := by
    have : p ∈ frontier A ∩ U₀ := ⟨hp, hpU₀⟩
    rw [hfr] at this
    exact this.2
  rw [hfp] at hc₁ hc₂
  have hfrV : ∀ q ∈ V, q ∈ frontier A ↔ f₀ q = 0 := by
    intro q hq
    constructor
    · intro h
      have : q ∈ frontier A ∩ U₀ := ⟨h, hVU hq⟩
      rw [hfr] at this
      exact this.2
    · intro h
      have : q ∈ {q | q ∈ U₀ ∧ f₀ q = 0} := ⟨hVU hq, h⟩
      rw [← hfr] at this
      exact this.1
  have hside : ∀ S : Set (Space k), IsPreconnected S → S ⊆ V → (∀ q ∈ S, f₀ q ≠ 0) →
      S ⊆ A ∨ S ⊆ ext A := by
    intro S hS hSV hS0
    refine hS.subset_or_subset hAo isClosed_closure.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.2 subset_closure) ?_
    intro q hq
    by_cases hqA : q ∈ A
    · exact Set.mem_union_left _ hqA
    · refine Set.mem_union_right _ ?_
      intro hqc
      have : q ∈ frontier A := by
        rw [hAo.frontier_eq]
        exact ⟨hqc, hqA⟩
      exact hS0 q hq ((hfrV q (hSV hq)).1 this)
  have hneg0 : ∀ q ∈ {q | q ∈ V ∧ f₀ q < 0}, f₀ q ≠ 0 := fun q hq => hq.2.ne
  have hpos0 : ∀ q ∈ {q | q ∈ V ∧ 0 < f₀ q}, f₀ q ≠ 0 := fun q hq => hq.2.ne'
  rcases hside _ hc₁ (fun q hq => hq.1) hneg0 with h₁ | h₁ <;>
    rcases hside _ hc₂ (fun q hq => hq.1) hpos0 with h₂ | h₂
  · -- both sides in `A`
    exfalso
    have hnull : volume (V \ A) = 0 := by
      refine measure_mono_null ?_
        (volume_zero_set hVo (hC.mono hVU) (fun q hq => hd q (hVU hq)))
      rintro q ⟨hqV, hqA⟩
      refine ⟨hqV, ?_⟩
      rcases lt_trichotomy (f₀ q) 0 with h | h | h
      · exact absurd (h₁ ⟨hqV, h⟩) hqA
      · exact h
      · exact absurd (h₂ ⟨hqV, h⟩) hqA
    have hpA : p ∈ A := by
      rw [hA.precise]
      exact subset_density1_of_isOpen hVo hnull hpV
    have : p ∈ A ∩ frontier A := ⟨hpA, hp⟩
    rw [hAo.inter_frontier_eq] at this
    exact this
  · refine ⟨V, f₀, hpV, isDefiningFunction_of_sides hAo hVo (hC.mono hVU)
      (fun q hq => hd q (hVU hq)) hfrV h₁ h₂, han.mono hVU⟩
  · refine ⟨V, fun x => -f₀ x, hpV, isDefiningFunction_of_sides hAo hVo (hC.neg.mono hVU)
      (fun q hq => ?_) (fun q hq => ?_) ?_ ?_, han.neg.mono hVU⟩
    · rw [fderiv_fun_neg, neg_ne_zero]
      exact hd q (hVU hq)
    · rw [hfrV q hq, neg_eq_zero]
    · intro q hq
      exact h₂ ⟨hq.1, neg_lt_zero.1 hq.2⟩
    · intro q hq
      exact h₁ ⟨hq.1, neg_pos.1 hq.2⟩
  · -- both sides in the exterior
    exfalso
    obtain ⟨q, hqV, hqA⟩ := mem_closure_iff.1 (frontier_subset_closure hp) V hVo hpV
    rcases lt_trichotomy (f₀ q) 0 with h | h | h
    · exact h₁ ⟨hqV, h⟩ (subset_closure hqA)
    · have : q ∈ A ∩ frontier A := ⟨hqA, (hfrV q hqV).2 h⟩
      rw [hAo.inter_frontier_eq] at this
      exact this
    · exact h₂ ⟨hqV, h⟩ (subset_closure hqA)

/-- R1: two defining functions at the same boundary point have derivatives that differ
by a positive factor. So the exterior normal does not depend on the defining function. -/
theorem IsDefiningFunction.fderiv_eq_smul {A U V : Set (Space k)} {f g : Space k → ℝ}
    (hf : IsDefiningFunction A U f) (hg : IsDefiningFunction A V g) {p : Space k}
    (hp : p ∈ frontier A) (hpU : p ∈ U) (hpV : p ∈ V) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ g p = c • fderiv ℝ f p := by
  have hfp : f p = 0 := by
    have : p ∈ frontier A ∩ U := ⟨hp, hpU⟩
    rw [hf.2.2.2.2] at this
    exact this.2
  have hgp : g p = 0 := by
    have : p ∈ frontier A ∩ V := ⟨hp, hpV⟩
    rw [hg.2.2.2.2] at this
    exact this.2
  have hgd : HasFDerivAt g (fderiv ℝ g p) p :=
    ((hg.2.1.contDiffAt (hg.1.mem_nhds hpV)).differentiableAt one_ne_zero).hasFDerivAt
  refine exists_pos_smul_of_pos (hf.2.2.1 p hpU) (hg.2.2.1 p hpV) fun v hv => ?_
  have hc : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  obtain ⟨h1, -⟩ := hf.eventually_aux hpU hfp (by simp) hc hv
  have hgV : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ V :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hg.1.mem_nhds hpV)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g (p + t • v) := by
    filter_upwards [h1, nhdsWithin_le_nhds hgV] with t ht htV
    have : p + t • v ∈ ext A ∩ V := ⟨ht, htV⟩
    rw [hg.ext_eq] at this
    exact this.2
  have hgd' : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • v) := by simpa using hgd
  exact nonneg_of_hasDerivAt (hgd'.comp_hasDerivAt (0 : ℝ) hc) (by simp [hgp]) hpos

/-- R1: the boundary of a minimizer is Lebesgue null. -/
theorem volume_frontier (h2 : Assumed_Theorem_2) {A : Set (Space k)} (hA : Standing A) :
    volume (frontier A) = 0 := by
  obtain ⟨-, hreg⟩ := h2 k A hA.isMin hA.precise
  have h1 : volume (frontier A \ {0}) = 0 := by
    apply measure_null_of_locally_null
    rintro p ⟨hp, hp0⟩
    obtain ⟨U, f, hU, hpU, han, hd, hfr⟩ := hreg p hp (fun h => hp0 (mem_singleton_iff.2 h))
    refine ⟨(frontier A \ {0}) ∩ U, inter_mem_nhdsWithin _ (hU.mem_nhds hpU), ?_⟩
    refine measure_mono_null ?_ (volume_zero_set hU han.contDiffOn_of_completeSpace hd)
    rintro q ⟨⟨hq, -⟩, hqU⟩
    have : q ∈ frontier A ∩ U := ⟨hq, hqU⟩
    rw [hfr] at this
    exact this
  have h0 : volume ({0} : Set (Space k)) = 0 := volume_singleton_zero
  refine measure_mono_null (fun q hq => ?_) (measure_union_null h1 h0)
  by_cases h : q = 0
  · exact Set.mem_union_right _ (mem_singleton_iff.2 h)
  · exact Set.mem_union_left _ ⟨hq, fun h' => h (mem_singleton_iff.1 h')⟩

/-! ## Step R2: transversal curves -/

/-- R2 at one point: a curve through a boundary point with velocity pointing outwards
leaves `A` and enters the exterior. -/
theorem IsDefiningFunction.eventually_of_deriv_pos {A U : Set (Space k)} {f : Space k → ℝ}
    (hf : IsDefiningFunction A U f) {p : Space k} (hp : p ∈ frontier A) (hpU : p ∈ U)
    {c : ℝ → Space k} {v : Space k} (hc0 : c 0 = p) (hc : HasDerivAt c v 0)
    (hv : 0 < fderiv ℝ f p v) :
    (∀ᶠ t in 𝓝[>] 0, c t ∈ ext A) ∧ (∀ᶠ t in 𝓝[<] 0, c t ∈ A) := by
  have hfp : f p = 0 := by
    have : p ∈ frontier A ∩ U := ⟨hp, hpU⟩
    rw [hf.2.2.2.2] at this
    exact this.2
  exact hf.eventually_aux hpU hfp hc0 hc hv

/-- R2, locally uniform: for the flow `c` of a continuous vector field `X` that points
outwards at `p`, the crossing time is uniform for boundary points near `p`. -/
theorem IsDefiningFunction.uniform_transversal {A U : Set (Space k)} {f : Space k → ℝ}
    (hf : IsDefiningFunction A U f) {p : Space k} (hp : p ∈ frontier A) (hpU : p ∈ U)
    {X : Space k → Space k} (hX : Continuous X) {c : Space k → ℝ → Space k}
    (hc0 : ∀ q, c q 0 = q) (hc : ∀ q t, HasDerivAt (c q) (X (c q t)) t)
    (hcont : Continuous (fun qt : Space k × ℝ => c qt.1 qt.2))
    (hv : 0 < fderiv ℝ f p (X p)) :
    ∃ V ∈ 𝓝 p, ∃ t₀ : ℝ, 0 < t₀ ∧
      ∀ q ∈ frontier A ∩ V, ∀ t ∈ Ioo 0 t₀, c q t ∈ ext A ∧ c q (-t) ∈ A := by
  have hcontg : ContinuousOn (fun q => fderiv ℝ f q (X q)) U :=
    (hf.2.1.continuousOn_fderiv_of_isOpen hf.1 le_rfl).clm_apply hX.continuousOn
  obtain ⟨W, hWdef⟩ : ∃ W, W = U ∩ (fun q => fderiv ℝ f q (X q)) ⁻¹' Ioi 0 := ⟨_, rfl⟩
  have hWo : IsOpen W := hWdef ▸ hcontg.isOpen_inter_preimage hf.1 isOpen_Ioi
  have hWU : ∀ x ∈ W, x ∈ U := by
    intro x hx
    rw [hWdef] at hx
    exact hx.1
  have hWpos : ∀ x ∈ W, 0 < fderiv ℝ f x (X x) := by
    intro x hx
    rw [hWdef] at hx
    exact mem_Ioi.1 (mem_preimage.1 hx.2)
  have hpW : p ∈ W := by
    rw [hWdef]
    exact Set.mem_inter hpU (mem_preimage.2 (mem_Ioi.2 hv))
  have hmem : (fun qt : Space k × ℝ => c qt.1 qt.2) ⁻¹' W ∈ 𝓝 (p, (0 : ℝ)) := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    show W ∈ 𝓝 (c p 0)
    rw [hc0]
    exact hWo.mem_nhds hpW
  obtain ⟨V', hV', T, hT, hVT⟩ := mem_nhds_prod_iff.1 hmem
  obtain ⟨t₀, ht₀, hball⟩ := Metric.mem_nhds_iff.1 hT
  refine ⟨V', hV', t₀, ht₀, ?_⟩
  rintro q ⟨hqF, hqV⟩ t ht
  have hin : ∀ s ∈ Ioo (-t₀) t₀, c q s ∈ W := by
    intro s hs
    have hsT : s ∈ T := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact mem_Ioo.1 hs)
    exact mem_preimage.1 (hVT (Set.mk_mem_prod hqV hsT))
  have hderiv : ∀ s ∈ Ioo (-t₀) t₀,
      HasDerivAt (fun s => f (c q s)) (fderiv ℝ f (c q s) (X (c q s))) s := by
    intro s hs
    have hsU := hWU _ (hin s hs)
    have hfd : HasFDerivAt f (fderiv ℝ f (c q s)) (c q s) :=
      ((hf.2.1.contDiffAt (hf.1.mem_nhds hsU)).differentiableAt one_ne_zero).hasFDerivAt
    exact hfd.comp_hasDerivAt s (hc q s)
  have hmono : StrictMonoOn (fun s => f (c q s)) (Ioo (-t₀) t₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Ioo] at hs
    rw [(hderiv s hs).deriv]
    exact hWpos _ (hin s hs)
  have ht' := mem_Ioo.1 ht
  have h0 : (0 : ℝ) ∈ Ioo (-t₀) t₀ := mem_Ioo.2 ⟨by linarith, ht₀⟩
  have htI : t ∈ Ioo (-t₀) t₀ := mem_Ioo.2 ⟨by linarith, ht'.2⟩
  have hmtI : -t ∈ Ioo (-t₀) t₀ := mem_Ioo.2 ⟨by linarith, by linarith⟩
  have hqU : q ∈ U := by
    have := hWU _ (hin 0 h0)
    rwa [hc0] at this
  have hfq : f (c q 0) = 0 := by
    rw [hc0]
    have : q ∈ frontier A ∩ U := ⟨hqF, hqU⟩
    rw [hf.2.2.2.2] at this
    exact this.2
  constructor
  · have hlt : f (c q 0) < f (c q t) := hmono h0 htI ht'.1
    rw [hfq] at hlt
    have : c q t ∈ {x | x ∈ U ∧ 0 < f x} := ⟨hWU _ (hin t htI), hlt⟩
    rw [← hf.ext_eq] at this
    exact this.1
  · have hlt : f (c q (-t)) < f (c q 0) := hmono hmtI h0 (by linarith)
    rw [hfq] at hlt
    have : c q (-t) ∈ {x | x ∈ U ∧ f x < 0} := ⟨hWU _ (hin (-t) hmtI), hlt⟩
    rw [← hf.2.2.2.1] at this
    exact this.1

/-! ## Step R3: linear changes of variable -/

/-- R3: a defining function is carried by a linear change of variable. -/
theorem IsDefiningFunction.comp_equiv {A U : Set (Space k)} {f : Space k → ℝ}
    (hf : IsDefiningFunction A U f) (L : Space k ≃L[ℝ] Space k) :
    IsDefiningFunction (L '' A) (L '' U) (f ∘ L.symm) := by
  obtain ⟨hU, hC, hd, hA, hF⟩ := hf
  have himg : ∀ S : Set (Space k), L '' S = L.symm ⁻¹' S := fun S => L.image_eq_preimage_symm S
  have hfr : frontier (L '' A) = L.symm ⁻¹' frontier A := by
    rw [himg]
    exact (L.symm.toHomeomorph.preimage_frontier A).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [himg]
    exact hU.preimage L.symm.continuous
  · rw [himg]
    exact hC.comp_continuousLinearMap (L.symm : Space k →L[ℝ] Space k)
  · intro q hq
    rw [himg] at hq
    rw [L.symm.comp_right_fderiv]
    intro h
    apply hd _ hq
    refine ContinuousLinearMap.ext fun v => ?_
    have := congrArg (fun φ : Space k →L[ℝ] ℝ => φ (L v)) h
    simpa using this
  · ext q
    have := Set.ext_iff.1 hA (L.symm q)
    simp only [himg, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
      at this ⊢
    exact this
  · rw [hfr]
    ext q
    have := Set.ext_iff.1 hF (L.symm q)
    simp only [himg, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
      at this ⊢
    exact this

theorem fderiv_comp_equiv {U : Set (Space k)} {f : Space k → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (L : Space k ≃L[ℝ] Space k) {p : Space k} (hp : p ∈ U)
    (v : Space k) : fderiv ℝ (f ∘ L.symm) (L p) (L v) = fderiv ℝ f p v := by
  rw [L.symm.comp_right_fderiv]
  simp

/-- A linear symmetry of `A` fixing `p` and reversing `v` kills the derivative along `v`. -/
private theorem fderiv_eq_zero_of_symm {A U : Set (Space k)} {f : Space k → ℝ}
    (hf : IsDefiningFunction A U f) {p : Space k} (hp : p ∈ frontier A) (hpU : p ∈ U)
    (L : Space k ≃L[ℝ] Space k) (hLA : L '' A = A) (hLp : L p = p) {v : Space k}
    (hLv : L v = -v) : fderiv ℝ f p v = 0 := by
  have hg := hf.comp_equiv L
  rw [hLA] at hg
  have hpLU : p ∈ L '' U := ⟨p, hpU, hLp⟩
  obtain ⟨c, hc, hcd⟩ := hf.fderiv_eq_smul hg hp hpU hpLU
  have h1 := fderiv_comp_equiv hf.1 hf.2.1 L hpU v
  rw [hLp, hLv, hcd, map_neg] at h1
  have h2 : -(c * fderiv ℝ f p v) = fderiv ℝ f p v := h1
  have h3 : (1 + c) * fderiv ℝ f p v = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · exact h

/-- R3: on the hyperplane `x₁ = 0` the normal of an `n`-symmetric set has no component
along `e₁`. -/
theorem fderiv_e₁_eq_zero {A U : Set (Space k)} {f : Space k → ℝ} (hA : IsNSymm A)
    (hf : IsDefiningFunction A U f) {p : Space k} (hp : p ∈ frontier A) (hpU : p ∈ U)
    (h0 : p.1.re = 0) : fderiv ℝ f p e₁ = 0 := by
  obtain ⟨L, hL⟩ := exists_cle_refl₁ (k := k)
  refine fderiv_eq_zero_of_symm hf hp hpU L ?_ ?_ ?_
  · ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hL]
      exact (hA.1 y).1 hy
    · intro hz
      refine ⟨refl₁ z, (hA.1 z).1 hz, ?_⟩
      rw [hL]
      simp [refl₁]
  · rw [hL]
    show (-(conj p.1), p.2) = p
    exact Prod.ext (Complex.ext (by simp [h0]) (by simp)) rfl
  · rw [hL]
    simp [refl₁, e₁]

theorem fderiv_e₂_eq_zero {A U : Set (Space k)} {f : Space k → ℝ} (hA : IsNSymm A)
    (hf : IsDefiningFunction A U f) {p : Space k} (hp : p ∈ frontier A) (hpU : p ∈ U)
    (h0 : p.1.im = 0) : fderiv ℝ f p e₂ = 0 := by
  obtain ⟨L, hL⟩ := exists_cle_refl₂ (k := k)
  refine fderiv_eq_zero_of_symm hf hp hpU L ?_ ?_ ?_
  · ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hL]
      exact (hA.2.1 y).1 hy
    · intro hz
      refine ⟨refl₂ z, (hA.2.1 z).1 hz, ?_⟩
      rw [hL]
      simp [refl₂]
  · rw [hL]
    show (conj p.1, p.2) = p
    exact Prod.ext (Complex.ext (by simp) (by simp [h0])) rfl
  · rw [hL]
    simp [refl₂, e₂]

theorem fderiv_eY_eq_zero {A U : Set (Space k)} {f : Space k → ℝ} (hA : IsNSymm A)
    (hf : IsDefiningFunction A U f) {p : Space k} (hp : p ∈ frontier A) (hpU : p ∈ U)
    (j : Fin k) (h0 : p.2 j = 0) : fderiv ℝ f p (eY j) = 0 := by
  obtain ⟨L, hL⟩ := exists_cle_reflY (k := k) j
  have hinv : ∀ z : Space k, reflY j (reflY j z) = z := by
    intro z
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases h : i = j
    · subst h
      simp [reflY, flip]
    · simp [reflY, flip]
  refine fderiv_eq_zero_of_symm hf hp hpU L ?_ ?_ ?_
  · ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hL]
      exact (hA.2.2 j y).1 hy
    · intro hz
      refine ⟨reflY j z, (hA.2.2 j z).1 hz, ?_⟩
      rw [hL]
      exact hinv z
  · rw [hL]
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases h : i = j
    · subst h
      simp [reflY, flip, h0]
    · simp [reflY, flip, Function.update_of_ne h]
  · rw [hL]
    refine Prod.ext (by simp [reflY, eY]) (funext fun i => ?_)
    by_cases h : i = j
    · subst h
      simp [reflY, eY, flip]
    · simp [reflY, eY, flip, h]

/-! ## Steps R4 and R5 -/

/-- R4: the origin is not a regular boundary point of an `n`-symmetric set. -/
theorem zero_notMem_frontier {A U : Set (Space k)} {f : Space k → ℝ} (hA : IsNSymm A)
    (hf : IsDefiningFunction A U f) (h0 : (0 : Space k) ∈ U) :
    (0 : Space k) ∉ frontier A := by
  intro h0F
  have h1 := fderiv_e₁_eq_zero hA hf h0F h0 (by simp)
  have h2 := fderiv_e₂_eq_zero hA hf h0F h0 (by simp)
  have h3 : ∀ j, fderiv ℝ f 0 (eY j) = 0 := fun j => fderiv_eY_eq_zero hA hf h0F h0 j (by simp)
  apply hf.2.2.1 0 h0
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1.re • e₁ + v.1.im • e₂ + ∑ j, v.2 j • eY j := by
    refine Prod.ext ?_ ?_
    · simp only [e₁, e₂, eY, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero,
        Finset.sum_const_zero, add_zero]
      rw [Complex.real_smul, Complex.real_smul, mul_one]
      exact (Complex.re_add_im v.1).symm
    · funext i
      simp [e₁, e₂, eY, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hv, map_add, map_add, map_sum, map_smul, map_smul, h1, h2]
  simp [h3]

/-- R5: an open set that is its own precise representative and has no boundary point
other than the origin is empty or the whole space. -/
theorem eq_empty_or_univ {A : Set (Space k)} (hA : IsOpen A) (hprec : A = density1 A)
    (h : frontier A ⊆ {0}) : A = ∅ ∨ A = univ := by
  have hrank : 1 < Module.rank ℝ (Space k) := by
    rw [← Module.finrank_eq_rank, Module.finrank_prod, Complex.finrank_real_complex,
      Module.finrank_fin_fun]
    norm_cast
    omega
  have hconn := (isConnected_compl_singleton_of_one_lt_rank hrank (0 : Space k)).isPreconnected
  have hsub : ({0}ᶜ : Set (Space k)) ⊆ A ∪ ext A := by
    intro q hq
    by_cases hqA : q ∈ A
    · exact Set.mem_union_left _ hqA
    · refine Set.mem_union_right _ fun hqc => hq (h ?_)
      rw [hA.frontier_eq]
      exact ⟨hqc, hqA⟩
  have h0 := volume_singleton_zero (k := k)
  rcases hconn.subset_or_subset hA isClosed_closure.isOpen_compl
    (Set.disjoint_compl_right_iff_subset.2 subset_closure) hsub with hS | hS
  · right
    rw [hprec]
    refine eq_univ_of_univ_subset (subset_density1_of_isOpen isOpen_univ (measure_mono_null ?_ h0))
    rintro q ⟨-, hqA⟩
    by_contra hq
    exact hqA (hS hq)
  · left
    have hdisj := disjoint_density1_of_isOpen isOpen_univ (A := A) (measure_mono_null ?_ h0)
    · rw [hprec]
      exact eq_empty_iff_forall_notMem.2 fun q hq => Set.disjoint_left.1 hdisj hq (mem_univ q)
    · rintro q ⟨hqA, -⟩
      by_contra hq
      exact hS hq (subset_closure hqA)

end DoubleArc

import DoubleArcRigidity.Density

/-!
# The reflections, the rotations and the exchange of coordinates

The maps behind step R3, and the symmetry part of step R0.

Each of the maps `refl₁`, `refl₂`, `reflY j`, `rot t` of `Space k` is given by a
continuous linear equivalence, preserves `dot` and Lebesgue measure, and commutes with
`density1`. The quarter turn is one of the rotations, and the exchange of the first two
coordinates is its composition with `refl₁`.

Route.
* On `ℂ`: `Complex.conjLIE`, `LinearIsometryEquiv.neg`, `rotation (Circle.exp t)` and
  `LinearIsometryEquiv.measurePreserving`. On `Fin k → ℝ`: `flip j` changes one
  coordinate by `x ↦ -x`, and `MeasureTheory.volume_preserving_pi` applies. The volume
  of `Space k` is the product measure: `MeasurePreserving.prod`.
* `density1_image_*`: apply `density1_image` of `Density.lean` to the map as a
  measurable equivalence.
* `isNSymm_density1`: `z ∈ A ↔ S z ∈ A` for an involution `S` says `S '' A = A`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-! ## Generic helpers -/

private lemma measurePreserving_prodMap' {f : ℂ → ℂ} {g : (Fin k → ℝ) → (Fin k → ℝ)}
    (hf : MeasurePreserving f volume volume) (hg : MeasurePreserving g volume volume) :
    MeasurePreserving (fun z : Space k => (f z.1, g z.2)) volume volume :=
  hf.prod hg

private lemma density1_image_of_cle (f : Space k → Space k) (L : Space k ≃L[ℝ] Space k)
    (hL : ∀ z, L z = f z) (hdot : ∀ z w, dot (f z) (f w) = dot z w)
    (hvol : MeasurePreserving f volume volume) (A : Set (Space k)) :
    density1 (f '' A) = f '' density1 A := by
  have hf : f = (L : Space k → Space k) := funext fun z => (hL z).symm
  subst hf
  exact density1_image A L.toHomeomorph.toMeasurableEquiv
    (fun z w => by
      show dot (L w - L z) (L w - L z) = _
      rw [← map_sub, hdot])
    hvol

private def flipCLE (j : Fin k) : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    if i = j then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv
    else ContinuousLinearEquiv.refl ℝ ℝ

private lemma flipCLE_apply (j : Fin k) (y : Fin k → ℝ) : flipCLE j y = flip j y := by
  funext i
  by_cases h : i = j
  · subst h; simp [flipCLE, flip]
  · simp [flipCLE, flip, h]

private lemma measurePreserving_flip (j : Fin k) :
    MeasurePreserving (flip j) volume volume := by
  have : flip j = fun (y : Fin k → ℝ) (i : Fin k) =>
      (if i = j then (fun x : ℝ => -x) else id) (y i) := by
    funext y i
    by_cases h : i = j
    · subst h; simp [flip]
    · simp [flip, h]
  rw [this]
  refine volume_preserving_pi fun i => ?_
  by_cases h : i = j
  · simp only [h, ite_true]
    have := (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving
    simpa [LinearIsometryEquiv.coe_neg] using this
  · simp only [h, ite_false]
    exact MeasurePreserving.id _

/-! ## `refl₁` -/

theorem exists_cle_refl₁ : ∃ L : Space k ≃L[ℝ] Space k, ∀ z, L z = refl₁ z := by
  refine ⟨(Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)).toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ _), fun z => ?_⟩
  simp [refl₁]

theorem dot_refl₁ (z w : Space k) : dot (refl₁ z) (refl₁ w) = dot z w := by
  simp only [dot, refl₁, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  ring

theorem measurePreserving_refl₁ :
    MeasurePreserving (refl₁ : Space k → Space k) volume volume := by
  have h : MeasurePreserving (fun x : ℂ => -(conj x)) volume volume := by
    have := (Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ (E := ℂ))).measurePreserving
    convert this using 1
    funext x
    simp
  exact measurePreserving_prodMap' h (MeasurePreserving.id _)

theorem density1_image_refl₁ (A : Set (Space k)) :
    density1 (refl₁ '' A) = refl₁ '' density1 A := by
  obtain ⟨L, hL⟩ := exists_cle_refl₁ (k := k)
  exact density1_image_of_cle _ L hL dot_refl₁ measurePreserving_refl₁ A

/-! ## `refl₂` -/

theorem exists_cle_refl₂ : ∃ L : Space k ≃L[ℝ] Space k, ∀ z, L z = refl₂ z := by
  refine ⟨Complex.conjLIE.toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ _), fun z => ?_⟩
  simp [refl₂]

theorem dot_refl₂ (z w : Space k) : dot (refl₂ z) (refl₂ w) = dot z w := by
  simp only [dot, refl₂, Complex.conj_re, Complex.conj_im]
  ring

theorem measurePreserving_refl₂ :
    MeasurePreserving (refl₂ : Space k → Space k) volume volume := by
  have h : MeasurePreserving (fun x : ℂ => conj x) volume volume := by
    have := Complex.conjLIE.measurePreserving
    convert this using 1
    funext x
    simp
  exact measurePreserving_prodMap' h (MeasurePreserving.id _)

theorem density1_image_refl₂ (A : Set (Space k)) :
    density1 (refl₂ '' A) = refl₂ '' density1 A := by
  obtain ⟨L, hL⟩ := exists_cle_refl₂ (k := k)
  exact density1_image_of_cle _ L hL dot_refl₂ measurePreserving_refl₂ A

/-! ## `reflY j` -/

theorem exists_cle_reflY (j : Fin k) : ∃ L : Space k ≃L[ℝ] Space k, ∀ z, L z = reflY j z := by
  refine ⟨(ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (flipCLE j), fun z => ?_⟩
  simp [reflY, flipCLE_apply]

theorem dot_reflY (j : Fin k) (z w : Space k) : dot (reflY j z) (reflY j w) = dot z w := by
  simp only [dot, reflY]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst h; simp [flip]
  · simp [flip, Function.update_of_ne h]

theorem measurePreserving_reflY (j : Fin k) :
    MeasurePreserving (reflY j : Space k → Space k) volume volume := by
  exact measurePreserving_prodMap' (MeasurePreserving.id _) (measurePreserving_flip j)

theorem density1_image_reflY (j : Fin k) (A : Set (Space k)) :
    density1 (reflY j '' A) = reflY j '' density1 A := by
  obtain ⟨L, hL⟩ := exists_cle_reflY (k := k) j
  exact density1_image_of_cle _ L hL (dot_reflY j) (measurePreserving_reflY j) A

/-! ## `rot t` -/

theorem exists_cle_rot (t : ℝ) : ∃ L : Space k ≃L[ℝ] Space k, ∀ z, L z = rot t z := by
  refine ⟨(rotation (Circle.exp t)).toContinuousLinearEquiv.prodCongr
    (ContinuousLinearEquiv.refl ℝ _), fun z => ?_⟩
  simp [rot, rotation_apply, Circle.coe_exp]

theorem dot_rot (t : ℝ) (z w : Space k) : dot (rot t z) (rot t w) = dot z w := by
  simp only [dot, rot, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  have := Real.sin_sq_add_cos_sq t
  linear_combination (z.1.re * w.1.re + z.1.im * w.1.im) * this

theorem measurePreserving_rot (t : ℝ) :
    MeasurePreserving (rot t : Space k → Space k) volume volume := by
  have h : MeasurePreserving (fun x : ℂ => Complex.exp ((t : ℂ) * Complex.I) * x)
      volume volume := by
    have := (rotation (Circle.exp t)).measurePreserving
    convert this using 1
    funext x
    simp [rotation_apply, Circle.coe_exp]
  exact measurePreserving_prodMap' h (MeasurePreserving.id _)

theorem density1_image_rot (t : ℝ) (A : Set (Space k)) :
    density1 (rot t '' A) = rot t '' density1 A := by
  obtain ⟨L, hL⟩ := exists_cle_rot (k := k) t
  exact density1_image_of_cle _ L hL (dot_rot t) (measurePreserving_rot t) A

/-! ## The quarter turn and the exchange of coordinates -/

theorem quarterTurn_eq_rot (z : Space k) : quarterTurn z = rot (-(π / 2)) z := by
  have h : Complex.exp (((-(π / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [show (((-(π / 2) : ℝ) : ℂ)) = -(π : ℂ) / 2 by push_cast; ring]
    exact Complex.exp_neg_pi_div_two_mul_I
  simp only [quarterTurn, rot, h]

theorem swap_eq (z : Space k) : swap z = quarterTurn (refl₁ z) := by
  simp only [swap, quarterTurn, refl₁]
  congr 1
  ring

/-! ## Symmetric sets -/

private lemma symm_density1_of_involutive {f : Space k → Space k} {A : Set (Space k)}
    (hinv : Function.Involutive f) (hA : ∀ z, z ∈ A ↔ f z ∈ A)
    (himg : ∀ B : Set (Space k), density1 (f '' B) = f '' density1 B) :
    ∀ z, z ∈ density1 A ↔ f z ∈ density1 A := by
  have e : f '' A = A := by
    rw [hinv.image_eq_preimage_symm]
    ext z
    rw [Set.mem_preimage]
    exact (hA z).symm
  have := himg A
  rw [e, hinv.image_eq_preimage_symm] at this
  intro z
  conv_lhs => rw [this]
  rfl

private lemma reflY_involutive (j : Fin k) : Function.Involutive (reflY (k := k) j) := by
  intro z
  refine Prod.ext rfl ?_
  funext i
  by_cases h : i = j
  · subst h; simp [reflY, flip]
  · simp [reflY, flip]

/-- The precise representative of an `n`-symmetric set is `n`-symmetric. -/
theorem isNSymm_density1 {A : Set (Space k)} (hA : IsNSymm A) : IsNSymm (density1 A) := by
  obtain ⟨h1, h2, h3⟩ := hA
  refine ⟨?_, ?_, ?_⟩
  · exact symm_density1_of_involutive (f := refl₁) (fun z => by simp [refl₁]) h1
      density1_image_refl₁
  · exact symm_density1_of_involutive (f := refl₂) (fun z => by simp [refl₂]) h2
      density1_image_refl₂
  · intro j
    exact symm_density1_of_involutive (f := reflY j) (reflY_involutive j) (h3 j)
      (density1_image_reflY j)

end DoubleArc

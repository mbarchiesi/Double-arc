import DoubleArcRigidity.Defs2
import DoubleArcRigidity.Fibres
import DoubleArcRigidity.Local

/-!
# Step 4: `E = F` or `E = R(F)`, and the transfer of the alternatives

Steps T9, T10, T11. The paper gives no argument for the last line of the
proof ("In the first case `E = F`, while in the second case `E = R(F)`") and proves the
alternatives for `F` only; the arguments are here.

Route.
* `axis_alternative` (T9). For `p = (r, y) ∈ Omega E` the quadrant section has measure
  in `(0, π/2)` (`beta_eq_volume_quadSection`), so it is nonempty and contains `pt r 0 y`
  or `pt r (π/2) y` (`hend`); not both, since it is order-connected (`hord`) and would
  be all of `[0, π/2]`. The sets of `p ∈ Omega E` with `pt p.1 0 p.2 ∈ E`, resp. with
  `pt p.1 (π/2) p.2 ∈ E`, are relatively open, disjoint and cover the preconnected set
  `Omega E`, so one of them is empty.
* `eq_Fset_of_axis_re` (T10). By `ae_eq_of_fibres` it is enough to compare the fibres
  of `E` and of `Fmu E` over every `(r, y)` with `r > 0`; then
  `E = density1 E = density1 (Fmu E)` by `density1_congr_ae`. If `(r, y) ∈ Omega E`: the
  quadrant section of `E` is order-connected, relatively open in `[0, π/2]`, contains
  `0` and not `π/2`, and has measure `β = beta E r y`, so it is `[0, β)`; on
  `[0, π/2]`, `θ < β` is `arccos |cos θ| < β`, which is `pt r θ y ∈ Fmu E`
  (`pt_mem_Fmu_iff`); the other quadrants follow by the reflections. If
  `(r, y) ∉ Omega E`, then `β = 0` or `β = π/2` (`beta_nonneg`, `beta_le`), the fibre of
  `E` is null or conull in `[0, 2π)`, and so is the fibre of `Fmu E`; extend to all
  angles by periodicity.
* `eq_quarterTurn_Fset_of_axis_im`: the same with `(π/2 - β, π/2]` and
  `arccos |sin θ| < β`; `pt r θ y ∈ quarterTurn '' Fmu E` iff
  `pt r (θ + π/2) y ∈ Fmu E`; and `density1_image_rot` with `quarterTurn_eq_rot`.
* `Omega_quarterTurn`: the fibre of `quarterTurn '' A` is the fibre of `A` shifted by
  `π/2`, and the fibres are `2π`-periodic.
* `alternativeII_quarterTurn` (T11): `quarterTurn '' A = swap '' A` for an
  `n`-symmetric `A` (`swap_eq`), and `swap` maps the open quadrant onto itself,
  commutes with `proj`, is the restriction of a continuous linear equivalence (compose
  `exists_cle_refl₁` and `exists_cle_rot`), and satisfies `rotField_swap`; carry the
  defining functions with `IsDefiningFunction.comp_equiv` and `fderiv_comp_equiv`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-! ## Helpers -/

private lemma continuous_pt₃' {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    {h : α → Fin k → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun q => pt (f q) (g q) (h q)) := by
  unfold pt; fun_prop

private lemma pt_re' (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.re = r * Real.cos θ := by
  simp [pt, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma pt_im' (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.im = r * Real.sin θ := by
  simp [pt, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma pt_eq_mk (r θ : ℝ) (y : Fin k → ℝ) :
    pt r θ y = ((⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ), y) :=
  Prod.ext (Complex.ext (pt_re' r θ y) (pt_im' r θ y)) rfl

private lemma pt_add_two_pi' (r θ : ℝ) (y : Fin k → ℝ) : pt r (θ + 2 * π) y = pt r θ y := by
  rw [pt_eq_mk, pt_eq_mk, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma mem_quadSection' {A : Set (Space k)} {r θ : ℝ} {y : Fin k → ℝ} :
    θ ∈ quadSection A r y ↔ θ ∈ Icc 0 (π / 2) ∧ pt r θ y ∈ A := Iff.rfl

private lemma quadSection_eq' (A : Set (Space k)) (r : ℝ) (y : Fin k → ℝ) :
    quadSection A r y = (fun θ => pt r θ y) ⁻¹' A ∩ Icc 0 (π / 2) := by
  ext θ
  rw [mem_quadSection', mem_inter_iff, mem_preimage]
  exact and_comm

private lemma arccos_abs_sin' {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) :
    Real.arccos |Real.sin θ| = π / 2 - θ := by
  have hπ := Real.pi_pos
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)),
    ← Real.cos_pi_div_two_sub, Real.arccos_cos (by linarith) (by linarith)]

private lemma cos_arccos_abs_cos (θ : ℝ) :
    Real.cos (Real.arccos |Real.cos θ|) = |Real.cos θ| :=
  Real.cos_arccos (by linarith [abs_nonneg (Real.cos θ)]) (Real.abs_cos_le_one θ)

private lemma sin_arccos_abs_cos (θ : ℝ) :
    Real.sin (Real.arccos |Real.cos θ|) = |Real.sin θ| := by
  rw [Real.sin_arccos, sq_abs, ← Real.sin_sq, Real.sqrt_sq_eq_abs]

/-- An `n`-symmetric set is determined by its part in the closed quadrant. -/
private lemma mem_iff_abs {A : Set (Space k)} (hsymm : IsNSymm A) (z : Space k) :
    z ∈ A ↔ ((⟨|z.1.re|, |z.1.im|⟩ : ℂ), z.2) ∈ A := by
  rcases le_or_gt 0 z.1.re with h1 | h1 <;> rcases le_or_gt 0 z.1.im with h2 | h2
  · have : ((⟨|z.1.re|, |z.1.im|⟩ : ℂ), z.2) = z :=
      Prod.ext (Complex.ext (by simp [abs_of_nonneg h1]) (by simp [abs_of_nonneg h2])) rfl
    rw [this]
  · have : ((⟨|z.1.re|, |z.1.im|⟩ : ℂ), z.2) = (conj z.1, z.2) :=
      Prod.ext (Complex.ext (by simp [abs_of_nonneg h1]) (by simp [abs_of_neg h2])) rfl
    rw [this]
    exact hsymm.2.1 z
  · have : ((⟨|z.1.re|, |z.1.im|⟩ : ℂ), z.2) = (-(conj z.1), z.2) :=
      Prod.ext (Complex.ext (by simp [abs_of_neg h1]) (by simp [abs_of_nonneg h2])) rfl
    rw [this]
    exact hsymm.1 z
  · have : ((⟨|z.1.re|, |z.1.im|⟩ : ℂ), z.2) = (-(conj (conj z.1, z.2).1), (conj z.1, z.2).2) :=
      Prod.ext (Complex.ext (by simp [abs_of_neg h1]) (by simp [abs_of_neg h2])) rfl
    rw [this]
    exact (hsymm.2.1 z).trans (hsymm.1 _)

/-- On a circular fibre of an `n`-symmetric set, the angle `θ` may be replaced by the
angle `arccos |cos θ| ∈ [0, π/2]`. -/
private lemma pt_mem_iff_fold {A : Set (Space k)} (hsymm : IsNSymm A) {r : ℝ} (hr : 0 ≤ r)
    (θ : ℝ) (y : Fin k → ℝ) :
    pt r θ y ∈ A ↔ pt r (Real.arccos |Real.cos θ|) y ∈ A := by
  rw [mem_iff_abs hsymm (pt r θ y)]
  have : pt r (Real.arccos |Real.cos θ|) y =
      ((⟨|(pt r θ y).1.re|, |(pt r θ y).1.im|⟩ : ℂ), (pt r θ y).2) := by
    rw [pt_eq_mk, pt_re', pt_im', cos_arccos_abs_cos, sin_arccos_abs_cos, abs_mul, abs_mul,
      abs_of_nonneg hr]
    rfl
  rw [this]

private lemma volume_preimage_sub_const' (c : ℝ) (A : Set ℝ) :
    volume ((fun θ => θ - c) ⁻¹' A) = volume A := by
  simp [sub_eq_add_neg]

private lemma volume_preimage_const_sub' (c : ℝ) (A : Set ℝ) :
    volume ((fun θ => c - θ) ⁻¹' A) = volume A := by
  have : (fun θ => c - θ) ⁻¹' A = Neg.neg ⁻¹' ((fun h => h + c) ⁻¹' A) := by
    ext θ; simp [neg_add_eq_sub]
  rw [this, Measure.measure_preimage_neg, measure_preimage_add_right]

private lemma volume_inter_Ico_split' {S : Set ℝ} (hS : MeasurableSet S) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    volume (S ∩ Ico a c) = volume (S ∩ Ico a b) + volume (S ∩ Ico b c) := by
  rw [← Ico_union_Ico_eq_Ico hab hbc, inter_union_distrib_left,
    measure_union (Disjoint.mono inter_subset_right inter_subset_right Ico_disjoint_Ico_same)
      (hS.inter measurableSet_Ico)]

/-- A `2π`-periodic set of angles null on `[0, 2π)` is null. -/
private lemma ae_notMem_of_periodic' {S : Set ℝ}
    (hper : Function.Periodic (fun θ => θ ∈ S) (2 * π))
    (h0 : volume (S ∩ Ico 0 (2 * π)) = 0) : ∀ᵐ θ : ℝ, θ ∉ S := by
  have hp : (0:ℝ) < 2 * π := Real.two_pi_pos
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ n : ℤ, (fun θ => θ - n * (2 * π)) ⁻¹' (S ∩ Ico 0 (2 * π)))
    (fun θ hθ => ?_)
    (measure_iUnion_null fun n => by rw [volume_preimage_sub_const']; exact h0)
  have hθ' : θ ∈ S := not_not.1 hθ
  refine mem_iUnion.2 ⟨toIcoDiv hp 0 θ, ?_, ?_⟩
  · exact cast (hper.sub_int_mul_eq (x := θ) (toIcoDiv hp 0 θ)).symm hθ'
  · have h := toIcoMod_mem_Ico hp 0 θ
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at h
    exact h

/-- The measure of a `2π`-periodic set on a period does not depend on the period. -/
private lemma volume_shift_periodic {S : Set ℝ} (hS : MeasurableSet S)
    (hper : ∀ θ, θ + 2 * π ∈ S ↔ θ ∈ S) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2 * π) :
    volume ((fun θ => θ + a) ⁻¹' S ∩ Ico 0 (2 * π)) = volume (S ∩ Ico 0 (2 * π)) := by
  have h1 : (fun θ => θ + a) ⁻¹' S ∩ Ico 0 (2 * π) =
      (fun θ => θ + a) ⁻¹' (S ∩ Ico a (2 * π + a)) := by
    ext θ
    simp only [mem_inter_iff, mem_preimage, mem_Ico]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
  have h2 : S ∩ Ico (2 * π) (2 * π + a) = (fun θ => θ - 2 * π) ⁻¹' (S ∩ Ico 0 a) := by
    ext θ
    have hθ := hper (θ - 2 * π)
    rw [sub_add_cancel] at hθ
    simp only [mem_inter_iff, mem_preimage, mem_Ico, hθ]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
  rw [h1, measure_preimage_add_right,
    volume_inter_Ico_split' hS ha (by linarith : 2 * π ≤ 2 * π + a), h2,
    volume_preimage_sub_const', volume_inter_Ico_split' hS ha0 ha, add_comm]

/-- A relatively open order-connected subset of `[0, a]` containing `0` and not `a` is
`[0, m)`, where `m` is its measure. -/
private lemma eq_Ico_of_ordConnected {O : Set ℝ} (hO : IsOpen O) {a : ℝ} (ha0 : 0 ≤ a)
    (hord : (O ∩ Icc 0 a).OrdConnected) (h0 : (0:ℝ) ∈ O) (ha : a ∉ O) :
    O ∩ Icc 0 a = Ico 0 (volume (O ∩ Icc 0 a)).toReal := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = O ∩ Icc 0 a := ⟨_, rfl⟩
  rw [← hQ]
  rw [← hQ] at hord
  have hmem : ∀ θ, θ ∈ Q ↔ θ ∈ O ∧ 0 ≤ θ ∧ θ ≤ a := fun θ => by
    rw [hQ, mem_inter_iff, mem_Icc]
  have hQ0 : (0:ℝ) ∈ Q := (hmem 0).2 ⟨h0, le_refl 0, ha0⟩
  have hbdd : BddAbove Q := ⟨a, fun θ hθ => ((hmem θ).1 hθ).2.2⟩
  obtain ⟨c, hc⟩ : ∃ c, c = sSup Q := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact le_csSup hbdd hQ0
  have hQc : Q = Ico 0 c := by
    ext θ
    rw [mem_Ico]
    constructor
    · intro hθ
      obtain ⟨hθO, hθ0, hθa⟩ := (hmem θ).1 hθ
      refine ⟨hθ0, ?_⟩
      have hθa' : θ < a := lt_of_le_of_ne hθa (fun h => ha (h ▸ hθO))
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO θ hθO
      have hm1 : min (ε / 2) (a - θ) ≤ ε / 2 := min_le_left _ _
      have hm2 : min (ε / 2) (a - θ) ≤ a - θ := min_le_right _ _
      have hm0 : 0 < min (ε / 2) (a - θ) := lt_min (by linarith) (by linarith)
      have htQ : θ + min (ε / 2) (a - θ) ∈ Q := by
        refine (hmem _).2 ⟨hball ?_, by linarith, by linarith⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith
      have := le_csSup hbdd htQ
      rw [← hc] at this
      linarith
    · rintro ⟨h0θ, hθc⟩
      rw [hc] at hθc
      obtain ⟨q, hq, hθq⟩ := exists_lt_of_lt_csSup ⟨0, hQ0⟩ hθc
      exact hord.out hQ0 hq (mem_Icc.2 ⟨h0θ, hθq.le⟩)
  rw [hQc, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hc0]

/-- On `Ω`, exactly one of the two axis points lies in `E`. -/
private lemma axis_xor {E : Set (Space k)} (hmeas : MeasurableSet E) (hsymm : IsNSymm E)
    (hord : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection E r y).OrdConnected)
    (hend : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection E r y).Nonempty →
      pt r 0 y ∈ E ∨ pt r (π / 2) y ∈ E)
    {p : ℝ × (Fin k → ℝ)} (hp : p ∈ Omega E) :
    (pt p.1 0 p.2 ∈ E ∨ pt p.1 (π / 2) p.2 ∈ E) ∧
      ¬(pt p.1 0 p.2 ∈ E ∧ pt p.1 (π / 2) p.2 ∈ E) := by
  have hp' : 0 < p.1 ∧ 0 < beta E p.1 p.2 ∧ beta E p.1 p.2 < π / 2 := hp
  have hπ := Real.pi_pos
  have hβ := beta_eq_volume_quadSection hmeas hsymm p.1 p.2
  refine ⟨hend p.1 hp'.1 p.2 ?_, ?_⟩
  · apply nonempty_of_measure_ne_zero (μ := volume)
    intro h0
    rw [h0, ENNReal.toReal_zero] at hβ
    linarith [hp'.2.1]
  · rintro ⟨h0, h1⟩
    have hsub : Icc 0 (π / 2) ⊆ quadSection E p.1 p.2 :=
      (hord p.1 hp'.1 p.2).out (mem_quadSection'.2 ⟨left_mem_Icc.2 (by positivity), h0⟩)
        (mem_quadSection'.2 ⟨right_mem_Icc.2 (by positivity), h1⟩)
    have heq : quadSection E p.1 p.2 = Icc 0 (π / 2) :=
      Subset.antisymm (fun θ hθ => (mem_quadSection'.1 hθ).1) hsub
    rw [heq, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity)] at hβ
    linarith [hp'.2.2]

/-! ## T9 -/

/-- T9: on `Ω`, the same axis point is occupied on every fibre. -/
theorem axis_alternative {E : Set (Space k)} (hopen : IsOpen E) (hmeas : MeasurableSet E)
    (hsymm : IsNSymm E)
    (hord : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection E r y).OrdConnected)
    (hend : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection E r y).Nonempty →
      pt r 0 y ∈ E ∨ pt r (π / 2) y ∈ E)
    (hconn : IsPreconnected (Omega E)) :
    (∀ p ∈ Omega E, pt p.1 0 p.2 ∈ E ∧ pt p.1 (π / 2) p.2 ∉ E) ∨
      (∀ p ∈ Omega E, pt p.1 0 p.2 ∉ E ∧ pt p.1 (π / 2) p.2 ∈ E) := by
  have hxor := fun {p : ℝ × (Fin k → ℝ)} (hp : p ∈ Omega E) => axis_xor hmeas hsymm hord hend hp
  have hu : IsOpen ((fun p : ℝ × (Fin k → ℝ) => pt p.1 0 p.2) ⁻¹' E) :=
    hopen.preimage (continuous_pt₃' continuous_fst continuous_const continuous_snd)
  have hv : IsOpen ((fun p : ℝ × (Fin k → ℝ) => pt p.1 (π / 2) p.2) ⁻¹' E) :=
    hopen.preimage (continuous_pt₃' continuous_fst continuous_const continuous_snd)
  by_cases hall : ∀ p ∈ Omega E, pt p.1 0 p.2 ∈ E
  · left
    intro p hp
    exact ⟨hall p hp, fun h1 => (hxor hp).2 ⟨hall p hp, h1⟩⟩
  · right
    obtain ⟨q, hq, hq0⟩ : ∃ q ∈ Omega E, pt q.1 0 q.2 ∉ E := by
      by_contra h
      exact hall fun q hq => by_contra fun hq0 => h ⟨q, hq, hq0⟩
    have hq1 := (hxor hq).1.resolve_left hq0
    intro p hp
    by_contra hpn
    have hp0 : pt p.1 0 p.2 ∈ E := by
      by_contra hp0
      exact hpn ⟨hp0, (hxor hp).1.resolve_left hp0⟩
    obtain ⟨z, hzΩ, hz0, hz1⟩ := hconn _ _ hu hv
      (fun x hx => by
        rw [mem_union, mem_preimage, mem_preimage]
        exact (hxor hx).1)
      ⟨p, hp, by rw [mem_preimage]; exact hp0⟩ ⟨q, hq, by rw [mem_preimage]; exact hq1⟩
    rw [mem_preimage] at hz0 hz1
    exact (hxor hzΩ).2 ⟨hz0, hz1⟩

/-! ## Fibres for T10 -/

/-- In `Ω`, under the first alternative, the fibre of `E` is the double arc around the
`x₁`-axis. -/
private lemma fibre_re_Omega {E : Set (Space k)} (hopen : IsOpen E) (hmeas : MeasurableSet E)
    (hsymm : IsNSymm E)
    (hord : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection E r y).OrdConnected)
    {p : ℝ × (Fin k → ℝ)} (hp : p ∈ Omega E) (h0 : pt p.1 0 p.2 ∈ E)
    (h1 : pt p.1 (π / 2) p.2 ∉ E) (θ : ℝ) :
    pt p.1 θ p.2 ∈ E ↔ Real.arccos |Real.cos θ| < beta E p.1 p.2 := by
  have hp' : 0 < p.1 ∧ 0 < beta E p.1 p.2 ∧ beta E p.1 p.2 < π / 2 := hp
  have hπ := Real.pi_pos
  have hOo : IsOpen ((fun θ => pt p.1 θ p.2) ⁻¹' E) :=
    hopen.preimage (continuous_pt₃' continuous_const continuous_id continuous_const)
  have hQ := quadSection_eq' E p.1 p.2
  have hord' := hord p.1 hp'.1 p.2
  rw [hQ] at hord'
  have heq := eq_Ico_of_ordConnected hOo (by linarith) hord'
    (by rw [mem_preimage]; exact h0) (by rw [mem_preimage]; exact h1)
  rw [← hQ, ← beta_eq_volume_quadSection hmeas hsymm] at heq
  rw [pt_mem_iff_fold hsymm hp'.1.le θ p.2]
  have hθ'0 : 0 ≤ Real.arccos |Real.cos θ| := Real.arccos_nonneg _
  have hθ'1 : Real.arccos |Real.cos θ| ≤ π / 2 := Real.arccos_le_pi_div_two.2 (abs_nonneg _)
  have hmem : pt p.1 (Real.arccos |Real.cos θ|) p.2 ∈ E ↔
      Real.arccos |Real.cos θ| ∈ quadSection E p.1 p.2 := by
    rw [mem_quadSection']
    exact ⟨fun h => ⟨mem_Icc.2 ⟨hθ'0, hθ'1⟩, h⟩, fun h => h.2⟩
  rw [hmem, heq, mem_Ico]
  exact ⟨fun h => h.2, fun h => ⟨hθ'0, h⟩⟩

/-- In `Ω`, under the second alternative, the fibre of `E` is the double arc around the
`x₂`-axis. -/
private lemma fibre_im_Omega {E : Set (Space k)} (hopen : IsOpen E) (hmeas : MeasurableSet E)
    (hsymm : IsNSymm E)
    (hord : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection E r y).OrdConnected)
    {p : ℝ × (Fin k → ℝ)} (hp : p ∈ Omega E) (h0 : pt p.1 0 p.2 ∉ E)
    (h1 : pt p.1 (π / 2) p.2 ∈ E) (θ : ℝ) :
    pt p.1 θ p.2 ∈ E ↔ Real.arccos |Real.sin θ| < beta E p.1 p.2 := by
  have hp' : 0 < p.1 ∧ 0 < beta E p.1 p.2 ∧ beta E p.1 p.2 < π / 2 := hp
  have hπ := Real.pi_pos
  have hOo : IsOpen ((fun θ => pt p.1 (π / 2 - θ) p.2) ⁻¹' E) :=
    hopen.preimage (continuous_pt₃' continuous_const (continuous_const.sub continuous_id)
      continuous_const)
  have hQ' : (fun θ => pt p.1 (π / 2 - θ) p.2) ⁻¹' E ∩ Icc 0 (π / 2) =
      (fun θ => π / 2 - θ) ⁻¹' quadSection E p.1 p.2 := by
    ext θ
    rw [mem_inter_iff, mem_preimage, mem_preimage, mem_quadSection', mem_Icc, mem_Icc]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h⟩
    · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨h, by linarith, by linarith⟩
  have hord' : ((fun θ => pt p.1 (π / 2 - θ) p.2) ⁻¹' E ∩ Icc 0 (π / 2)).OrdConnected := by
    rw [hQ']
    refine ⟨fun a ha b hb c hc => ?_⟩
    rw [mem_preimage] at ha hb ⊢
    obtain ⟨hc1, hc2⟩ := mem_Icc.1 hc
    exact (hord p.1 hp'.1 p.2).out hb ha (mem_Icc.2 ⟨by linarith, by linarith⟩)
  have heq := eq_Ico_of_ordConnected hOo (by linarith) hord'
    (by rw [mem_preimage, sub_zero]; exact h1) (by rw [mem_preimage, sub_self]; exact h0)
  rw [hQ', volume_preimage_const_sub', ← beta_eq_volume_quadSection hmeas hsymm] at heq
  rw [pt_mem_iff_fold hsymm hp'.1.le θ p.2]
  have hθ'0 : 0 ≤ Real.arccos |Real.cos θ| := Real.arccos_nonneg _
  have hθ'1 : Real.arccos |Real.cos θ| ≤ π / 2 := Real.arccos_le_pi_div_two.2 (abs_nonneg _)
  have hsin : |Real.sin θ| = |Real.sin (Real.arccos |Real.cos θ|)| := by
    rw [sin_arccos_abs_cos, abs_abs]
  have hmem : pt p.1 (Real.arccos |Real.cos θ|) p.2 ∈ E ↔
      π / 2 - Real.arccos |Real.cos θ| ∈ (fun θ => π / 2 - θ) ⁻¹' quadSection E p.1 p.2 := by
    rw [mem_preimage, sub_sub_cancel, mem_quadSection']
    exact ⟨fun h => ⟨mem_Icc.2 ⟨hθ'0, hθ'1⟩, h⟩, fun h => h.2⟩
  rw [hmem, heq, mem_Ico, hsin, arccos_abs_sin' hθ'0 hθ'1]
  exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩

/-- Outside `Ω` the fibre is null or conull, and so is every set of angles described by
a function `g` with values in `[0, π/2)` almost everywhere. -/
private lemma fibre_of_not_Omega {E : Set (Space k)} (hmeas : MeasurableSet E)
    {p : ℝ × (Fin k → ℝ)} (hp : 0 < p.1) (hΩ : p ∉ Omega E) {g : ℝ → ℝ}
    (hg0 : ∀ θ, 0 ≤ g θ) (hg1 : ∀ᵐ θ : ℝ, g θ < π / 2) :
    ∀ᵐ θ : ℝ, (pt p.1 θ p.2 ∈ E ↔ g θ < beta E p.1 p.2) := by
  have hπ := Real.pi_pos
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = (fun θ => pt p.1 θ p.2) ⁻¹' E := ⟨_, rfl⟩
  have hSmem : ∀ θ, θ ∈ S ↔ pt p.1 θ p.2 ∈ E := fun θ => by rw [hS, mem_preimage]
  have hSm : MeasurableSet S := by
    rw [hS]
    exact hmeas.preimage
      (continuous_pt₃' continuous_const continuous_id continuous_const).measurable
  have hper : Function.Periodic (fun θ => θ ∈ S) (2 * π) := fun θ => by
    show (θ + 2 * π ∈ S) = (θ ∈ S)
    rw [hSmem, hSmem, pt_add_two_pi']
  have hset : {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt p.1 θ p.2 ∈ E} = S ∩ Ico 0 (2 * π) := by
    ext θ
    rw [mem_ofPred_eq, mem_inter_iff, hSmem]
    exact and_comm
  have hfin : volume (S ∩ Ico 0 (2 * π)) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
  have hβ : beta E p.1 p.2 = (volume (S ∩ Ico 0 (2 * π))).toReal / 4 := by
    rw [beta, hset]
  have hb0 := beta_nonneg E p.1 p.2
  have hb1 := beta_le E p.1 p.2
  have hcases : beta E p.1 p.2 = 0 ∨ beta E p.1 p.2 = π / 2 := by
    by_contra hc
    rw [not_or] at hc
    apply hΩ
    show 0 < p.1 ∧ 0 < beta E p.1 p.2 ∧ beta E p.1 p.2 < π / 2
    exact ⟨hp, lt_of_le_of_ne hb0 (Ne.symm hc.1), lt_of_le_of_ne hb1 hc.2⟩
  rcases hcases with h0 | h1
  · have hvol : volume (S ∩ Ico 0 (2 * π)) = 0 := by
      have : (volume (S ∩ Ico 0 (2 * π))).toReal = 0 := by linarith
      rcases (ENNReal.toReal_eq_zero_iff _).1 this with h | h
      · exact h
      · exact absurd h hfin
    filter_upwards [ae_notMem_of_periodic' hper hvol] with θ hθ
    rw [h0, ← hSmem]
    exact ⟨fun h => absurd h hθ, fun h => absurd h (not_lt.2 (hg0 θ))⟩
  · have hvol : volume (S ∩ Ico 0 (2 * π)) = volume (Ico (0:ℝ) (2 * π)) := by
      rw [Real.volume_Ico, sub_zero, ← ENNReal.ofReal_toReal hfin]
      congr 1
      linarith
    have hc : volume (Sᶜ ∩ Ico 0 (2 * π)) = 0 := by
      have : Sᶜ ∩ Ico 0 (2 * π) = Ico 0 (2 * π) \ (S ∩ Ico 0 (2 * π)) := by
        ext θ
        rw [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_inter_iff]
        tauto
      rw [this, measure_sdiff inter_subset_right (hSm.inter measurableSet_Ico).nullMeasurableSet
        hfin, hvol, tsub_self]
    have hperc : Function.Periodic (fun θ => θ ∈ Sᶜ) (2 * π) := fun θ => by
      show (θ + 2 * π ∈ Sᶜ) = (θ ∈ Sᶜ)
      rw [mem_compl_iff, mem_compl_iff, hSmem, hSmem, pt_add_two_pi']
    filter_upwards [ae_notMem_of_periodic' hperc hc, hg1] with θ hθ hgθ
    rw [mem_compl_iff, not_not, hSmem] at hθ
    rw [h1]
    exact ⟨fun _ => hgθ, fun _ => hθ⟩

private lemma ae_arccos_abs_cos_lt : ∀ᵐ θ : ℝ, Real.arccos |Real.cos θ| < π / 2 := by
  rw [ae_iff]
  refine measure_mono_null (t := range (fun n : ℤ => (2 * n + 1) * π / 2)) (fun θ hθ => ?_)
    ((countable_range _).measure_zero _)
  rw [mem_ofPred_eq, Real.arccos_lt_pi_div_two, not_lt] at hθ
  obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 (abs_nonpos_iff.1 hθ)
  exact ⟨n, hn.symm⟩

private lemma ae_arccos_abs_sin_lt : ∀ᵐ θ : ℝ, Real.arccos |Real.sin θ| < π / 2 := by
  rw [ae_iff]
  refine measure_mono_null (t := range (fun n : ℤ => (n : ℝ) * π)) (fun θ hθ => ?_)
    ((countable_range _).measure_zero _)
  rw [mem_ofPred_eq, Real.arccos_lt_pi_div_two, not_lt] at hθ
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (abs_nonpos_iff.1 hθ)
  exact ⟨n, hn⟩

private lemma mem_quarterTurn_image (S : Set (Space k)) (z : Space k) :
    z ∈ quarterTurn '' S ↔ (Complex.I * z.1, z.2) ∈ S := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have : (Complex.I * (quarterTurn w).1, (quarterTurn w).2) = w := by
      refine Prod.ext ?_ rfl
      simp only [quarterTurn]
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [this]
    exact hw
  · intro h
    refine ⟨_, h, Prod.ext ?_ rfl⟩
    simp only [quarterTurn]
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

private lemma I_mul_pt (r θ : ℝ) (y : Fin k → ℝ) :
    ((Complex.I * (pt r θ y).1, (pt r θ y).2) : Space k) = pt r (θ + π / 2) y := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · rw [pt_re', Real.cos_add_pi_div_two]
    simp [pt_im']
  · rw [pt_im', Real.sin_add_pi_div_two]
    simp [pt_re']

private lemma pt_mem_quarterTurn_iff (S : Set (Space k)) (r θ : ℝ) (y : Fin k → ℝ) :
    pt r θ y ∈ quarterTurn '' S ↔ pt r (θ + π / 2) y ∈ S := by
  rw [mem_quarterTurn_image, I_mul_pt]

private lemma quarterTurn_image_eq_preimage (S : Set (Space k)) :
    quarterTurn '' S = (fun z : Space k => ((Complex.I * z.1, z.2) : Space k)) ⁻¹' S := by
  ext z
  rw [mem_quarterTurn_image, mem_preimage]

/-! ## T10 -/

/-- T10, first case: if the first axis point is the occupied one, `E = F`. -/
theorem eq_Fset_of_axis_re {E : Set (Space k)} (hopen : IsOpen E) (hmeas : MeasurableSet E)
    (hprec : E = density1 E) (hsymm : IsNSymm E)
    (hord : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection E r y).OrdConnected)
    (h : ∀ p ∈ Omega E, pt p.1 0 p.2 ∈ E ∧ pt p.1 (π / 2) p.2 ∉ E) : E = Fset E := by
  have hFm : MeasurableSet (Fmu E) := measurableSet_Fmu hmeas
  have hae : E =ᵐ[volume] Fmu E := by
    refine ae_eq_of_fibres hmeas hFm (ae_of_all _ fun p hp => ?_)
    have hF : ∀ θ, pt p.1 θ p.2 ∈ Fmu E ↔ Real.arccos |Real.cos θ| < beta E p.1 p.2 :=
      fun θ => pt_mem_Fmu_iff E hp θ p.2
    by_cases hΩ : p ∈ Omega E
    · refine ae_of_all _ fun θ => ?_
      rw [hF]
      exact fibre_re_Omega hopen hmeas hsymm hord hΩ (h p hΩ).1 (h p hΩ).2 θ
    · filter_upwards [fibre_of_not_Omega hmeas hp hΩ (fun θ => Real.arccos_nonneg _)
        ae_arccos_abs_cos_lt] with θ hθ
      rw [hF]
      exact hθ
  show E = density1 (Fmu E)
  rw [← density1_congr_ae hae]
  exact hprec

/-- T10, second case: if the second axis point is the occupied one, `E = R(F)`. -/
theorem eq_quarterTurn_Fset_of_axis_im {E : Set (Space k)} (hopen : IsOpen E)
    (hmeas : MeasurableSet E) (hprec : E = density1 E) (hsymm : IsNSymm E)
    (hord : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection E r y).OrdConnected)
    (h : ∀ p ∈ Omega E, pt p.1 0 p.2 ∉ E ∧ pt p.1 (π / 2) p.2 ∈ E) :
    E = quarterTurn '' Fset E := by
  have hFm : MeasurableSet (quarterTurn '' Fmu E) := by
    rw [quarterTurn_image_eq_preimage]
    exact (measurableSet_Fmu hmeas).preimage (by fun_prop)
  have hae : E =ᵐ[volume] quarterTurn '' Fmu E := by
    refine ae_eq_of_fibres hmeas hFm (ae_of_all _ fun p hp => ?_)
    have hF : ∀ θ, pt p.1 θ p.2 ∈ quarterTurn '' Fmu E ↔
        Real.arccos |Real.sin θ| < beta E p.1 p.2 := fun θ => by
      rw [pt_mem_quarterTurn_iff, pt_mem_Fmu_iff E hp, Real.cos_add_pi_div_two, abs_neg]
    by_cases hΩ : p ∈ Omega E
    · refine ae_of_all _ fun θ => ?_
      rw [hF]
      exact fibre_im_Omega hopen hmeas hsymm hord hΩ (h p hΩ).1 (h p hΩ).2 θ
    · filter_upwards [fibre_of_not_Omega hmeas hp hΩ (fun θ => Real.arccos_nonneg _)
        ae_arccos_abs_sin_lt] with θ hθ
      rw [hF]
      exact hθ
  have himg : ∀ S : Set (Space k), quarterTurn '' S = rot (-(π / 2)) '' S := fun S => by
    ext z
    simp only [mem_image, quarterTurn_eq_rot]
  show E = quarterTurn '' density1 (Fmu E)
  rw [himg, ← density1_image_rot, ← himg, ← density1_congr_ae hae]
  exact hprec

/-! ## T11 -/

theorem Omega_quarterTurn {A : Set (Space k)} (hA : MeasurableSet A) :
    Omega (quarterTurn '' A) = Omega A := by
  have hπ := Real.pi_pos
  have hβ : ∀ (r : ℝ) (y : Fin k → ℝ), beta (quarterTurn '' A) r y = beta A r y := by
    intro r y
    have hSm : MeasurableSet ((fun θ => pt r θ y) ⁻¹' A) :=
      hA.preimage (continuous_pt₃' continuous_const continuous_id continuous_const).measurable
    have hper : ∀ θ, θ + 2 * π ∈ (fun θ => pt r θ y) ⁻¹' A ↔
        θ ∈ (fun θ => pt r θ y) ⁻¹' A := fun θ => by
      rw [mem_preimage, mem_preimage, pt_add_two_pi']
    have h1 : {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt r θ y ∈ quarterTurn '' A} =
        (fun θ => θ + π / 2) ⁻¹' ((fun θ => pt r θ y) ⁻¹' A) ∩ Ico 0 (2 * π) := by
      ext θ
      rw [mem_ofPred_eq, pt_mem_quarterTurn_iff, mem_inter_iff, mem_preimage, mem_preimage]
      exact and_comm
    have h2 : {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ pt r θ y ∈ A} =
        (fun θ => pt r θ y) ⁻¹' A ∩ Ico 0 (2 * π) := by
      ext θ
      rw [mem_ofPred_eq, mem_inter_iff, mem_preimage]
      exact and_comm
    rw [beta, beta, h1, h2, volume_shift_periodic hSm hper (by linarith) (by linarith)]
  ext p
  simp only [Omega, mem_ofPred_eq, hβ]

theorem rotField_swap (z : Space k) : rotField (swap z) = -swap (rotField z) := by
  refine Prod.ext ?_ (by simp [rotField, swap])
  simp only [rotField, swap, Prod.fst_neg, map_mul, Complex.conj_I]
  ring

theorem swap_image_eq {A : Set (Space k)} (hsymm : IsNSymm A) :
    swap '' A = quarterTurn '' A := by
  have h1 : refl₁ '' A = A := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hsymm.1 w).1 hw
    · intro hz
      refine ⟨refl₁ z, (hsymm.1 z).1 hz, ?_⟩
      simp [refl₁]
  have h2 : swap '' A = quarterTurn '' (refl₁ '' A) := by
    rw [image_image]
    ext z
    simp only [mem_image, swap_eq]
  rw [h2, h1]

/-- The two alternatives exclude each other. -/
theorem alternatives_exclusive (A : Set (Space k)) : ¬(AlternativeI A ∧ AlternativeII A) := by
  rintro ⟨h1, h2⟩
  obtain ⟨p, hp⟩ := h2.1
  rw [h1.2] at hp
  exact notMem_empty p hp

theorem alternativeI_quarterTurn {A : Set (Space k)} (hA : MeasurableSet A)
    (h : AlternativeI A) : AlternativeI (quarterTurn '' A) := by
  refine ⟨fun t => ?_, by rw [Omega_quarterTurn hA]; exact h.2⟩
  have hc : ∀ z : Space k, rot t (quarterTurn z) = quarterTurn (rot t z) := fun z =>
    Prod.ext (by simp only [rot, quarterTurn]; ring) rfl
  have h3 : (fun z => quarterTurn (rot t z)) '' A = quarterTurn '' (rot t '' A) :=
    (image_image _ _ _).symm
  rw [image_image]
  simp only [hc]
  rw [h3, h.1 t]

/-- T11: alternative (ii) is carried from `F` to `R(F)` by the exchange of the first
two coordinates. -/
theorem alternativeII_quarterTurn {A : Set (Space k)} (hA : MeasurableSet A)
    (hsymm : IsNSymm A) (h : AlternativeII A) : AlternativeII (quarterTurn '' A) := by
  obtain ⟨hne, hproj, hreg⟩ := h
  obtain ⟨L₁, hL₁⟩ := exists_cle_refl₁ (k := k)
  obtain ⟨L₂, hL₂⟩ := exists_cle_rot (k := k) (-(π / 2))
  obtain ⟨L, hLdef⟩ : ∃ L : Space k ≃L[ℝ] Space k, L = L₁.trans L₂ := ⟨_, rfl⟩
  have hL : ∀ z, L z = swap z := fun z => by
    rw [hLdef, ContinuousLinearEquiv.trans_apply, hL₁, hL₂, swap_eq, quarterTurn_eq_rot]
  have hLA : L '' A = quarterTurn '' A := by
    rw [← swap_image_eq hsymm]
    ext z
    simp only [mem_image, hL]
  have hΩ := Omega_quarterTurn hA
  have hre : ∀ z : Space k, (swap z).1.re = z.1.im := fun z => by simp [swap]
  have him : ∀ z : Space k, (swap z).1.im = z.1.re := fun z => by simp [swap]
  have hquad : ∀ z : Space k, swap z ∈ quadrant k ↔ z ∈ quadrant k := fun z => by
    show 0 < (swap z).1.re ∧ 0 < (swap z).1.im ↔ 0 < z.1.re ∧ 0 < z.1.im
    rw [hre, him]
    exact and_comm
  have hproj' : ∀ z : Space k, proj (swap z) = proj z := fun z => by simp [proj, swap]
  have hfrL : frontier (L '' A) = L '' frontier A := (L.toHomeomorph.image_frontier A).symm
  have hfr : frontier (quarterTurn '' A) ∩ quadrant k = L '' (frontier A ∩ quadrant k) := by
    rw [← hLA, hfrL]
    ext p
    rw [mem_inter_iff, mem_image, mem_image]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hpq⟩
      rw [hL, hquad] at hpq
      exact ⟨q, (mem_inter_iff _ _ _).2 ⟨hq, hpq⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      rw [mem_inter_iff] at hq
      refine ⟨⟨q, hq.1, rfl⟩, ?_⟩
      rw [hL, hquad]
      exact hq.2
  refine ⟨by rw [hΩ]; exact hne, ?_, ?_⟩
  · rw [hfr, hΩ, ← hproj, image_image]
    ext p
    simp only [mem_image, hL, hproj']
  · intro p hp
    rw [hfr] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨U, f, hqU, hf, hne⟩ := hreg q hq
    refine ⟨L '' U, f ∘ L.symm, ⟨q, hqU, rfl⟩, by rw [← hLA]; exact hf.comp_equiv L, ?_⟩
    have hrot : rotField (L q) = -L (rotField q) := by
      rw [hL, hL, rotField_swap]
    rw [hrot, map_neg, fderiv_comp_equiv hf.1 hf.2.1 L hqU]
    exact neg_ne_zero.2 hne

end DoubleArc

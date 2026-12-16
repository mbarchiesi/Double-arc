import DoubleArcRigidity.Defs2
import DoubleArcRigidity.Fibres
import DoubleArcRigidity.Local

/-!
# Lemma 9: quadrant sections are intervals attached to an endpoint

Steps L1 to L7. The lemmas are stated for a set `A` with the properties they
use, so that they apply both to `E` and to `F = Fset E`.

Route.
* `fibreStructure` (L2 for `E`): `standing_Fset` gives equality of the perimeters, and
  then the assumed Theorem 1 is the statement. `fibreStructure_Fset` (L2 for `F`):
  `F =ᵐ Fmu E` (`standing_Fset`), so by `fibres_ae_eq` almost every fibre of `F` is
  a.e. the fibre of `Fmu E`, which is `{θ | arccos |cos θ| < beta E r y}`
  (`pt_mem_Fmu_iff`); and on those fibres `beta F = beta (Fmu E) = beta E`
  (`beta_congr`, `beta_Fmu`).
* `frontier_subset_closure_ext` (L1): otherwise a ball around `p` lies in
  `A ∪ frontier A`; the frontier is null (`volume_frontier`), so `p ∈ density1 A = A`
  by `subset_density1_of_isOpen`, but `A` is open and `p ∈ frontier A`.
* `not_mem_ext_mem`, `not_ext_mem_ext` (L3): `A` and `ext A` are open, so the
  configuration persists for `(ρ, η)` in a neighbourhood of `(r, y)`, and around each of
  the three angles there is an interval of angles (relative to `[0, π/2]`) of positive
  length in the same phase. On `[0, π/2]`, `arccos |cos θ| < β` is `θ < β` and
  `arccos |sin θ| < β` is `π/2 - β < θ`. A neighbourhood of `(r, y)` has positive
  measure, so some fibre in it has the structure of `FibreStructure`, which is
  incompatible with the configuration.
* `quadSection_ordConnected` (L4): if `θ₁ < θ₂ < θ₃`, the outer two in the section and
  `p = pt r θ₂ y ∉ A`, then `p ∈ ext A` (forbidden by L3) or `p ∈ frontier A`; in the
  second case take a point of `ext A` close to `p` (L1), write it as `pt ρ θ η` with
  `(ρ, θ, η)` close to `(r, θ₂, y)` (the modulus and the argument are continuous near
  `p`, since `r > 0` and `0 < θ₂ < π/2`), and apply L3 on the fibre `(ρ, η)`.
* For a direction of translation invariance use `TransInv.mem_iff` (in `Defs2.lean`).
* `mem_of_abs_re_le` (L5, `σ₁ = 1`; this is not the paper's route, which uses `BV`
  slicing). Let `q ∈ A` with `a = q.1.re > 0` and `ℓ t = (⟨t, q.1.im⟩, q.2)`. If
  `ℓ t₁ ∉ A` for some `0 < t₁ < a`, let `t*` be the largest `t ∈ [t₁, a]` with
  `ℓ t ∉ A`. Then `ℓ t* ∈ frontier A` has positive first coordinate, so by `hpos` and
  `IsDefiningFunction.eventually_of_deriv_pos` the points `ℓ (t* + s)`, `s > 0` small,
  are in `ext A`; but they are in `A`. So `ℓ t ∈ A` for `0 < t ≤ a`, and for
  `-a ≤ t < 0` by `refl₁`. For `t = 0`: the same holds for every point of a
  neighbourhood of `q` in `A`, so an open set containing `ℓ 0` lies in `A` up to the
  null set `{z | z.1.re = 0}`, hence in `density1 A = A`.
  `mem_of_abs_re_ge` (`σ₁ = -1`) is the same along `t ≥ a`, without the last step.
* `eventually_ext_of_notMem_pos` (L6): `p ∉ A` gives `p ∈ ext A` (open) or
  `p ∈ frontier A` (then `hpos` and `IsDefiningFunction.eventually_of_deriv_pos`).
* `quadSection_endpoint` (L7): suppose `pt r θ y ∈ A` with `θ ∈ [0, π/2]` and both
  axis points `pt r 0 y`, `pt r (π/2) y` outside `A`; then `0 < θ < π/2`. Nine cases of
  `h₁`, `h₂`. If the first is `TransInv` or `NormalPos` and the second `TransInv` or
  `NormalNeg`: decrease `x₁` to `0`, then increase `x₂` to `r` (L5); this gives
  `pt r (π/2) y ∈ A`. Symmetrically with the roles exchanged. If both are `NormalPos`
  (resp. both `NormalNeg`): by L6 the points `pt (r + t) 0 y` and `pt (r + t) (π/2) y`
  (resp. with `r - t`) are in `ext A` for small `t > 0`, while `pt (r ± t) θ y ∈ A` by
  openness: forbidden by L3.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-! ## L2: almost-everywhere structure of the fibres -/

theorem fibreStructure (h1 : Assumed_Theorem_1) {E : Set (Space k)} (hE : Standing E) :
    FibreStructure E := by
  have hper := (standing_Fset h1 hE).2.2.1
  obtain ⟨⟨hEm, hEs, hEp, -⟩, -⟩ := hE
  exact (h1 k E hEm hEs hEp).2.2 hper

theorem fibreStructure_Fset (h1 : Assumed_Theorem_1) {E : Set (Space k)} (hE : Standing E) :
    FibreStructure (Fset E) := by
  obtain ⟨hFst, hae, -, -⟩ := standing_Fset h1 hE
  have hEm : MeasurableSet E := hE.isMin.1
  have hfib := fibres_ae_eq hFst.isMin.1 (measurableSet_Fmu hEm) hae
  unfold FibreStructure
  filter_upwards [hfib] with p hp hp0
  left
  have hb : beta (Fset E) p.1 p.2 = beta E p.1 p.2 :=
    (beta_congr (hp hp0)).trans (beta_Fmu E hp0 p.2)
  filter_upwards [hp hp0] with θ hθ
  rw [hb, hθ]
  exact pt_mem_Fmu_iff E hp0 θ p.2

/-! ## L1 -/

private lemma isOpen_ext' (A : Set (Space k)) : IsOpen (ext A) :=
  isClosed_closure.isOpen_compl

private lemma notMem_of_ext {A : Set (Space k)} {x : Space k} (h : x ∈ ext A) : x ∉ A := by
  intro hx
  have h' : x ∈ (closure A)ᶜ := h
  exact (Set.mem_compl_iff _ _).1 h' (subset_closure hx)

private lemma mem_ext_of_notMem_closure {A : Set (Space k)} {x : Space k}
    (h : x ∉ closure A) : x ∈ ext A := by
  show x ∈ (closure A)ᶜ
  exact Set.mem_compl h

/-- L1: every boundary point is a limit of exterior points. -/
theorem frontier_subset_closure_ext (h2 : Assumed_Theorem_2) {A : Set (Space k)}
    (hA : Standing A) : frontier A ⊆ closure (ext A) := by
  have hAo : IsOpen A := (h2 k A hA.isMin hA.precise).1
  have hnull := volume_frontier h2 hA
  intro p hp
  by_contra hpc
  have hU : IsOpen (closure (ext A))ᶜ := isClosed_closure.isOpen_compl
  have hsub : (closure (ext A))ᶜ \ A ⊆ frontier A := by
    intro q hq
    rw [Set.mem_sdiff] at hq
    obtain ⟨hqU, hqA⟩ := hq
    rw [hAo.frontier_eq, Set.mem_sdiff]
    refine ⟨?_, hqA⟩
    by_contra hqc
    exact (Set.mem_compl_iff _ _).1 hqU (subset_closure (mem_ext_of_notMem_closure hqc))
  have hpA : p ∈ A := by
    rw [hA.precise]
    exact subset_density1_of_isOpen hU (measure_mono_null hsub hnull) (Set.mem_compl hpc)
  rw [hAo.frontier_eq, Set.mem_sdiff] at hp
  exact hp.2 hpA

/-! ## L3: forbidden configurations -/

private lemma continuous_pt₃' {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    {h : α → Fin k → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun q => pt (f q) (g q) (h q)) := by
  unfold pt; fun_prop

private lemma pt_re' (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.re = r * Real.cos θ := by
  simp [pt, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma pt_im' (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.im = r * Real.sin θ := by
  simp [pt, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma pt_norm' {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (y : Fin k → ℝ) : ‖(pt r θ y).1‖ = r := by
  simp [pt, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

private lemma pt_eq_mk (r θ : ℝ) (y : Fin k → ℝ) :
    pt r θ y = ((⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ), y) :=
  Prod.ext (Complex.ext (pt_re' r θ y) (pt_im' r θ y)) rfl

private lemma exists_nhds_pt {O : Set (Space k)} (hO : IsOpen O) {r θ : ℝ}
    {y : Fin k → ℝ} (h : pt r θ y ∈ O) :
    ∃ N ∈ 𝓝 (r, y), ∃ ε > 0, ∀ p ∈ N, ∀ φ : ℝ, |φ - θ| < ε → pt p.1 φ p.2 ∈ O := by
  have hc : Continuous (fun q : (ℝ × (Fin k → ℝ)) × ℝ => pt q.1.1 q.2 q.1.2) :=
    continuous_pt₃' (continuous_fst.comp continuous_fst) continuous_snd
      (continuous_snd.comp continuous_fst)
  have hO' : O ∈ 𝓝 ((fun q : (ℝ × (Fin k → ℝ)) × ℝ => pt q.1.1 q.2 q.1.2) ((r, y), θ)) :=
    hO.mem_nhds h
  have hmem := hc.continuousAt.preimage_mem_nhds hO'
  obtain ⟨N, hN, T, hT, hNT⟩ := mem_nhds_prod_iff.1 hmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hT
  refine ⟨N, hN, ε, hε, fun p hp φ hφ => ?_⟩
  have hφT : φ ∈ T := hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hφ)
  have hpφ := hNT (Set.mk_mem_prod hp hφT)
  rw [mem_preimage] at hpφ
  exact hpφ

private lemma exists_of_ae_Ioo {P : ℝ → Prop} (h : ∀ᵐ θ : ℝ, P θ) {a b : ℝ} (hab : a < b) :
    ∃ θ ∈ Ioo a b, P θ := by
  by_contra hc
  have hsub : Ioo a b ⊆ {θ | ¬P θ} := fun θ hθ => by
    rw [Set.mem_ofPred_eq]
    exact fun hP => hc ⟨θ, hθ, hP⟩
  have h0 : volume (Ioo a b) = 0 := measure_mono_null hsub (ae_iff.1 h)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

private lemma exists_of_ae_nhds {P : ℝ × (Fin k → ℝ) → Prop}
    (h : ∀ᵐ p : ℝ × (Fin k → ℝ), P p) {N : Set (ℝ × (Fin k → ℝ))} {x : ℝ × (Fin k → ℝ)}
    (hN : N ∈ 𝓝 x) : ∃ p ∈ N, P p := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × (Fin k → ℝ))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  by_contra hc
  have hsub : N ⊆ {p | ¬P p} := fun p hp => by
    rw [Set.mem_ofPred_eq]
    exact fun hP => hc ⟨p, hp, hP⟩
  have h0 : volume N = 0 := measure_mono_null hsub (ae_iff.1 h)
  exact (Measure.measure_pos_of_mem_nhds (μ := volume) hN).ne' h0

private lemma arccos_abs_cos' {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) :
    Real.arccos |Real.cos θ| = θ := by
  have hπ := Real.pi_pos
  rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩),
    Real.arccos_cos h0 (by linarith)]

private lemma arccos_abs_sin' {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) :
    Real.arccos |Real.sin θ| = π / 2 - θ := by
  have hπ := Real.pi_pos
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)),
    ← Real.cos_pi_div_two_sub, Real.arccos_cos (by linarith) (by linarith)]

/-- The common core of L3: a fibre near `(r, y)` with three good angles near the given
ones, in the same phases. -/
private lemma L3_core {A O₁ O₂ O₃ : Set (Space k)} (hfs : FibreStructure A)
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hO₃ : IsOpen O₃)
    {r : ℝ} (hr : 0 < r) (y : Fin k → ℝ) {θ₁ θ₂ θ₃ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ < θ₂)
    (h23 : θ₂ < θ₃) (h3 : θ₃ ≤ π / 2) (m₁ : pt r θ₁ y ∈ O₁) (m₂ : pt r θ₂ y ∈ O₂)
    (m₃ : pt r θ₃ y ∈ O₃) :
    ∃ (ρ : ℝ) (η : Fin k → ℝ) (b g₁ g₂ g₃ : ℝ), g₁ < g₂ ∧ g₂ < g₃ ∧
      pt ρ g₁ η ∈ O₁ ∧ pt ρ g₂ η ∈ O₂ ∧ pt ρ g₃ η ∈ O₃ ∧
      (((pt ρ g₁ η ∈ A ↔ g₁ < b) ∧ (pt ρ g₂ η ∈ A ↔ g₂ < b) ∧ (pt ρ g₃ η ∈ A ↔ g₃ < b)) ∨
       ((pt ρ g₁ η ∈ A ↔ π / 2 - g₁ < b) ∧ (pt ρ g₂ η ∈ A ↔ π / 2 - g₂ < b) ∧
        (pt ρ g₃ η ∈ A ↔ π / 2 - g₃ < b))) := by
  obtain ⟨N₁, hN₁, ε₁, hε₁, H₁⟩ := exists_nhds_pt hO₁ m₁
  obtain ⟨N₂, hN₂, ε₂, hε₂, H₂⟩ := exists_nhds_pt hO₂ m₂
  obtain ⟨N₃, hN₃, ε₃, hε₃, H₃⟩ := exists_nhds_pt hO₃ m₃
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4, hε5⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧
      ε ≤ (θ₂ - θ₁) / 2 ∧ ε ≤ (θ₃ - θ₂) / 2 :=
    ⟨min (min ε₁ ε₂) (min ε₃ (min ((θ₂ - θ₁) / 2) ((θ₃ - θ₂) / 2))),
      lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (lt_min (by linarith) (by linarith))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hpos : {p : ℝ × (Fin k → ℝ) | 0 < p.1} ∈ 𝓝 (r, y) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hr
  obtain ⟨p, hpN, hp⟩ :=
    exists_of_ae_nhds hfs (inter_mem (inter_mem (inter_mem hN₁ hN₂) hN₃) hpos)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hpN
  obtain ⟨⟨⟨hp1, hp2⟩, hp3⟩, hp0⟩ := hpN
  have hπ := Real.pi_pos
  rcases hp hp0 with h | h
  · obtain ⟨g₁, hg₁, hg₁'⟩ := exists_of_ae_Ioo h (show θ₁ < θ₁ + ε by linarith)
    obtain ⟨g₂, hg₂, hg₂'⟩ := exists_of_ae_Ioo h (show θ₂ < θ₂ + ε by linarith)
    obtain ⟨g₃, hg₃, hg₃'⟩ := exists_of_ae_Ioo h (show θ₃ - ε < θ₃ by linarith)
    rw [mem_Ioo] at hg₁ hg₂ hg₃
    refine ⟨p.1, p.2, beta A p.1 p.2, g₁, g₂, g₃, by linarith, by linarith,
      H₁ p hp1 g₁ (abs_lt.2 ⟨by linarith, by linarith⟩),
      H₂ p hp2 g₂ (abs_lt.2 ⟨by linarith, by linarith⟩),
      H₃ p hp3 g₃ (abs_lt.2 ⟨by linarith, by linarith⟩), Or.inl ⟨?_, ?_, ?_⟩⟩
    · rw [hg₁', arccos_abs_cos' (by linarith) (by linarith)]
    · rw [hg₂', arccos_abs_cos' (by linarith) (by linarith)]
    · rw [hg₃', arccos_abs_cos' (by linarith) (by linarith)]
  · obtain ⟨g₁, hg₁, hg₁'⟩ := exists_of_ae_Ioo h (show θ₁ < θ₁ + ε by linarith)
    obtain ⟨g₂, hg₂, hg₂'⟩ := exists_of_ae_Ioo h (show θ₂ < θ₂ + ε by linarith)
    obtain ⟨g₃, hg₃, hg₃'⟩ := exists_of_ae_Ioo h (show θ₃ - ε < θ₃ by linarith)
    rw [mem_Ioo] at hg₁ hg₂ hg₃
    refine ⟨p.1, p.2, beta A p.1 p.2, g₁, g₂, g₃, by linarith, by linarith,
      H₁ p hp1 g₁ (abs_lt.2 ⟨by linarith, by linarith⟩),
      H₂ p hp2 g₂ (abs_lt.2 ⟨by linarith, by linarith⟩),
      H₃ p hp3 g₃ (abs_lt.2 ⟨by linarith, by linarith⟩), Or.inr ⟨?_, ?_, ?_⟩⟩
    · rw [hg₁', arccos_abs_sin' (by linarith) (by linarith)]
    · rw [hg₂', arccos_abs_sin' (by linarith) (by linarith)]
    · rw [hg₃', arccos_abs_sin' (by linarith) (by linarith)]

/-- L3: no fibre has three points in `A`, `ext A`, `A` at increasing angles of
`[0, π/2]`. -/
theorem not_mem_ext_mem {A : Set (Space k)} (hA : IsOpen A) (hfs : FibreStructure A)
    {r : ℝ} (hr : 0 < r) (y : Fin k → ℝ) {θ₁ θ₂ θ₃ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ < θ₂)
    (h23 : θ₂ < θ₃) (h3 : θ₃ ≤ π / 2) (m₁ : pt r θ₁ y ∈ A) (m₂ : pt r θ₂ y ∈ ext A)
    (m₃ : pt r θ₃ y ∈ A) : False := by
  obtain ⟨ρ, η, b, g₁, g₂, g₃, h12', h23', n₁, n₂, n₃, H⟩ :=
    L3_core hfs hA (isOpen_ext' A) hA hr y h0 h12 h23 h3 m₁ m₂ m₃
  have hn₂ := notMem_of_ext n₂
  rcases H with ⟨i₁, i₂, i₃⟩ | ⟨i₁, i₂, i₃⟩
  · have := i₃.1 n₃
    exact hn₂ (i₂.2 (by linarith))
  · have := i₁.1 n₁
    exact hn₂ (i₂.2 (by linarith))

/-- L3: no fibre has three points in `ext A`, `A`, `ext A` at increasing angles of
`[0, π/2]`. -/
theorem not_ext_mem_ext {A : Set (Space k)} (hA : IsOpen A) (hfs : FibreStructure A)
    {r : ℝ} (hr : 0 < r) (y : Fin k → ℝ) {θ₁ θ₂ θ₃ : ℝ} (h0 : 0 ≤ θ₁) (h12 : θ₁ < θ₂)
    (h23 : θ₂ < θ₃) (h3 : θ₃ ≤ π / 2) (m₁ : pt r θ₁ y ∈ ext A) (m₂ : pt r θ₂ y ∈ A)
    (m₃ : pt r θ₃ y ∈ ext A) : False := by
  obtain ⟨ρ, η, b, g₁, g₂, g₃, h12', h23', n₁, n₂, n₃, H⟩ :=
    L3_core hfs (isOpen_ext' A) hA (isOpen_ext' A) hr y h0 h12 h23 h3 m₁ m₂ m₃
  have hn₁ := notMem_of_ext n₁
  have hn₃ := notMem_of_ext n₃
  rcases H with ⟨i₁, i₂, i₃⟩ | ⟨i₁, i₂, i₃⟩
  · have := i₂.1 n₂
    exact hn₁ (i₁.2 (by linarith))
  · have := i₂.1 n₂
    exact hn₃ (i₃.2 (by linarith))

/-! ## L4 -/

private lemma mem_quadSection' {A : Set (Space k)} {r θ : ℝ} {y : Fin k → ℝ} :
    θ ∈ quadSection A r y ↔ θ ∈ Icc 0 (π / 2) ∧ pt r θ y ∈ A := Iff.rfl

private lemma arg_pt {r θ : ℝ} (hr : 0 < r) (h1 : -π < θ) (h2 : θ ≤ π) (y : Fin k → ℝ) :
    Complex.arg (pt r θ y).1 = θ := by
  simp only [pt]
  rw [Complex.arg_ofReal_mul hr, Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith

/-- L4: every quadrant section is an interval. -/
theorem quadSection_ordConnected {A : Set (Space k)} (hA : IsOpen A)
    (hfs : FibreStructure A) (hcl : frontier A ⊆ closure (ext A)) {r : ℝ} (hr : 0 < r)
    (y : Fin k → ℝ) : (quadSection A r y).OrdConnected := by
  refine ⟨fun θ₁ h₁ θ₃ h₃ θ₂ h₂ => ?_⟩
  rw [mem_quadSection'] at h₁ h₃ ⊢
  obtain ⟨⟨h₁a, h₁b⟩, m₁⟩ := h₁
  obtain ⟨⟨h₃a, h₃b⟩, m₃⟩ := h₃
  obtain ⟨hθ₂a, hθ₂b⟩ := mem_Icc.1 h₂
  refine ⟨mem_Icc.2 ⟨by linarith, by linarith⟩, ?_⟩
  rcases eq_or_lt_of_le hθ₂a with e | l1
  · rw [← e]; exact m₁
  rcases eq_or_lt_of_le hθ₂b with e | l3
  · rw [e]; exact m₃
  by_contra hp
  have hπ := Real.pi_pos
  by_cases hpe : pt r θ₂ y ∈ ext A
  · exact not_mem_ext_mem hA hfs hr y h₁a l1 l3 h₃b m₁ hpe m₃
  · have hpc : pt r θ₂ y ∈ closure A := by
      by_contra h
      exact hpe (mem_ext_of_notMem_closure h)
    have hpF : pt r θ₂ y ∈ frontier A := by
      rw [hA.frontier_eq, Set.mem_sdiff]
      exact ⟨hpc, hp⟩
    have hfreq := mem_closure_iff_frequently.1 (hcl hpF)
    set p := pt r θ₂ y with hpdef
    have hpn : ‖p.1‖ = r := pt_norm' hr.le θ₂ y
    have hpy : p.2 = y := rfl
    have hcont : ∀ φ : ℝ, Continuous (fun z : Space k => pt ‖z.1‖ φ z.2) := fun φ =>
      continuous_pt₃' (by fun_prop) continuous_const continuous_snd
    have hev₁ : ∀ᶠ z in 𝓝 p, pt ‖z.1‖ θ₁ z.2 ∈ A := by
      refine (hcont θ₁).continuousAt.eventually_mem ?_
      rw [hpn, hpy]
      exact hA.mem_nhds m₁
    have hev₃ : ∀ᶠ z in 𝓝 p, pt ‖z.1‖ θ₃ z.2 ∈ A := by
      refine (hcont θ₃).continuousAt.eventually_mem ?_
      rw [hpn, hpy]
      exact hA.mem_nhds m₃
    have hevn : ∀ᶠ z in 𝓝 p, ‖z.1‖ ∈ Ioi 0 := by
      refine (continuous_norm.comp continuous_fst).continuousAt.eventually_mem ?_
      show Ioi 0 ∈ 𝓝 ‖p.1‖
      rw [hpn]
      exact Ioi_mem_nhds hr
    have hslit : p.1 ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      rw [hpdef, pt_re']
      exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    have hparg : Complex.arg p.1 = θ₂ := arg_pt hr (by linarith) (by linarith) y
    have hevarg : ∀ᶠ z in 𝓝 p, Complex.arg z.1 ∈ Ioo θ₁ θ₃ := by
      have hca : ContinuousAt (fun z : Space k => Complex.arg z.1) p :=
        (Complex.continuousAt_arg hslit).comp continuous_fst.continuousAt
      refine hca.eventually_mem ?_
      show Ioo θ₁ θ₃ ∈ 𝓝 (Complex.arg p.1)
      rw [hparg]
      exact Ioo_mem_nhds l1 l3
    obtain ⟨z, ⟨⟨⟨hz₁, hz₃⟩, hzn⟩, hzarg⟩, hzE⟩ :=
      (((hev₁.and hev₃).and hevn).and hevarg).and_frequently hfreq |>.exists
    have hz : pt ‖z.1‖ (Complex.arg z.1) z.2 = z :=
      Prod.ext (by simp only [pt]; exact Complex.norm_mul_exp_arg_mul_I z.1) rfl
    rw [mem_Ioo] at hzarg
    rw [← hz] at hzE
    exact not_mem_ext_mem hA hfs (mem_Ioi.1 hzn) z.2 h₁a hzarg.1 hzarg.2 h₃b hz₁ hzE hz₃

/-! ## L5: monotonicity along the coordinate directions -/

private lemma ext_of_notMem_pos {A : Set (Space k)} {e : Space k} {c : Space k → ℝ}
    (hpos : NormalPos A e c) {p : Space k} (hp : p ∉ A) (hc : 0 < c p) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • e ∈ ext A := by
  have hd : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  by_cases hpc : p ∈ closure A
  · have hpF : p ∈ frontier A := by
      show p ∈ closure A \ interior A
      rw [Set.mem_sdiff]
      exact ⟨hpc, fun h => hp (interior_subset h)⟩
    obtain ⟨U, f, hpU, hf, hfe⟩ := hpos p hpF hc
    exact (hf.eventually_of_deriv_pos hpF hpU (by simp) hd hfe).1
  · have : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • e ∈ ext A :=
      hd.continuousAt.eventually_mem (by
        simpa using (isOpen_ext' A).mem_nhds (mem_ext_of_notMem_closure hpc))
    exact nhdsWithin_le_nhds this

private lemma ext_of_notMem_neg {A : Set (Space k)} {e : Space k} {c : Space k → ℝ}
    (hneg : NormalNeg A e c) {p : Space k} (hp : p ∉ A) (hc : 0 < c p) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p - t • e ∈ ext A := by
  have hd : HasDerivAt (fun t : ℝ => p - t • e) (-e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_sub p
  by_cases hpc : p ∈ closure A
  · have hpF : p ∈ frontier A := by
      show p ∈ closure A \ interior A
      rw [Set.mem_sdiff]
      exact ⟨hpc, fun h => hp (interior_subset h)⟩
    obtain ⟨U, f, hpU, hf, hfe⟩ := hneg p hpF hc
    have hv : 0 < fderiv ℝ f p (-e) := by rw [map_neg]; linarith
    exact (hf.eventually_of_deriv_pos hpF hpU (by simp) hd hv).1
  · have : ∀ᶠ t in 𝓝 (0 : ℝ), p - t • e ∈ ext A :=
      hd.continuousAt.eventually_mem (by
        simpa using (isOpen_ext' A).mem_nhds (mem_ext_of_notMem_closure hpc))
    exact nhdsWithin_le_nhds this

/-- Along a line in the direction `e`, membership in `A` propagates towards smaller
positive coordinates. -/
private lemma mem_line_of_le {A : Set (Space k)} {e : Space k} {c : Space k → ℝ}
    (hA : IsOpen A) (hpos : NormalPos A e c) {ℓ : ℝ → Space k}
    (hℓe : ∀ t s, ℓ (t + s) = ℓ t + s • e) (hℓc : ∀ t, c (ℓ t) = t) {a : ℝ}
    (ha : ℓ a ∈ A) {t : ℝ} (ht0 : 0 < t) (hta : t ≤ a) : ℓ t ∈ A := by
  have hℓ : Continuous ℓ := by
    have : ℓ = fun s => ℓ 0 + s • e := funext fun s => by rw [← hℓe, zero_add]
    rw [this]; fun_prop
  by_contra hnot
  have hSc : IsCompact (Icc t a ∩ ℓ ⁻¹' Aᶜ) :=
    isCompact_Icc.inter_right (hA.isClosed_compl.preimage hℓ)
  have hSne : (Icc t a ∩ ℓ ⁻¹' Aᶜ).Nonempty :=
    ⟨t, Set.mem_inter (mem_Icc.2 ⟨le_rfl, hta⟩) (mem_preimage.2 (Set.mem_compl hnot))⟩
  obtain ⟨u, hu, hmax⟩ := hSc.exists_isGreatest hSne
  rw [Set.mem_inter_iff, mem_Icc, mem_preimage, Set.mem_compl_iff] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
  have hua : u < a := lt_of_le_of_ne hu2 (fun h => hu3 (h ▸ ha))
  have hev := ext_of_notMem_pos hpos hu3 (by rw [hℓc]; linarith)
  obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT (sub_pos.2 hua))).exists
  have hmemA : ℓ (u + s) ∈ A := by
    by_contra h
    have : u + s ∈ Icc t a ∩ ℓ ⁻¹' Aᶜ :=
      Set.mem_inter (mem_Icc.2 ⟨by linarith, by linarith⟩) (mem_preimage.2 (Set.mem_compl h))
    linarith [mem_upperBounds.1 hmax _ this]
  rw [hℓe] at hmemA
  exact notMem_of_ext hs1 hmemA

/-- Along a line in the direction `e`, membership in `A` propagates towards larger
coordinates. -/
private lemma mem_line_of_ge {A : Set (Space k)} {e : Space k} {c : Space k → ℝ}
    (hA : IsOpen A) (hneg : NormalNeg A e c) {ℓ : ℝ → Space k}
    (hℓe : ∀ t s, ℓ (t + s) = ℓ t + s • e) (hℓc : ∀ t, c (ℓ t) = t) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ℓ a ∈ A) {t : ℝ} (hat : a ≤ t) : ℓ t ∈ A := by
  have hℓ : Continuous ℓ := by
    have : ℓ = fun s => ℓ 0 + s • e := funext fun s => by rw [← hℓe, zero_add]
    rw [this]; fun_prop
  by_contra hnot
  have hSc : IsCompact (Icc a t ∩ ℓ ⁻¹' Aᶜ) :=
    isCompact_Icc.inter_right (hA.isClosed_compl.preimage hℓ)
  have hSne : (Icc a t ∩ ℓ ⁻¹' Aᶜ).Nonempty :=
    ⟨t, Set.mem_inter (mem_Icc.2 ⟨hat, le_rfl⟩) (mem_preimage.2 (Set.mem_compl hnot))⟩
  obtain ⟨u, hu, hmin⟩ := hSc.exists_isLeast hSne
  rw [Set.mem_inter_iff, mem_Icc, mem_preimage, Set.mem_compl_iff] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
  have hau : a < u := lt_of_le_of_ne hu1 (fun h => hu3 (h ▸ ha))
  have hev := ext_of_notMem_neg hneg hu3 (by rw [hℓc]; linarith)
  obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT (sub_pos.2 hau))).exists
  have hmemA : ℓ (u + -s) ∈ A := by
    by_contra h
    have : u + -s ∈ Icc a t ∩ ℓ ⁻¹' Aᶜ :=
      Set.mem_inter (mem_Icc.2 ⟨by linarith, by linarith⟩) (mem_preimage.2 (Set.mem_compl h))
    linarith [mem_lowerBounds.1 hmin _ this]
  rw [hℓe, neg_smul, ← sub_eq_add_neg] at hmemA
  exact notMem_of_ext hs1 hmemA

private lemma mem_abs_iff_gen {A : Set (Space k)} {ℓ : Space k → ℝ → Space k}
    (hrefl : ∀ z t, ℓ z t ∈ A ↔ ℓ z (-t) ∈ A) (z : Space k) (t : ℝ) :
    ℓ z t ∈ A ↔ ℓ z |t| ∈ A := by
  rcases abs_cases t with h | h
  · rw [h.1]
  · rw [h.1]; exact hrefl z t

private lemma mem_of_abs_le_gen {A : Set (Space k)} {e : Space k} {c : Space k → ℝ}
    (hA : IsOpen A) (hprec : A = density1 A) (hpos : NormalPos A e c)
    (ℓ : Space k → ℝ → Space k) (hℓe : ∀ z t s, ℓ z (t + s) = ℓ z t + s • e)
    (hℓc : ∀ z t, c (ℓ z t) = t) (hℓself : ∀ z, ℓ z (c z) = z)
    (hℓℓ : ∀ z t s, ℓ (ℓ z t) s = ℓ z s) (hℓcont : ∀ a, Continuous (fun z => ℓ z a))
    (hc : Continuous c) (hrefl : ∀ z t, ℓ z t ∈ A ↔ ℓ z (-t) ∈ A)
    (hnull : volume {z : Space k | c z = 0} = 0) {q : Space k} (hq : q ∈ A) {s : ℝ}
    (hs : |s| ≤ |c q|) : ℓ q s ∈ A := by
  have pos : ∀ z a t, ℓ z a ∈ A → 0 < t → t ≤ a → ℓ z t ∈ A := fun z a t ha ht hta =>
    mem_line_of_le hA hpos (hℓe z) (hℓc z) ha ht hta
  have hq' : ℓ q |c q| ∈ A := (mem_abs_iff_gen hrefl q _).1 (by rw [hℓself]; exact hq)
  rw [mem_abs_iff_gen hrefl]
  rcases (abs_nonneg s).eq_or_lt with h0 | h0
  swap
  · exact pos q _ _ hq' h0 hs
  rw [← h0]
  rcases (abs_nonneg (c q)).eq_or_lt with hc0 | hc0
  · have : c q = 0 := abs_eq_zero.1 hc0.symm
    rw [← this, hℓself]; exact hq
  set a := |c q|
  have hV : IsOpen ((fun z => ℓ z a) ⁻¹' A ∩ c ⁻¹' Ioo (-a) a) :=
    (hA.preimage (hℓcont a)).inter (isOpen_Ioo.preimage hc)
  have hmem : ℓ q 0 ∈ (fun z => ℓ z a) ⁻¹' A ∩ c ⁻¹' Ioo (-a) a := by
    rw [Set.mem_inter_iff, mem_preimage, mem_preimage, hℓℓ, hℓc, mem_Ioo]
    exact ⟨hq', by linarith, hc0⟩
  have hsub : ((fun z => ℓ z a) ⁻¹' A ∩ c ⁻¹' Ioo (-a) a) \ A ⊆ {z | c z = 0} := by
    intro z hz
    rw [Set.mem_sdiff, Set.mem_inter_iff, mem_preimage, mem_preimage, mem_Ioo] at hz
    obtain ⟨⟨hza, hzc1, hzc2⟩, hzA⟩ := hz
    rw [Set.mem_ofPred_eq]
    by_contra hcz
    apply hzA
    have h1 : ℓ z |c z| ∈ A :=
      pos z a _ hza (abs_pos.2 hcz) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [← mem_abs_iff_gen hrefl, hℓself] at h1
    exact h1
  rw [hprec]
  exact subset_density1_of_isOpen hV (measure_mono_null hsub hnull) hmem

private lemma mem_of_abs_ge_gen {A : Set (Space k)} {e : Space k} {c : Space k → ℝ}
    (hA : IsOpen A) (hneg : NormalNeg A e c)
    (ℓ : Space k → ℝ → Space k) (hℓe : ∀ z t s, ℓ z (t + s) = ℓ z t + s • e)
    (hℓc : ∀ z t, c (ℓ z t) = t) (hℓself : ∀ z, ℓ z (c z) = z)
    (hrefl : ∀ z t, ℓ z t ∈ A ↔ ℓ z (-t) ∈ A) {q : Space k} (hq : q ∈ A) {s : ℝ}
    (hs : |c q| ≤ |s|) : ℓ q s ∈ A := by
  have hq' : ℓ q |c q| ∈ A := (mem_abs_iff_gen hrefl q _).1 (by rw [hℓself]; exact hq)
  rw [mem_abs_iff_gen hrefl]
  exact mem_line_of_ge hA hneg (hℓe q) (hℓc q) (abs_nonneg _) hq' hs

private lemma volume_clm_zero (φ : Space k →L[ℝ] ℝ) (hφ : φ ≠ 0) :
    volume {z : Space k | φ z = 0} = 0 := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Space k)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hker : ((LinearMap.ker (φ : Space k →ₗ[ℝ] ℝ)) : Set (Space k)) =
      {z : Space k | φ z = 0} := by
    ext z
    simp
  rw [← hker]
  refine Measure.addHaar_submodule volume _ ?_
  intro htop
  apply hφ
  refine ContinuousLinearMap.ext fun z => ?_
  have : z ∈ LinearMap.ker (φ : Space k →ₗ[ℝ] ℝ) := by rw [htop]; exact Submodule.mem_top
  simpa using this

private lemma volume_re_zero : volume {z : Space k | z.1.re = 0} = 0 := by
  have h := volume_clm_zero (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℝ)))
    (by
      intro h0
      have := congrArg (fun φ : Space k →L[ℝ] ℝ => φ ((1 : ℂ), 0)) h0
      simp at this)
  simpa using h

private lemma volume_im_zero : volume {z : Space k | z.1.im = 0} = 0 := by
  have h := volume_clm_zero (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℝ)))
    (by
      intro h0
      have := congrArg (fun φ : Space k →L[ℝ] ℝ => φ (Complex.I, 0)) h0
      simp at this)
  simpa using h

private lemma lineRe_add (z : Space k) (t s : ℝ) :
    (((⟨t + s, z.1.im⟩ : ℂ), z.2) : Space k) = ((⟨t, z.1.im⟩ : ℂ), z.2) + s • e₁ :=
  Prod.ext (Complex.ext (by simp [e₁]) (by simp [e₁])) (by simp [e₁])

private lemma lineIm_add (z : Space k) (t s : ℝ) :
    (((⟨z.1.re, t + s⟩ : ℂ), z.2) : Space k) = ((⟨z.1.re, t⟩ : ℂ), z.2) + s • e₂ :=
  Prod.ext (Complex.ext (by simp [e₂]) (by simp [e₂])) (by simp [e₂])

private lemma lineRe_refl {A : Set (Space k)} (hsymm : IsNSymm A) (z : Space k) (t : ℝ) :
    (((⟨t, z.1.im⟩ : ℂ), z.2) : Space k) ∈ A ↔ ((⟨-t, z.1.im⟩ : ℂ), z.2) ∈ A := by
  rw [hsymm.1]
  have : ((-(conj (⟨t, z.1.im⟩ : ℂ)), z.2) : Space k) = ((⟨-t, z.1.im⟩ : ℂ), z.2) :=
    Prod.ext (Complex.ext (by simp) (by simp)) rfl
  rw [this]

private lemma lineIm_refl {A : Set (Space k)} (hsymm : IsNSymm A) (z : Space k) (t : ℝ) :
    (((⟨z.1.re, t⟩ : ℂ), z.2) : Space k) ∈ A ↔ ((⟨z.1.re, -t⟩ : ℂ), z.2) ∈ A := by
  rw [hsymm.2.1]
  have : ((conj (⟨z.1.re, t⟩ : ℂ), z.2) : Space k) = ((⟨z.1.re, -t⟩ : ℂ), z.2) :=
    Prod.ext (Complex.ext (by simp) (by simp)) rfl
  rw [this]

private lemma lineRe_cont (a : ℝ) : Continuous (fun z : Space k => ((⟨a, z.1.im⟩ : ℂ), z.2)) := by
  have : (fun z : Space k => (((⟨a, z.1.im⟩ : ℂ), z.2) : Space k)) =
      fun z => (z.1 + ((a - z.1.re : ℝ) : ℂ), z.2) :=
    funext fun z => Prod.ext (Complex.ext (by simp) (by simp)) rfl
  rw [this]
  fun_prop

private lemma lineIm_cont (a : ℝ) : Continuous (fun z : Space k => ((⟨z.1.re, a⟩ : ℂ), z.2)) := by
  have : (fun z : Space k => (((⟨z.1.re, a⟩ : ℂ), z.2) : Space k)) =
      fun z => (z.1 + ((a - z.1.im : ℝ) : ℂ) * Complex.I, z.2) :=
    funext fun z => Prod.ext (Complex.ext (by simp) (by simp)) rfl
  rw [this]
  fun_prop

/-- L5, `σ₁ = 1`: membership in `A` is preserved when `|x₁|` decreases. -/
theorem mem_of_abs_re_le {A : Set (Space k)} (hA : IsOpen A) (hprec : A = density1 A)
    (hsymm : IsNSymm A) (hpos : NormalPos A e₁ (fun z => z.1.re)) {q : Space k}
    (hq : q ∈ A) {s : ℝ} (hs : |s| ≤ |q.1.re|) : ((⟨s, q.1.im⟩ : ℂ), q.2) ∈ A :=
  mem_of_abs_le_gen hA hprec hpos (fun z t => ((⟨t, z.1.im⟩ : ℂ), z.2)) lineRe_add
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) lineRe_cont
    (Complex.continuous_re.comp continuous_fst) (lineRe_refl hsymm) volume_re_zero hq hs

/-- L5, `σ₁ = -1`: membership in `A` is preserved when `|x₁|` increases. -/
theorem mem_of_abs_re_ge {A : Set (Space k)} (hA : IsOpen A) (hsymm : IsNSymm A)
    (hneg : NormalNeg A e₁ (fun z => z.1.re)) {q : Space k} (hq : q ∈ A) {s : ℝ}
    (hs : |q.1.re| ≤ |s|) : ((⟨s, q.1.im⟩ : ℂ), q.2) ∈ A :=
  mem_of_abs_ge_gen hA hneg (fun z t => ((⟨t, z.1.im⟩ : ℂ), z.2)) lineRe_add
    (fun _ _ => rfl) (fun _ => rfl) (lineRe_refl hsymm) hq hs

/-- L5, `σ₂ = 1`: membership in `A` is preserved when `|x₂|` decreases. -/
theorem mem_of_abs_im_le {A : Set (Space k)} (hA : IsOpen A) (hprec : A = density1 A)
    (hsymm : IsNSymm A) (hpos : NormalPos A e₂ (fun z => z.1.im)) {q : Space k}
    (hq : q ∈ A) {s : ℝ} (hs : |s| ≤ |q.1.im|) : ((⟨q.1.re, s⟩ : ℂ), q.2) ∈ A :=
  mem_of_abs_le_gen hA hprec hpos (fun z t => ((⟨z.1.re, t⟩ : ℂ), z.2)) lineIm_add
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) lineIm_cont
    (Complex.continuous_im.comp continuous_fst) (lineIm_refl hsymm) volume_im_zero hq hs

/-- L5, `σ₂ = -1`: membership in `A` is preserved when `|x₂|` increases. -/
theorem mem_of_abs_im_ge {A : Set (Space k)} (hA : IsOpen A) (hsymm : IsNSymm A)
    (hneg : NormalNeg A e₂ (fun z => z.1.im)) {q : Space k} (hq : q ∈ A) {s : ℝ}
    (hs : |q.1.im| ≤ |s|) : ((⟨q.1.re, s⟩ : ℂ), q.2) ∈ A :=
  mem_of_abs_ge_gen hA hneg (fun z t => ((⟨z.1.re, t⟩ : ℂ), z.2)) lineIm_add
    (fun _ _ => rfl) (fun _ => rfl) (lineIm_refl hsymm) hq hs

/-! ## L6 -/

/-- L6, `σ = 1`: from a point outside `A` with positive coordinate, moving in the
direction `e` leads into the exterior. -/
theorem eventually_ext_of_notMem_pos {A : Set (Space k)} {e : Space k} {c : Space k → ℝ}
    (hpos : NormalPos A e c) {p : Space k} (hp : p ∉ A) (hc : 0 < c p) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • e ∈ ext A :=
  ext_of_notMem_pos hpos hp hc

/-- L6, `σ = -1`. -/
theorem eventually_ext_of_notMem_neg {A : Set (Space k)} {e : Space k} {c : Space k → ℝ}
    (hneg : NormalNeg A e c) {p : Space k} (hp : p ∉ A) (hc : 0 < c p) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p - t • e ∈ ext A :=
  ext_of_notMem_neg hneg hp hc

/-! ## L7 -/

private lemma transInv_re {A : Set (Space k)} (h : TransInv A e₁) {q : Space k} (hq : q ∈ A)
    (s : ℝ) : ((⟨s, q.1.im⟩ : ℂ), q.2) ∈ A := by
  have heq : q = (((⟨s, q.1.im⟩ : ℂ), q.2) : Space k) + (q.1.re - s) • e₁ := by
    rw [← lineRe_add q s (q.1.re - s)]
    exact Prod.ext (Complex.ext (by simp) rfl) rfl
  rw [heq, h.mem_iff] at hq
  exact hq

private lemma transInv_im {A : Set (Space k)} (h : TransInv A e₂) {q : Space k} (hq : q ∈ A)
    (s : ℝ) : ((⟨q.1.re, s⟩ : ℂ), q.2) ∈ A := by
  have heq : q = (((⟨q.1.re, s⟩ : ℂ), q.2) : Space k) + (q.1.im - s) • e₂ := by
    rw [← lineIm_add q s (q.1.im - s)]
    exact Prod.ext (Complex.ext rfl (by simp)) rfl
  rw [heq, h.mem_iff] at hq
  exact hq

private lemma pt_zero_eq (r : ℝ) (y : Fin k → ℝ) : pt r 0 y = ((⟨r, 0⟩ : ℂ), y) := by
  rw [pt_eq_mk]; simp

private lemma pt_pi_div_two_eq (r : ℝ) (y : Fin k → ℝ) :
    pt r (π / 2) y = ((⟨0, r⟩ : ℂ), y) := by
  rw [pt_eq_mk]; simp

/-- L7: a nonempty quadrant section contains one of the two axis points. -/
theorem quadSection_endpoint {A : Set (Space k)} (hA : IsOpen A) (hprec : A = density1 A)
    (hsymm : IsNSymm A) (hfs : FibreStructure A) (h₁ : SignCases A e₁ (fun z => z.1.re))
    (h₂ : SignCases A e₂ (fun z => z.1.im)) {r : ℝ} (hr : 0 < r) (y : Fin k → ℝ)
    (hne : (quadSection A r y).Nonempty) : pt r 0 y ∈ A ∨ pt r (π / 2) y ∈ A := by
  obtain ⟨θ, hθ⟩ := hne
  rw [mem_quadSection'] at hθ
  obtain ⟨⟨hθ0, hθ1⟩, hθA⟩ := hθ
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hn0, hnπ⟩ := hcon
  have hπ := Real.pi_pos
  have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (fun h => hn0 (by rw [h]; exact hθA))
  have hθlt : θ < π / 2 := lt_of_le_of_ne hθ1 (fun h => hnπ (by rw [← h]; exact hθA))
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθlt⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos (by linarith)
  have hsin1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hq : (((⟨r * Real.cos θ, r * Real.sin θ⟩ : ℂ), y) : Space k) ∈ A := by
    rw [← pt_eq_mk]; exact hθA
  -- route A: decrease `x₁` to `0`, then increase `x₂` to `r`
  have routeA : (TransInv A e₁ ∨ NormalPos A e₁ (fun z => z.1.re)) →
      (TransInv A e₂ ∨ NormalNeg A e₂ (fun z => z.1.im)) → False := by
    intro ha hb
    have h1 : (((⟨0, r * Real.sin θ⟩ : ℂ), y) : Space k) ∈ A := by
      rcases ha with ha | ha
      · exact transInv_re ha hq 0
      · exact mem_of_abs_re_le hA hprec hsymm ha hq
          (by simp only [abs_zero]; exact abs_nonneg _)
    have h2 : (((⟨0, r⟩ : ℂ), y) : Space k) ∈ A := by
      rcases hb with hb | hb
      · exact transInv_im hb h1 r
      · refine mem_of_abs_im_ge hA hsymm hb h1 ?_
        show |r * Real.sin θ| ≤ |r|
        rw [abs_of_pos (mul_pos hr hsin), abs_of_pos hr]
        nlinarith
    exact hnπ (by rw [pt_pi_div_two_eq]; exact h2)
  -- route B: decrease `x₂` to `0`, then increase `x₁` to `r`
  have routeB : (TransInv A e₂ ∨ NormalPos A e₂ (fun z => z.1.im)) →
      (TransInv A e₁ ∨ NormalNeg A e₁ (fun z => z.1.re)) → False := by
    intro ha hb
    have h1 : (((⟨r * Real.cos θ, 0⟩ : ℂ), y) : Space k) ∈ A := by
      rcases ha with ha | ha
      · exact transInv_im ha hq 0
      · exact mem_of_abs_im_le hA hprec hsymm ha hq
          (by simp only [abs_zero]; exact abs_nonneg _)
    have h2 : (((⟨r, 0⟩ : ℂ), y) : Space k) ∈ A := by
      rcases hb with hb | hb
      · exact transInv_re hb h1 r
      · refine mem_of_abs_re_ge hA hsymm hb h1 ?_
        show |r * Real.cos θ| ≤ |r|
        rw [abs_of_pos (mul_pos hr hcos), abs_of_pos hr]
        nlinarith
    exact hn0 (by rw [pt_zero_eq]; exact h2)
  have hcθ : ContinuousAt (fun t : ℝ => pt (r + t) θ y) 0 :=
    (continuous_pt₃' (by fun_prop) continuous_const continuous_const).continuousAt
  have hevθ : ∀ᶠ t in 𝓝 (0 : ℝ), pt (r + t) θ y ∈ A :=
    hcθ.eventually_mem (by rw [add_zero]; exact hA.mem_nhds hθA)
  have hcθ' : ContinuousAt (fun t : ℝ => pt (r - t) θ y) 0 :=
    (continuous_pt₃' (by fun_prop) continuous_const continuous_const).continuousAt
  have hevθ' : ∀ᶠ t in 𝓝 (0 : ℝ), pt (r - t) θ y ∈ A :=
    hcθ'.eventually_mem (by rw [sub_zero]; exact hA.mem_nhds hθA)
  rcases h₁ with t₁ | p₁ | n₁ <;> rcases h₂ with t₂ | p₂ | n₂
  · exact routeA (Or.inl t₁) (Or.inl t₂)
  · exact routeB (Or.inr p₂) (Or.inl t₁)
  · exact routeA (Or.inl t₁) (Or.inr n₂)
  · exact routeA (Or.inr p₁) (Or.inl t₂)
  · -- both `NormalPos`: move outwards
    have hc0 : 0 < (fun z : Space k => z.1.re) (pt r 0 y) := by
      show 0 < (pt r 0 y).1.re
      rw [pt_re']; simp [hr]
    have hcπ : 0 < (fun z : Space k => z.1.im) (pt r (π / 2) y) := by
      show 0 < (pt r (π / 2) y).1.im
      rw [pt_im']; simp [hr]
    obtain ⟨t, ⟨⟨ht0, htπ⟩, htθ⟩, htpos⟩ :=
      (((ext_of_notMem_pos p₁ hn0 hc0).and (ext_of_notMem_pos p₂ hnπ hcπ)).and
        (nhdsWithin_le_nhds hevθ)).and self_mem_nhdsWithin |>.exists
    have e0 : pt r 0 y + t • e₁ = pt (r + t) 0 y := by
      rw [pt_zero_eq, pt_zero_eq]
      exact Prod.ext (Complex.ext (by simp [e₁]) (by simp [e₁])) (by simp [e₁])
    have eπ : pt r (π / 2) y + t • e₂ = pt (r + t) (π / 2) y := by
      rw [pt_pi_div_two_eq, pt_pi_div_two_eq]
      exact Prod.ext (Complex.ext (by simp [e₂]) (by simp [e₂])) (by simp [e₂])
    rw [e0] at ht0
    rw [eπ] at htπ
    exact not_ext_mem_ext hA hfs (by linarith) y le_rfl hθpos hθlt le_rfl ht0 htθ htπ
  · exact routeA (Or.inr p₁) (Or.inr n₂)
  · exact routeB (Or.inl t₂) (Or.inr n₁)
  · exact routeB (Or.inr p₂) (Or.inr n₁)
  · -- both `NormalNeg`: move inwards
    have hc0 : 0 < (fun z : Space k => z.1.re) (pt r 0 y) := by
      show 0 < (pt r 0 y).1.re
      rw [pt_re']; simp [hr]
    have hcπ : 0 < (fun z : Space k => z.1.im) (pt r (π / 2) y) := by
      show 0 < (pt r (π / 2) y).1.im
      rw [pt_im']; simp [hr]
    obtain ⟨t, ⟨⟨ht0, htπ⟩, htθ⟩, htpos⟩ :=
      (((ext_of_notMem_neg n₁ hn0 hc0).and (ext_of_notMem_neg n₂ hnπ hcπ)).and
        (nhdsWithin_le_nhds hevθ')).and (Ioo_mem_nhdsGT hr) |>.exists
    have e0 : pt r 0 y - t • e₁ = pt (r - t) 0 y := by
      rw [pt_zero_eq, pt_zero_eq]
      exact Prod.ext (Complex.ext (by simp [e₁]) (by simp [e₁])) (by simp [e₁])
    have eπ : pt r (π / 2) y - t • e₂ = pt (r - t) (π / 2) y := by
      rw [pt_pi_div_two_eq, pt_pi_div_two_eq]
      exact Prod.ext (Complex.ext (by simp [e₂]) (by simp [e₂])) (by simp [e₂])
    rw [e0] at ht0
    rw [eπ] at htπ
    exact not_ext_mem_ext hA hfs (by linarith) y le_rfl hθpos hθlt le_rfl ht0 htθ htπ

end DoubleArc

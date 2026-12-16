import DoubleArcRigidity.Defs2
import DoubleArcRigidity.Local

/-!
# The boundary in the open quadrant is connected

Step T3: if the regular part `frontier A \ {0}` of the boundary of a minimizer is
connected and nonempty, so is its part in the open quadrant
`frontier A ∩ quadrant k`.

Route.
* `isPreconnected_of_dense_of_local`. Suppose open sets `O₁`, `O₂` split `D`. Put
  `Dᵢ = D ∩ Oᵢ`. Then `S ⊆ closure D₁ ∪ closure D₂`, both closed sets meet `S`, so
  some `x ∈ S` is in both closures (`isPreconnected_closed_iff`). If `x ∈ D`, say
  `x ∈ O₁`, then `O₁` is a neighbourhood of `x` and meets `D₂`. If `x ∉ D`, take `V`
  from `hloc`: `V ∩ D` is preconnected and meets `O₁` and `O₂`.
* `closedQuadrant_frontier_preconnected`. The folding map
  `z ↦ (⟨|z.1.re|, |z.1.im|⟩, z.2)` is continuous, fixes the closed quadrant, and maps
  `frontier A \ {0}` into itself: on each closed quadrant it is the identity, `refl₁`,
  `refl₂` or their composition, and these are homeomorphisms preserving `A`
  (`exists_cle_refl₁`, `exists_cle_refl₂`). The image of a preconnected set is
  preconnected.
* `exists_nhds_quadrant_frontier`. Take a defining function `f` at `p`
  (`exists_definingFunction`). Choose a coordinate vector `w` among `e₁`, `e₂`, `eY j`
  with `fderiv ℝ f p w ≠ 0`, not `e₁` if `p.1.re = 0` and not `e₂` if `p.1.im = 0`:
  possible because `fderiv ℝ f p ≠ 0`, and `fderiv_e₁_eq_zero`, `fderiv_e₂_eq_zero`
  (`exists_good_dir`). Let `ℓ = (fderiv ℝ f p w)⁻¹ • fderiv ℝ f p`, so that `ℓ w = 1`, and
  let `Ψ q = q + (f q - ℓ q) • w` be the chart of `exists_straightening`. Since
  `ℓ (Ψ q) = f q`, `Ψ` maps `frontier A ∩ Ψ.source` onto `{b ∈ Ψ.target | ℓ b = 0}`; and
  it does not change a coordinate `re` or `im` that vanishes on `w`. Take a ball `B`
  around `Ψ p` in `Ψ.target ∩ Ψ.symm ⁻¹' W`, small enough that a coordinate `re` or `im`
  that is positive at `p` stays positive on `Ψ.symm '' B`, and `V = Ψ.symm '' B`. Then
  `V ∩ (frontier A ∩ quadrant k)` is the image under `Ψ.symm` of the intersection of `B`
  with `{ℓ = 0}` and with one or two open half-spaces, given by the coordinates that
  vanish on `w`: a convex set. It contains `Ψ p + t • d` for small `t > 0`, where
  `d = e₁ + e₂ - ℓ (e₁ + e₂) • w`, so it is nonempty.
* `quadrant_frontier_nonempty`: fold a point of `frontier A \ {0}` into the closed
  quadrant and apply `exists_nhds_quadrant_frontier`.
* `quadrant_frontier_preconnected`: `isPreconnected_of_dense_of_local` with
  `S = (frontier A \ {0}) ∩ {closed quadrant}` and `D = frontier A ∩ quadrant k`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-- A dense subset `D` of a preconnected set `S` is preconnected, if every point of
`S` outside `D` has a neighbourhood meeting `D` in a preconnected set. -/
theorem isPreconnected_of_dense_of_local {X : Type*} [TopologicalSpace X] {S D : Set X}
    (hS : IsPreconnected S) (hDS : D ⊆ S) (hdense : S ⊆ closure D)
    (hloc : ∀ x ∈ S \ D, ∃ V ∈ 𝓝 x, IsPreconnected (V ∩ D)) : IsPreconnected D := by
  intro u v hu hv hDuv hDu hDv
  have hcl : S ⊆ closure (D ∩ u) ∪ closure (D ∩ v) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 hDuv]
    exact hdense
  obtain ⟨x, hxS, hx1, hx2⟩ := isPreconnected_closed_iff.1 hS _ _ isClosed_closure
    isClosed_closure hcl
    (by obtain ⟨y, hyD, hyu⟩ := hDu; exact ⟨y, hDS hyD, subset_closure ⟨hyD, hyu⟩⟩)
    (by obtain ⟨y, hyD, hyv⟩ := hDv; exact ⟨y, hDS hyD, subset_closure ⟨hyD, hyv⟩⟩)
  by_cases hxD : x ∈ D
  · rcases hDuv hxD with hxu | hxv
    · obtain ⟨y, hyu, hyD, hyv⟩ := mem_closure_iff_nhds.1 hx2 u (hu.mem_nhds hxu)
      exact ⟨y, hyD, hyu, hyv⟩
    · obtain ⟨y, hyv, hyD, hyu⟩ := mem_closure_iff_nhds.1 hx1 v (hv.mem_nhds hxv)
      exact ⟨y, hyD, hyu, hyv⟩
  · obtain ⟨V, hV, hVp⟩ := hloc x ⟨hxS, hxD⟩
    obtain ⟨y, hyV, hyD, hyu⟩ := mem_closure_iff_nhds.1 hx1 V hV
    obtain ⟨y', hyV', hyD', hyv'⟩ := mem_closure_iff_nhds.1 hx2 V hV
    obtain ⟨z, ⟨-, hzD⟩, hzuv⟩ := hVp u v hu hv (fun z hz => hDuv hz.2)
      ⟨y, ⟨hyV, hyD⟩, hyu⟩ ⟨y', ⟨hyV', hyD'⟩, hyv'⟩
    exact ⟨z, hzD, hzuv⟩

/-- The folding map onto the closed quadrant. -/
private def foldQ (z : Space k) : Space k :=
  (((|z.1.re| : ℝ) : ℂ) + ((|z.1.im| : ℝ) : ℂ) * Complex.I, z.2)

private theorem continuous_foldQ : Continuous (foldQ (k := k)) := by
  unfold foldQ
  fun_prop

private theorem foldQ_re (z : Space k) : (foldQ z).1.re = |z.1.re| := by
  simp [foldQ]

private theorem foldQ_im (z : Space k) : (foldQ z).1.im = |z.1.im| := by
  simp [foldQ]

private theorem foldQ_eq_self {z : Space k} (h1 : 0 ≤ z.1.re) (h2 : 0 ≤ z.1.im) :
    foldQ z = z :=
  Prod.ext (Complex.ext (by rw [foldQ_re, abs_of_nonneg h1])
    (by rw [foldQ_im, abs_of_nonneg h2])) rfl

private theorem frontier_preimage_cle {A : Set (Space k)} (L : Space k ≃L[ℝ] Space k)
    (hL : L ⁻¹' A = A) {z : Space k} (hz : z ∈ frontier A) : L z ∈ frontier A := by
  have h := L.toHomeomorph.preimage_frontier A
  have h' : (L.toHomeomorph : Space k → Space k) ⁻¹' A = A := hL
  rw [h'] at h
  have : z ∈ (L.toHomeomorph : Space k → Space k) ⁻¹' frontier A := by rw [h]; exact hz
  exact this

private theorem refl₁_mem_frontier {A : Set (Space k)} (hsymm : IsNSymm A) {z : Space k}
    (hz : z ∈ frontier A) : refl₁ z ∈ frontier A := by
  obtain ⟨L, hL⟩ := exists_cle_refl₁ (k := k)
  have hLA : L ⁻¹' A = A := by
    ext w
    rw [mem_preimage, hL]
    exact (hsymm.1 w).symm
  rw [← hL]
  exact frontier_preimage_cle L hLA hz

private theorem refl₂_mem_frontier {A : Set (Space k)} (hsymm : IsNSymm A) {z : Space k}
    (hz : z ∈ frontier A) : refl₂ z ∈ frontier A := by
  obtain ⟨L, hL⟩ := exists_cle_refl₂ (k := k)
  have hLA : L ⁻¹' A = A := by
    ext w
    rw [mem_preimage, hL]
    exact (hsymm.2.1 w).symm
  rw [← hL]
  exact frontier_preimage_cle L hLA hz

private theorem foldQ_mem_frontier {A : Set (Space k)} (hsymm : IsNSymm A) {z : Space k}
    (hz : z ∈ frontier A) : foldQ z ∈ frontier A := by
  rcases le_or_gt 0 z.1.re with h1 | h1 <;> rcases le_or_gt 0 z.1.im with h2 | h2
  · rwa [foldQ_eq_self h1 h2]
  · have : foldQ z = refl₂ z := Prod.ext (Complex.ext
      (by rw [foldQ_re, abs_of_nonneg h1]; simp [refl₂])
      (by rw [foldQ_im, abs_of_neg h2]; simp [refl₂])) rfl
    rw [this]
    exact refl₂_mem_frontier hsymm hz
  · have : foldQ z = refl₁ z := Prod.ext (Complex.ext
      (by rw [foldQ_re, abs_of_neg h1]; simp [refl₁])
      (by rw [foldQ_im, abs_of_nonneg h2]; simp [refl₁])) rfl
    rw [this]
    exact refl₁_mem_frontier hsymm hz
  · have : foldQ z = refl₁ (refl₂ z) := Prod.ext (Complex.ext
      (by rw [foldQ_re, abs_of_neg h1]; simp [refl₁, refl₂])
      (by rw [foldQ_im, abs_of_neg h2]; simp [refl₁, refl₂])) rfl
    rw [this]
    exact refl₁_mem_frontier hsymm (refl₂_mem_frontier hsymm hz)

private theorem foldQ_ne_zero {z : Space k} (hz : z ≠ 0) : foldQ z ≠ 0 := by
  intro h
  apply hz
  have h1 : (foldQ z).1.re = 0 := by rw [h]; rfl
  have h2 : (foldQ z).1.im = 0 := by rw [h]; rfl
  have h3 : (foldQ z).2 = 0 := by rw [h]; rfl
  rw [foldQ_re, abs_eq_zero] at h1
  rw [foldQ_im, abs_eq_zero] at h2
  exact Prod.ext (Complex.ext h1 h2) h3

private theorem foldQ_image {A : Set (Space k)} (hsymm : IsNSymm A) :
    foldQ '' (frontier A \ {0}) = (frontier A \ {0}) ∩ {z | 0 ≤ z.1.re ∧ 0 ≤ z.1.im} := by
  ext z
  constructor
  · rintro ⟨w, ⟨hwF, hw0⟩, rfl⟩
    refine ⟨⟨foldQ_mem_frontier hsymm hwF, ?_⟩, ?_⟩
    · exact foldQ_ne_zero (fun h => hw0 (mem_singleton_iff.2 h))
    · rw [Set.mem_ofPred_eq, foldQ_re, foldQ_im]
      exact ⟨abs_nonneg _, abs_nonneg _⟩
  · rintro ⟨hz, hq⟩
    rw [Set.mem_ofPred_eq] at hq
    exact ⟨z, hz, foldQ_eq_self hq.1 hq.2⟩

/-- The part of the regular boundary in the closed quadrant is connected. -/
theorem closedQuadrant_frontier_preconnected {A : Set (Space k)} (hsymm : IsNSymm A)
    (hconn : IsPreconnected (frontier A \ {0})) :
    IsPreconnected ((frontier A \ {0}) ∩ {z | 0 ≤ z.1.re ∧ 0 ≤ z.1.im}) := by
  rw [← foldQ_image hsymm]
  exact hconn.image _ continuous_foldQ.continuousOn

/-- The coordinate `x₁` as a continuous linear functional. -/
private def reL : Space k →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℝ))

/-- The coordinate `x₂` as a continuous linear functional. -/
private def imL : Space k →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (Fin k → ℝ))

private theorem reL_apply (z : Space k) : reL z = z.1.re := by simp [reL]

private theorem imL_apply (z : Space k) : imL z = z.1.im := by simp [imL]

private theorem convex_imp_pos (P : Prop) (c : Space k →L[ℝ] ℝ) :
    Convex ℝ {b : Space k | P → 0 < c b} := by
  by_cases hP : P
  · have h : {b : Space k | P → 0 < c b} = c ⁻¹' Ioi 0 := by
      ext b
      simp [hP]
    rw [h]
    exact (convex_Ioi 0).linear_preimage (c : Space k →ₗ[ℝ] ℝ)
  · have h : {b : Space k | P → 0 < c b} = univ := by
      ext b
      simp [hP]
    rw [h]
    exact convex_univ

/-- A coordinate direction along which the derivative of a defining function does not
vanish, and which is not `e₁` (resp. `e₂`) when `x₁ = 0` (resp. `x₂ = 0`) at `p`. -/
private theorem exists_good_dir {A U : Set (Space k)} {f : Space k → ℝ} (hsymm : IsNSymm A)
    (hf : IsDefiningFunction A U f) {p : Space k} (hp : p ∈ frontier A) (hpU : p ∈ U)
    (hre : 0 ≤ p.1.re) (him : 0 ≤ p.1.im) :
    ∃ w : Space k, fderiv ℝ f p w ≠ 0 ∧ (w.1.re = 0 ∨ 0 < p.1.re) ∧
      (w.1.im = 0 ∨ 0 < p.1.im) := by
  by_cases h1 : fderiv ℝ f p e₁ = 0
  · by_cases h2 : fderiv ℝ f p e₂ = 0
    · by_cases h3 : ∃ j, fderiv ℝ f p (eY j) ≠ 0
      · obtain ⟨j, hj⟩ := h3
        exact ⟨eY j, hj, Or.inl (by simp [eY]), Or.inl (by simp [eY])⟩
      · push Not at h3
        exfalso
        apply hf.2.2.1 p hpU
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
    · refine ⟨e₂, h2, Or.inl (by simp [e₂]), Or.inr ?_⟩
      refine lt_of_le_of_ne him fun h => h2 ?_
      exact fderiv_e₂_eq_zero hsymm hf hp hpU h.symm
  · refine ⟨e₁, h1, Or.inr ?_, Or.inl (by simp [e₁])⟩
    refine lt_of_le_of_ne hre fun h => h1 ?_
    exact fderiv_e₁_eq_zero hsymm hf hp hpU h.symm

/-- Near a regular boundary point of the closed quadrant, the boundary in the open
quadrant is nonempty and connected, in arbitrarily small neighbourhoods. -/
theorem exists_nhds_quadrant_frontier (h2 : Assumed_Theorem_2) {A : Set (Space k)}
    (hA : Standing A) {p : Space k} (hp : p ∈ frontier A) (hp0 : p ≠ 0)
    (hre : 0 ≤ p.1.re) (him : 0 ≤ p.1.im) :
    ∀ W ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ W ∧ IsPreconnected (V ∩ (frontier A ∩ quadrant k)) ∧
      (V ∩ (frontier A ∩ quadrant k)).Nonempty := by
  intro W hW
  have hsymm : IsNSymm A := hA.isMin.2.1
  obtain ⟨U, f, hpU, hf, -⟩ := exists_definingFunction h2 hA hp hp0
  obtain ⟨w, hw, hw1, hw2⟩ := exists_good_dir hsymm hf hp hpU hre him
  set ℓ : Space k →L[ℝ] ℝ := (fderiv ℝ f p w)⁻¹ • fderiv ℝ f p with hℓdef
  have hℓ : ℓ w = 1 := by simp [ℓ, hw]
  obtain ⟨Ψ, hpΨ, hΨU, hΨ⟩ := exists_straightening hf.1 hf.2.1 hpU w ℓ hℓ hw
  have hℓΨ : ∀ q ∈ Ψ.source, ℓ (Ψ q) = f q := by
    intro q hq
    rw [hΨ q hq, map_add, map_smul, hℓ, smul_eq_mul, mul_one]
    ring
  have hreΨ : ∀ q ∈ Ψ.source, w.1.re = 0 → (Ψ q).1.re = q.1.re := by
    intro q hq h
    rw [hΨ q hq]
    simp [h]
  have himΨ : ∀ q ∈ Ψ.source, w.1.im = 0 → (Ψ q).1.im = q.1.im := by
    intro q hq h
    rw [hΨ q hq]
    simp [h]
  have hfp : f p = 0 := by
    have : p ∈ frontier A ∩ U := ⟨hp, hpU⟩
    rw [hf.2.2.2.2] at this
    exact this.2
  -- a neighbourhood of `p` in `W` on which the positive coordinates of `p` stay positive
  have hO : ∀ᶠ q in 𝓝 p, q ∈ W ∧ (0 < p.1.re → 0 < q.1.re) ∧ (0 < p.1.im → 0 < q.1.im) := by
    have hW' : ∀ᶠ q in 𝓝 p, q ∈ W := hW
    refine Filter.Eventually.and hW' (Filter.Eventually.and ?_ ?_)
    · by_cases h : 0 < p.1.re
      · have hc : Continuous fun q : Space k => q.1.re := by fun_prop
        exact ((hc.tendsto p).eventually (lt_mem_nhds h)).mono fun q hq _ => hq
      · exact Eventually.of_forall fun q h' => absurd h' h
    · by_cases h : 0 < p.1.im
      · have hc : Continuous fun q : Space k => q.1.im := by fun_prop
        exact ((hc.tendsto p).eventually (lt_mem_nhds h)).mono fun q hq _ => hq
      · exact Eventually.of_forall fun q h' => absurd h' h
  have hpt : Ψ p ∈ Ψ.target := Ψ.map_source hpΨ
  have hT : ∀ᶠ b in 𝓝 (Ψ p), b ∈ Ψ.target ∧ (Ψ.symm b ∈ W ∧
      (0 < p.1.re → 0 < (Ψ.symm b).1.re) ∧ (0 < p.1.im → 0 < (Ψ.symm b).1.im)) := by
    have ht' : ∀ᶠ b in 𝓝 (Ψ p), b ∈ Ψ.target := Ψ.open_target.mem_nhds hpt
    refine Filter.Eventually.and ht' ?_
    have hc := Ψ.continuousAt_symm hpt
    rw [ContinuousAt, Ψ.left_inv hpΨ] at hc
    exact hc.eventually hO
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff.1 hT
  set B := Metric.ball (Ψ p) r with hBdef
  have hB' : ∀ b ∈ B, b ∈ Ψ.target ∧ (Ψ.symm b ∈ W ∧
      (0 < p.1.re → 0 < (Ψ.symm b).1.re) ∧ (0 < p.1.im → 0 < (Ψ.symm b).1.im)) :=
    fun b hb => hB (Metric.mem_ball.1 hb)
  have hBt : B ⊆ Ψ.target := fun b hb => (hB' b hb).1
  set S : Set (Space k) := B ∩ ℓ ⁻¹' {0} ∩ {b | w.1.re = 0 → 0 < reL b} ∩
    {b | w.1.im = 0 → 0 < imL b} with hSdef
  have hSconv : Convex ℝ S :=
    (((convex_ball _ _).inter ((convex_singleton 0).linear_preimage
      (ℓ : Space k →ₗ[ℝ] ℝ))).inter (convex_imp_pos _ _)).inter (convex_imp_pos _ _)
  have hkey : Ψ.symm '' B ∩ (frontier A ∩ quadrant k) = Ψ.symm '' S := by
    ext q
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hF, hQ⟩
      have hbt := hBt hb
      have hs := Ψ.map_target hbt
      have hΨb : Ψ (Ψ.symm b) = b := Ψ.right_inv hbt
      simp only [quadrant, Set.mem_ofPred_eq] at hQ
      refine ⟨b, ⟨⟨⟨hb, ?_⟩, ?_⟩, ?_⟩, rfl⟩
      · have h0 : Ψ.symm b ∈ frontier A ∩ U := ⟨hF, hΨU hs⟩
        rw [hf.2.2.2.2] at h0
        rw [mem_preimage, mem_singleton_iff, ← hΨb, hℓΨ _ hs]
        exact h0.2
      · rw [Set.mem_ofPred_eq]
        intro h0
        have := hreΨ _ hs h0
        rw [hΨb] at this
        rw [reL_apply, this]
        exact hQ.1
      · rw [Set.mem_ofPred_eq]
        intro h0
        have := himΨ _ hs h0
        rw [hΨb] at this
        rw [imL_apply, this]
        exact hQ.2
    · rintro ⟨b, ⟨⟨⟨hb, hℓb⟩, h1⟩, h2⟩, rfl⟩
      have hbt := hBt hb
      have hs := Ψ.map_target hbt
      have hΨb : Ψ (Ψ.symm b) = b := Ψ.right_inv hbt
      rw [mem_preimage, mem_singleton_iff] at hℓb
      rw [Set.mem_ofPred_eq] at h1 h2
      refine ⟨⟨b, hb, rfl⟩, ?_, ?_⟩
      · have h0 : Ψ.symm b ∈ {q | q ∈ U ∧ f q = 0} := by
          rw [Set.mem_ofPred_eq]
          refine ⟨hΨU hs, ?_⟩
          rw [← hℓΨ _ hs, hΨb]
          exact hℓb
        rw [← hf.2.2.2.2] at h0
        exact h0.1
      · simp only [quadrant, Set.mem_ofPred_eq]
        constructor
        · rcases hw1 with h0 | hpos
          · have := hreΨ _ hs h0
            rw [hΨb] at this
            rw [← this, ← reL_apply]
            exact h1 h0
          · exact (hB' b hb).2.2.1 hpos
        · rcases hw2 with h0 | hpos
          · have := himΨ _ hs h0
            rw [hΨb] at this
            rw [← this, ← imL_apply]
            exact h2 h0
          · exact (hB' b hb).2.2.2 hpos
  refine ⟨Ψ.symm '' B, ?_, ?_, ?_, ?_⟩
  · rw [Ψ.symm_image_eq_source_inter_preimage hBt]
    exact (Ψ.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      (Set.mem_inter hpΨ (Set.mem_preimage.2 (Metric.mem_ball_self hr)))
  · rintro _ ⟨b, hb, rfl⟩
    exact (hB' b hb).2.1
  · rw [hkey]
    exact hSconv.isPreconnected.image _ (Ψ.continuousOn_symm.mono fun b hb => hBt hb.1.1.1)
  · rw [hkey]
    set d : Space k := e₁ + e₂ - ℓ (e₁ + e₂) • w with hd
    set t : ℝ := r / (2 * (‖d‖ + 1)) with ht
    have htpos : 0 < t := by positivity
    have htd : t * ‖d‖ < r := by
      rw [ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg d]
    have hℓd : ℓ d = 0 := by
      rw [hd, map_sub, map_smul, hℓ, smul_eq_mul, mul_one, sub_self]
    have hd1 : w.1.re = 0 → d.1.re = 1 := by
      intro h0
      simp [hd, e₁, e₂, h0]
    have hd2 : w.1.im = 0 → d.1.im = 1 := by
      intro h0
      simp [hd, e₁, e₂, h0]
    refine ⟨Ψ.symm (Ψ p + t • d), Ψ p + t • d, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, rfl⟩
    · rw [hBdef, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg htpos.le]
      exact htd
    · rw [mem_preimage, mem_singleton_iff, map_add, map_smul, hℓd, smul_zero, add_zero,
        hℓΨ p hpΨ, hfp]
    · rw [Set.mem_ofPred_eq]
      intro h0
      rw [reL_apply, Prod.fst_add, Complex.add_re, Prod.smul_fst, Complex.smul_re, hd1 h0,
        hreΨ p hpΨ h0, smul_eq_mul, mul_one]
      linarith
    · rw [Set.mem_ofPred_eq]
      intro h0
      rw [imL_apply, Prod.fst_add, Complex.add_im, Prod.smul_fst, Complex.smul_im, hd2 h0,
        himΨ p hpΨ h0, smul_eq_mul, mul_one]
      linarith

/-- T3: if the regular part of the boundary is nonempty, so is its part in the open
quadrant. -/
theorem quadrant_frontier_nonempty (h2 : Assumed_Theorem_2) {A : Set (Space k)}
    (hA : Standing A) (hne : (frontier A \ {0}).Nonempty) :
    (frontier A ∩ quadrant k).Nonempty := by
  obtain ⟨z, hz⟩ := hne
  have hfz : foldQ z ∈ (frontier A \ {0}) ∩ {z | 0 ≤ z.1.re ∧ 0 ≤ z.1.im} := by
    rw [← foldQ_image hA.isMin.2.1]
    exact mem_image_of_mem _ hz
  obtain ⟨⟨hF, h0⟩, hq⟩ := hfz
  rw [Set.mem_ofPred_eq] at hq
  obtain ⟨V, -, -, -, x, -, hx⟩ := exists_nhds_quadrant_frontier h2 hA hF
    (fun h => h0 (mem_singleton_iff.2 h)) hq.1 hq.2 univ univ_mem
  exact ⟨x, hx⟩

/-- T3: if the regular part of the boundary is connected, so is its part in the open
quadrant. -/
theorem quadrant_frontier_preconnected (h2 : Assumed_Theorem_2) {A : Set (Space k)}
    (hA : Standing A) (hconn : IsPreconnected (frontier A \ {0})) :
    IsPreconnected (frontier A ∩ quadrant k) := by
  have hsymm : IsNSymm A := hA.isMin.2.1
  refine isPreconnected_of_dense_of_local (closedQuadrant_frontier_preconnected hsymm hconn)
    ?_ ?_ ?_
  · rintro q ⟨hF, hQ⟩
    simp only [quadrant, Set.mem_ofPred_eq] at hQ
    refine ⟨⟨hF, fun h => ?_⟩, ?_⟩
    · rw [mem_singleton_iff] at h
      have : q.1.re = 0 := by rw [h]; rfl
      linarith [hQ.1]
    · rw [Set.mem_ofPred_eq]
      exact ⟨hQ.1.le, hQ.2.le⟩
  · rintro x ⟨⟨hF, h0⟩, hq⟩
    rw [Set.mem_ofPred_eq] at hq
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨V, -, hVW, -, y, hyV, hy⟩ := exists_nhds_quadrant_frontier h2 hA hF
      (fun h => h0 (mem_singleton_iff.2 h)) hq.1 hq.2 W hW
    exact ⟨y, hVW hyV, hy⟩
  · rintro x ⟨⟨⟨hF, h0⟩, hq⟩, -⟩
    rw [Set.mem_ofPred_eq] at hq
    obtain ⟨V, hV, -, hVp, -⟩ := exists_nhds_quadrant_frontier h2 hA hF
      (fun h => h0 (mem_singleton_iff.2 h)) hq.1 hq.2 univ univ_mem
    exact ⟨V, hV, hVp⟩

end DoubleArc

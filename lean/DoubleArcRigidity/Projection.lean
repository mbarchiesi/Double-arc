import DoubleArcRigidity.Defs2
import DoubleArcRigidity.Fibres
import DoubleArcRigidity.Local

/-!
# The projection identity when `u > 0`

Step T8, equation (5.4) of the paper: if `u = X · ν^A > 0` on the boundary in the open
quadrant, then `proj '' (frontier A ∩ quadrant k) = Omega A`, this set is open, and
alternative (ii) holds.

Route. A point `p` of the open quadrant is `pt r θ y` with `r = ‖p.1‖ > 0` and
`θ = Complex.arg p.1 ∈ (0, π/2)`, and `rot t (pt r θ y) = pt r (θ + t) y`.
* `exists_sidesP`. For `p ∈ frontier A` in the open quadrant take a defining function `f`
  at `p` (`exists_definingFunction`); the curve `t ↦ rot t p` has velocity `rotField p`,
  so by `IsDefiningFunction.eventually_of_deriv_pos` the fibre through `p` contains an
  interval of angles just below `θ` in `A` and an interval just above `θ` in `ext A`.
* `proj_mem_Omega_of_rotPos`. By `exists_sidesP` the quadrant section has measure
  strictly between `0` and `π/2`; conclude with `beta_eq_volume_quadSection`.
* `exists_frontier_on_arcP`. An arc of a circular fibre from a point of the open set `A`
  to a point outside `A` meets `frontier A`: otherwise the arc, which is connected, would
  be covered by the disjoint open sets `A` and `ext A` and meet both.
* `exists_frontier_of_mem_Omega`. For `q = (r, y) ∈ Omega A` the quadrant section has
  measure in `(0, π/2)` (`beta_eq_volume_quadSection`), so it is nonempty and omits some
  angle `φ ∈ (0, π/2)`. It contains `0` or `π/2` (`hend`), and the arc between that angle
  and `φ` meets `frontier A` (`exists_frontier_on_arcP`) at an angle inside `(0, π/2)`,
  because the open set `A` contains no point of its frontier.
* `isOpen_proj_image_of_rotPos`. Let `p₀ = pt r₀ θ₀ y₀` be in the set. By `exists_sidesP`
  there is `δ > 0` with `[θ₀ - δ, θ₀ + δ] ⊆ (0, π/2)`, `pt r₀ (θ₀ - δ) y₀ ∈ A` and
  `pt r₀ (θ₀ + δ) y₀ ∈ ext A`. Both sets are open, so the same holds for `(r, y)` close to
  `(r₀, y₀)`, and the arc between the two angles meets `frontier A`
  (`exists_frontier_on_arcP`) at a point of the open quadrant that `proj` sends to
  `(r, y)`.
* `alternativeII_of_rotPos`: the two inclusions give
  `proj '' (frontier A ∩ quadrant k) = Omega A`; the image of a preconnected set under
  the continuous map `proj` is preconnected; the last clause of `AlternativeII` is
  `exists_definingFunction` with `hpos`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-! ## Helpers on `pt`, `rot` and the exterior -/

private lemma continuous_ptP {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    {h : α → Fin k → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun q => pt (f q) (g q) (h q)) := by
  unfold pt; fun_prop

private lemma pt_reP (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.re = r * Real.cos θ := by
  simp [pt, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma pt_imP (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.im = r * Real.sin θ := by
  simp [pt, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma pt_normP {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (y : Fin k → ℝ) : ‖(pt r θ y).1‖ = r := by
  simp [pt, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

private lemma rot_ptP (s r θ : ℝ) (y : Fin k → ℝ) : rot s (pt r θ y) = pt r (θ + s) y := by
  simp only [rot, pt]
  refine Prod.ext ?_ rfl
  show Complex.exp ((s : ℂ) * Complex.I) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
    (r : ℂ) * Complex.exp (((θ + s : ℝ) : ℂ) * Complex.I)
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast; ring

private lemma hasDerivAt_rotP (q : Space k) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rot s q) (rotField (rot t q)) t := by
  have h1 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) * q.1)
      (Complex.I * (Complex.exp ((t : ℂ) * Complex.I) * q.1)) t := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp.mul_const q.1
    have e : ∀ x : ℝ, Complex.ofRealCLM x = (x : ℂ) := fun x => rfl
    simp only [e, Complex.ofReal_one, one_mul] at this
    convert this using 1
    ring
  have h2 : HasDerivAt (fun _ : ℝ => q.2) 0 t := hasDerivAt_const _ _
  exact h1.prodMk h2

private lemma pt_argP (p : Space k) : pt ‖p.1‖ (Complex.arg p.1) p.2 = p :=
  Prod.ext (Complex.norm_mul_exp_arg_mul_I p.1) rfl

private lemma proj_ptP {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (y : Fin k → ℝ) : proj (pt r θ y) = (r, y) := by
  show (‖(pt r θ y).1‖, (pt r θ y).2) = (r, y)
  rw [pt_normP hr]
  rfl

private lemma exists_nhds_ptP {O : Set (Space k)} (hO : IsOpen O) {r θ : ℝ}
    {y : Fin k → ℝ} (h : pt r θ y ∈ O) :
    ∃ N ∈ 𝓝 (r, y), ∃ ε > 0, ∀ p ∈ N, ∀ φ : ℝ, |φ - θ| < ε → pt p.1 φ p.2 ∈ O := by
  have hc : Continuous (fun q : (ℝ × (Fin k → ℝ)) × ℝ => pt q.1.1 q.2 q.1.2) :=
    continuous_ptP (continuous_fst.comp continuous_fst) continuous_snd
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

private lemma isOpen_extP (A : Set (Space k)) : IsOpen (ext A) :=
  isClosed_closure.isOpen_compl

private lemma notMem_of_extP {A : Set (Space k)} {x : Space k} (h : x ∈ ext A) : x ∉ A := by
  intro hx
  have h' : x ∈ (closure A)ᶜ := h
  exact (Set.mem_compl_iff _ _).1 h' (subset_closure hx)

private lemma mem_quadSectionP {A : Set (Space k)} {r θ : ℝ} {y : Fin k → ℝ} :
    θ ∈ quadSection A r y ↔ θ ∈ Icc 0 (π / 2) ∧ pt r θ y ∈ A := Iff.rfl

private lemma quadrant_factsP {p : Space k} (hp : p ∈ quadrant k) :
    0 < ‖p.1‖ ∧ 0 < Complex.arg p.1 ∧ Complex.arg p.1 < π / 2 := by
  obtain ⟨hre, him⟩ : 0 < p.1.re ∧ 0 < p.1.im := hp
  refine ⟨norm_pos_iff.2 (fun h0 => by rw [h0] at hre; simp at hre), ?_,
    Complex.arg_lt_pi_div_two_iff.2 (Or.inl hre)⟩
  refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) (fun h0 => ?_)
  have := (Complex.arg_eq_zero_iff.1 h0.symm).2
  linarith

private lemma pt_mem_quadrantP {r θ : ℝ} (hr : 0 < r) (h0 : 0 < θ) (h1 : θ < π / 2)
    (y : Fin k → ℝ) : pt r θ y ∈ quadrant k := by
  have hπ := Real.pi_pos
  show 0 < (pt r θ y).1.re ∧ 0 < (pt r θ y).1.im
  rw [pt_reP, pt_imP]
  exact ⟨mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩),
    mul_pos hr (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))⟩

/-- Along an arc of a circular fibre that starts in the open set `A` and ends outside it,
there is a point of `frontier A`. -/
private lemma exists_frontier_on_arcP {A : Set (Space k)} (hA : IsOpen A) (r : ℝ)
    (y : Fin k → ℝ) {a b : ℝ} (ha : pt r a y ∈ A) (hb : pt r b y ∉ A) :
    ∃ θ ∈ uIcc a b, pt r θ y ∈ frontier A := by
  by_contra hcon
  have hpc : IsPreconnected ((fun θ => pt r θ y) '' uIcc a b) :=
    isPreconnected_uIcc.image _
      (continuous_ptP continuous_const continuous_id continuous_const).continuousOn
  have hsub : (fun θ => pt r θ y) '' uIcc a b ⊆ A ∪ ext A := by
    rintro _ ⟨θ, hθ, rfl⟩
    by_cases h : pt r θ y ∈ A
    · exact Set.mem_union_left _ h
    · refine Set.mem_union_right _ ?_
      show pt r θ y ∈ (closure A)ᶜ
      refine Set.mem_compl fun hc => hcon ⟨θ, hθ, ?_⟩
      rw [hA.frontier_eq, Set.mem_sdiff]
      exact ⟨hc, h⟩
  rcases hpc.subset_or_subset hA (isOpen_extP A)
      (Set.disjoint_compl_right_iff_subset.2 subset_closure) hsub with h | h
  · exact hb (h ⟨b, right_mem_uIcc, rfl⟩)
  · exact notMem_of_extP (h ⟨a, left_mem_uIcc, rfl⟩) ha

/-- Bounds on the measure of a set of angles that contains an interval to the left of `θ`
and misses an interval to the right of `θ`. -/
private lemma toReal_volume_boundsP {Q : Set ℝ} {θ s : ℝ} (hs : 0 < s) (hθ : 0 ≤ θ)
    (hθs : θ + s ≤ π / 2)
    (h1 : Ioo (θ - s) θ ⊆ Q) (h2 : Disjoint Q (Ioo θ (θ + s))) (h3 : Q ⊆ Icc 0 (π / 2)) :
    0 < (volume Q).toReal ∧ (volume Q).toReal < π / 2 := by
  have hπ := Real.pi_pos
  have hfin : volume Q ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono h3)
  have hlow : ENNReal.ofReal s ≤ volume Q := by
    have := measure_mono (μ := volume) h1
    rwa [Real.volume_Ioo, show θ - (θ - s) = s by ring] at this
  have hsub : Ioo θ (θ + s) ⊆ Icc 0 (π / 2) :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc hθ hθs)
  have hup : volume Q + ENNReal.ofReal s ≤ ENNReal.ofReal (π / 2) := by
    have := measure_mono (μ := volume) (union_subset h3 hsub)
    rwa [measure_union h2 measurableSet_Ioo, Real.volume_Ioo, Real.volume_Icc,
      show θ + s - θ = s by ring, sub_zero] at this
  constructor
  · exact lt_of_lt_of_le hs ((ENNReal.ofReal_le_iff_le_toReal hfin).1 hlow)
  · rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hs.le,
      ENNReal.ofReal_le_ofReal_iff (by linarith)] at hup
    linarith

/-- The rotation flow through a boundary point of the open quadrant enters `A` just
before and the exterior just after. -/
private lemma exists_sidesP (h2 : Assumed_Theorem_2) {A : Set (Space k)} (hA : Standing A)
    (hpos : RotPos A) {p : Space k} (hp : p ∈ frontier A ∩ quadrant k) :
    ∃ s > 0, ∀ t ∈ Ioo 0 s, pt ‖p.1‖ (Complex.arg p.1 - t) p.2 ∈ A ∧
      pt ‖p.1‖ (Complex.arg p.1 + t) p.2 ∈ ext A := by
  obtain ⟨hpF, hpq⟩ := hp
  have hr := (quadrant_factsP hpq).1
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hr
  obtain ⟨U, f, hpU, hf, -⟩ := exists_definingFunction h2 hA hpF hp0
  have hv := hpos p ⟨hpF, hpq⟩ U f hpU hf
  have hc : HasDerivAt (fun t : ℝ => rot t p) (rotField p) 0 := by
    have := hasDerivAt_rotP p 0
    rwa [show rot 0 p = p by simp [rot]] at this
  obtain ⟨h1, h2'⟩ := hf.eventually_of_deriv_pos hpF hpU (by simp [rot]) hc hv
  obtain ⟨u, hu, hu1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  obtain ⟨l, hl, hl1⟩ :=
    (mem_nhdsLT_iff_exists_Ioo_subset' (show (-1 : ℝ) < 0 by norm_num)).1 h2'
  have hu0 : (0 : ℝ) < u := hu
  have hl0 : l < 0 := hl
  refine ⟨min u (-l), lt_min hu0 (neg_pos.2 hl0), fun t ht => ?_⟩
  have ht0 : 0 < t := ht.1
  have hts : t < min u (-l) := ht.2
  have htu : t < u := lt_of_lt_of_le hts (min_le_left _ _)
  have htl : t < -l := lt_of_lt_of_le hts (min_le_right _ _)
  have hA' : rot (-t) p ∈ A := hl1 ⟨by linarith, by linarith⟩
  have hE' : rot t p ∈ ext A := hu1 ⟨ht0, htu⟩
  rw [← pt_argP p, rot_ptP] at hA' hE'
  rw [sub_eq_add_neg]
  exact ⟨hA', hE'⟩


theorem proj_mem_Omega_of_rotPos (h2 : Assumed_Theorem_2) {A : Set (Space k)}
    (hA : Standing A) (hpos : RotPos A) {p : Space k} (hp : p ∈ frontier A ∩ quadrant k) :
    proj p ∈ Omega A := by
  obtain ⟨s, hs, hside⟩ := exists_sidesP h2 hA hpos hp
  obtain ⟨hr, hθ0, hθ1⟩ := quadrant_factsP hp.2
  have hmeas : MeasurableSet A := hA.isMin.1
  have hsymm : IsNSymm A := hA.isMin.2.1
  set r := ‖p.1‖ with hrdef
  set θ := Complex.arg p.1 with hθdef
  set y := p.2 with hydef
  show 0 < r ∧ 0 < beta A r y ∧ beta A r y < π / 2
  rw [beta_eq_volume_quadSection hmeas hsymm]
  set s' := min s (min θ (π / 2 - θ)) with hs'
  have hs'0 : 0 < s' := lt_min hs (lt_min hθ0 (by linarith))
  have hs's : s' ≤ s := min_le_left _ _
  have hs'θ : s' ≤ θ := (min_le_right _ _).trans (min_le_left _ _)
  have hs'θ' : s' ≤ π / 2 - θ := (min_le_right _ _).trans (min_le_right _ _)
  have hb := toReal_volume_boundsP (Q := quadSection A r y) hs'0 hθ0.le (by linarith)
    (fun t ht => ?_) (Set.disjoint_left.2 fun t htQ htI => ?_)
    (fun t ht => (mem_quadSectionP.1 ht).1)
  · exact ⟨hr, hb⟩
  · have ht1 : θ - s' < t := ht.1
    have ht2 : t < θ := ht.2
    have h := (hside (θ - t) ⟨by linarith, by linarith⟩).1
    rw [sub_sub_cancel] at h
    exact mem_quadSectionP.2 ⟨⟨by linarith, by linarith⟩, h⟩
  · have ht1 : θ < t := htI.1
    have ht2 : t < θ + s' := htI.2
    have h := (hside (t - θ) ⟨by linarith, by linarith⟩).2
    rw [add_sub_cancel] at h
    exact notMem_of_extP h (mem_quadSectionP.1 htQ).2

theorem exists_frontier_of_mem_Omega {A : Set (Space k)} (hopen : IsOpen A)
    (hmeas : MeasurableSet A) (hsymm : IsNSymm A)
    (hord : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection A r y).OrdConnected)
    (hend : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection A r y).Nonempty →
      pt r 0 y ∈ A ∨ pt r (π / 2) y ∈ A)
    {q : ℝ × (Fin k → ℝ)} (hq : q ∈ Omega A) :
    ∃ p ∈ frontier A ∩ quadrant k, proj p = q := by
  have hπ := Real.pi_pos
  obtain ⟨r, y⟩ := q
  obtain ⟨hr, hb0, hb1⟩ : 0 < r ∧ 0 < beta A r y ∧ beta A r y < π / 2 := hq
  rw [beta_eq_volume_quadSection hmeas hsymm] at hb0 hb1
  have hfin : volume (quadSection A r y) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (fun t ht => (mem_quadSectionP.1 ht).1))
  have hne : (quadSection A r y).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hb0
    simp at hb0
  obtain ⟨φ, hφ, hφA⟩ : ∃ φ ∈ Ioo 0 (π / 2), pt r φ y ∉ A := by
    by_contra h
    have hsub : Ioo 0 (π / 2) ⊆ quadSection A r y := fun t ht =>
      mem_quadSectionP.2 ⟨Ioo_subset_Icc_self ht, by_contra fun h' => h ⟨t, ht, h'⟩⟩
    have hle := measure_mono (μ := volume) hsub
    rw [Real.volume_Ioo, sub_zero] at hle
    have := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hle
    linarith
  have hφ0 : 0 < φ := hφ.1
  have hφ1 : φ < π / 2 := hφ.2
  have hfr : ∀ θ, pt r θ y ∈ A → pt r θ y ∉ frontier A := fun θ h1 h2 => by
    have : pt r θ y ∈ A ∩ frontier A := ⟨h1, h2⟩
    rw [hopen.inter_frontier_eq] at this
    exact this
  rcases hend r hr y hne with h0 | h1
  · obtain ⟨θ, hθ, hθF⟩ := exists_frontier_on_arcP hopen r y h0 hφA
    rw [uIcc_of_le hφ0.le] at hθ
    have hθ0 : 0 < θ := by
      refine lt_of_le_of_ne hθ.1 fun he => ?_
      rw [← he] at hθF
      exact hfr 0 h0 hθF
    exact ⟨pt r θ y, ⟨hθF, pt_mem_quadrantP hr hθ0 (by linarith [hθ.2]) y⟩,
      proj_ptP hr.le θ y⟩
  · obtain ⟨θ, hθ, hθF⟩ := exists_frontier_on_arcP hopen r y h1 hφA
    rw [uIcc_of_ge hφ1.le] at hθ
    have hθ1 : θ < π / 2 := by
      refine lt_of_le_of_ne hθ.2 fun he => ?_
      rw [he] at hθF
      exact hfr _ h1 hθF
    exact ⟨pt r θ y, ⟨hθF, pt_mem_quadrantP hr (by linarith [hθ.1]) hθ1 y⟩,
      proj_ptP hr.le θ y⟩

theorem isOpen_proj_image_of_rotPos (h2 : Assumed_Theorem_2) {A : Set (Space k)}
    (hA : Standing A) (hpos : RotPos A) : IsOpen (proj '' (frontier A ∩ quadrant k)) := by
  have hπ := Real.pi_pos
  have hAo : IsOpen A := (h2 k A hA.isMin hA.precise).1
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨s, hs, hside⟩ := exists_sidesP h2 hA hpos hp
  obtain ⟨hr, hθ0, hθ1⟩ := quadrant_factsP hp.2
  set r := ‖p.1‖ with hrdef
  set θ := Complex.arg p.1 with hθdef
  set y := p.2 with hydef
  set δ := min (s / 2) (min (θ / 2) ((π / 2 - θ) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδs : δ ≤ s / 2 := min_le_left _ _
  have hδθ : δ ≤ θ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδθ' : δ ≤ (π / 2 - θ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ha : pt r (θ - δ) y ∈ A := (hside δ ⟨hδ0, by linarith⟩).1
  have hb : pt r (θ + δ) y ∈ ext A := (hside δ ⟨hδ0, by linarith⟩).2
  obtain ⟨N₁, hN₁, ε₁, hε₁, h₁⟩ := exists_nhds_ptP hAo ha
  obtain ⟨N₂, hN₂, ε₂, hε₂, h₂⟩ := exists_nhds_ptP (isOpen_extP A) hb
  have hN₃ : ∀ᶠ q : ℝ × (Fin k → ℝ) in 𝓝 (r, y), q.1 ∈ Ioi 0 :=
    (continuous_fst.tendsto (r, y)).eventually_mem (Ioi_mem_nhds hr)
  show proj '' (frontier A ∩ quadrant k) ∈ 𝓝 (r, y)
  filter_upwards [hN₁, hN₂, hN₃] with q hq1 hq2 hq3
  have hq0 : 0 < q.1 := hq3
  have hqa : pt q.1 (θ - δ) q.2 ∈ A := h₁ q hq1 (θ - δ) (by rw [sub_self, abs_zero]; exact hε₁)
  have hqb : pt q.1 (θ + δ) q.2 ∈ ext A :=
    h₂ q hq2 (θ + δ) (by rw [sub_self, abs_zero]; exact hε₂)
  obtain ⟨θ', hθ', hθ'F⟩ := exists_frontier_on_arcP hAo q.1 q.2 hqa (notMem_of_extP hqb)
  rw [uIcc_of_le (by linarith)] at hθ'
  have h1 := hθ'.1
  have h2 := hθ'.2
  refine ⟨pt q.1 θ' q.2, ⟨hθ'F, pt_mem_quadrantP hq0 (by linarith) (by linarith) q.2⟩, ?_⟩
  exact proj_ptP hq0.le θ' q.2

/-- T8: if `u > 0` on the nonempty connected set `∂A ∩ (ℝ²₊ × ℝ^{n-2})`, then `Ω` is
open and connected and alternative (ii) holds. -/
theorem alternativeII_of_rotPos (h2 : Assumed_Theorem_2) {A : Set (Space k)}
    (hA : Standing A) (hpos : RotPos A) (hne : (frontier A ∩ quadrant k).Nonempty)
    (hconn : IsPreconnected (frontier A ∩ quadrant k))
    (hord : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection A r y).OrdConnected)
    (hend : ∀ r : ℝ, 0 < r → ∀ y : Fin k → ℝ, (quadSection A r y).Nonempty →
      pt r 0 y ∈ A ∨ pt r (π / 2) y ∈ A) :
    IsOpen (Omega A) ∧ IsPreconnected (Omega A) ∧ AlternativeII A := by
  have hAo : IsOpen A := (h2 k A hA.isMin hA.precise).1
  have heq : proj '' (frontier A ∩ quadrant k) = Omega A := by
    refine Set.Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact proj_mem_Omega_of_rotPos h2 hA hpos hp
    · obtain ⟨p, hp, hpq⟩ := exists_frontier_of_mem_Omega hAo hA.isMin.1 hA.isMin.2.1 hord
        hend hq
      exact ⟨p, hp, hpq⟩
  have hcont : Continuous (proj : Space k → ℝ × (Fin k → ℝ)) := by
    unfold proj; fun_prop
  refine ⟨heq ▸ isOpen_proj_image_of_rotPos h2 hA hpos,
    heq ▸ hconn.image _ hcont.continuousOn, heq ▸ hne.image _, heq, fun p hp => ?_⟩
  have hp0 : p ≠ 0 := by
    have hr := (quadrant_factsP hp.2).1
    rintro rfl
    simp at hr
  obtain ⟨U, f, hpU, hf, -⟩ := exists_definingFunction h2 hA hp.1 hp0
  exact ⟨U, f, hpU, hf, (hpos p hp U f hpU hf).ne'⟩

end DoubleArc

import DoubleArcRigidity.Defs2
import DoubleArcRigidity.Fibres
import DoubleArcRigidity.Local

/-!
# The rotation field: sign of `u`, and rotational invariance when `u = 0`

Steps T4a, T4 and T7. Both T4 and T7 leave the paper's route (which goes
through `X · Dχ_F` as a measure): the arguments here run along circles.

Route.
* `pt_mem_Fset_of_lt` (T4a). Let `p = pt r θ y`, `p' = pt r θ' y` with
  `0 < θ' < θ < π/2`, and `S = rot (θ' - θ)`, so `S p = p'`. For `ρ` small the ball
  `eball p ρ` lies in the open quadrant and so does its image `eball p' ρ`
  (`dot_rot`). A point `z` of the open quadrant is in `Fmu E` iff its angle
  `arccos (z.1.re / ‖z.1‖)` is less than `beta E ‖z.1‖ z.2`; `S` keeps `‖z.1‖` and
  `z.2` and decreases the angle, as long as the image stays in the quadrant. So
  `S '' (Fmu E ∩ eball p ρ) ⊆ Fmu E ∩ eball p' ρ`, and by `measurePreserving_rot`
  `volume (Fmu E ∩ eball p ρ) ≤ volume (Fmu E ∩ eball p' ρ)`. The ratio at `p` tends
  to `1`, and the ratio at `p'` is between it and `1`.
* `rotNonneg_Fset` (T4). Let `p ∈ frontier (Fset E)` in the open quadrant, `f` a
  defining function at `p`, and suppose `fderiv ℝ f p (rotField p) < 0`. The curve
  `t ↦ rot (-t) p` has velocity `-rotField p` at `0`, so by
  `IsDefiningFunction.eventually_of_deriv_pos`, for small `s > 0`,
  `rot (-s) p ∈ ext (Fset E)` and `rot s p ∈ Fset E`. Writing `p = pt r θ y`, this
  contradicts T4a.
* `rotField_fderiv_eq_zero` (first half of T7). In the other open quadrants use the
  reflections: `f ∘ L.symm` is a defining function at the reflected point
  (`IsDefiningFunction.comp_equiv`, `fderiv_comp_equiv`, `exists_cle_refl₁`,
  `exists_cle_refl₂`), and `rotField_refl₁`, `rotField_refl₂`. Where `p.1.re = 0`,
  `rotField p` is a multiple of `e₁` and `fderiv_e₁_eq_zero` applies; where
  `p.1.im = 0`, it is a multiple of `e₂`.
* `exists_bound_of_vanishing`. Choose `w` with `fderiv ℝ f p w > 0`; on a small convex
  neighbourhood `W` of `p` the derivative of `f` along `w` is at least `m > 0` and `g` is
  Lipschitz. For `q` close to `p` the function `s ↦ f (q + s • w)` is strictly
  increasing with slope at least `m`, so it vanishes at some `s₀` with
  `|s₀| ≤ |f q| / m`; then `g (q + s₀ • w) = 0` and
  `|g q| ≤ Lip(g) * |s₀| * ‖w‖`.
* `rot_image_eq_of_rotZero` (second half of T7). Let `q ∈ A`. If `q.1 = 0` then
  `rot t q = q`. If `q.1 ≠ 0`, the set `T = {t | rot t q ∈ A}` contains `0` and is open,
  since `A` is open; it is also closed, so it is the whole line. Indeed let `b` be a
  limit of points of `T` with `b ∉ T`. Then `p = rot b q ∈ frontier A`, `p ≠ 0`. Take the
  analytic defining function `f` at `p` (`exists_definingFunction`) and
  `g z = fderiv ℝ f z (rotField z)`, which is `C¹` and vanishes on `{f = 0}` by
  `rotField_fderiv_eq_zero`; so `|g| ≤ C |f|` near `p`. The function `h t = f (rot t q)`
  has `h' t = g (rot t q)`, so `|h'| ≤ C |h|` near `b` and `h b = 0`; by Grönwall
  (`eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`, for `h` and for
  `t ↦ h (-t)`) `h` vanishes near `b`. But `h < 0` at the points of `T` near `b`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

noncomputable section

namespace DoubleArc

variable {k : ℕ}

/-! ## T4a and T4 -/

private lemma rot_pt' (s r θ : ℝ) (y : Fin k → ℝ) : rot s (pt r θ y) = pt r (θ + s) y := by
  simp only [rot, pt]
  refine Prod.ext ?_ rfl
  show Complex.exp ((s : ℂ) * Complex.I) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
    (r : ℂ) * Complex.exp (((θ + s : ℝ) : ℂ) * Complex.I)
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast; ring

private lemma rot_re' (t : ℝ) (z : Space k) :
    (rot t z).1.re = Real.cos t * z.1.re - Real.sin t * z.1.im := by
  simp [rot, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma rot_im' (t : ℝ) (z : Space k) :
    (rot t z).1.im = Real.sin t * z.1.re + Real.cos t * z.1.im := by
  simp [rot, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

private lemma rot_norm' (t : ℝ) (z : Space k) : ‖(rot t z).1‖ = ‖z.1‖ := by
  simp [rot, Complex.norm_exp_ofReal_mul_I]

private lemma rot_sub' (t : ℝ) (z w : Space k) : rot t (z - w) = rot t z - rot t w :=
  Prod.ext (by simp [rot, mul_sub]) (by simp [rot])

private lemma pt_re' (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.re = r * Real.cos θ := by
  simp [pt, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma pt_im' (r θ : ℝ) (y : Fin k → ℝ) : (pt r θ y).1.im = r * Real.sin θ := by
  simp [pt, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma re_le_rot_re {d x y : ℝ} (hd : 0 < Real.sin d) (hy : 0 < y)
    (h : 0 < Real.cos d * y - Real.sin d * x) : x ≤ Real.cos d * x + Real.sin d * y := by
  have hc : Real.cos d ≤ 1 := Real.cos_le_one d
  have key : 0 ≤ Real.sin d * (Real.cos d * x + Real.sin d * y - x) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc) h.le, mul_nonneg hy.le (sub_nonneg.2 hc),
      Real.sin_sq_add_cos_sq d]
  have := (mul_nonneg_iff_of_pos_left hd).1 key
  linarith

private lemma rot_mem_Fmu {E : Set (Space k)} {d : ℝ} (hd : 0 < Real.sin d) {z : Space k}
    (hx : 0 < z.1.re) (hy : 0 < z.1.im) (him : 0 < (rot (-d) z).1.im) (hz : z ∈ Fmu E) :
    rot (-d) z ∈ Fmu E := by
  have hz' : z.1 ≠ 0 ∧ Real.arccos (|z.1.re| / ‖z.1‖) < beta E ‖z.1‖ z.2 := hz
  have hre : (rot (-d) z).1.re = Real.cos d * z.1.re + Real.sin d * z.1.im := by
    rw [rot_re', Real.cos_neg, Real.sin_neg]; ring
  have him' : (rot (-d) z).1.im = Real.cos d * z.1.im - Real.sin d * z.1.re := by
    rw [rot_im', Real.cos_neg, Real.sin_neg]; ring
  have hle := re_le_rot_re hd hy (him' ▸ him)
  rw [← hre] at hle
  have hn : 0 < ‖z.1‖ := norm_pos_iff.2 hz'.1
  show (rot (-d) z).1 ≠ 0 ∧ Real.arccos (|(rot (-d) z).1.re| / ‖(rot (-d) z).1‖) <
    beta E ‖(rot (-d) z).1‖ (rot (-d) z).2
  rw [rot_norm']
  refine ⟨?_, lt_of_le_of_lt ?_ hz'.2⟩
  · rw [← norm_pos_iff, rot_norm']; exact hn
  · apply Real.arccos_le_arccos
    apply div_le_div_of_nonneg_right _ hn.le
    rw [abs_of_pos hx, abs_of_pos (hx.trans_le hle)]
    exact hle

private lemma rot_measurableEmbedding (t : ℝ) :
    MeasurableEmbedding (rot t : Space k → Space k) := by
  obtain ⟨L, hL⟩ := exists_cle_rot (k := k) t
  have : (rot t : Space k → Space k) = L := funext fun z => (hL z).symm
  rw [this]
  exact L.toHomeomorph.measurableEmbedding

private lemma rot_mem_eball_iff (t : ℝ) (z p : Space k) (ρ : ℝ) :
    rot t z ∈ eball (rot t p) ρ ↔ z ∈ eball p ρ := by
  show dot (rot t z - rot t p) (rot t z - rot t p) < ρ ^ 2 ↔ dot (z - p) (z - p) < ρ ^ 2
  rw [← rot_sub', dot_rot]

/-- T4a: inside the open quadrant, `F` is monotone in the angle. -/
theorem pt_mem_Fset_of_lt (E : Set (Space k)) {r : ℝ} (hr : 0 < r) (y : Fin k → ℝ)
    {θ θ' : ℝ} (hθ' : 0 < θ') (hlt : θ' < θ) (hθ : θ < π / 2) (h : pt r θ y ∈ Fset E) :
    pt r θ' y ∈ Fset E := by
  set p : Space k := pt r θ y with hp
  set p' : Space k := pt r θ' y with hp'
  set d := θ - θ' with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hsin : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])
  have hSp : rot (-d) p = p' := by
    rw [hp, rot_pt', hp']; congr 1; rw [hd]; ring
  set W : Set (Space k) := {z : Space k | 0 < z.1.re} ∩ {z : Space k | 0 < z.1.im} ∩
    {z : Space k | 0 < (rot (-d) z).1.im} with hW
  have hWo : IsOpen W := by
    refine ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)).inter
      (isOpen_lt continuous_const ?_)
    · fun_prop
    · fun_prop
    · simp only [rot_im']; fun_prop
  have hpW : p ∈ W := by
    have h1 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
    have h2 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by linarith [Real.pi_pos])
    have h3 : 0 < Real.sin θ' := Real.sin_pos_of_pos_of_lt_pi hθ'
      (by linarith [Real.pi_pos])
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show 0 < p.1.re
      rw [hp, pt_re']; positivity
    · show 0 < p.1.im
      rw [hp, pt_im']; positivity
    · show 0 < (rot (-d) p).1.im
      rw [hSp, hp', pt_im']; positivity
  obtain ⟨ρ, hρ, hsub⟩ := exists_eball_subset (hWo.mem_nhds hpW)
  have hmp := measurePreserving_rot (k := k) (-d)
  have hemb := rot_measurableEmbedding (k := k) (-d)
  have hpre : ∀ ρ' : ℝ, rot (-d) ⁻¹' eball p' ρ' = eball p ρ' := fun ρ' =>
    Set.ext fun z => by rw [Set.mem_preimage, ← hSp, rot_mem_eball_iff]
  have hball : ∀ ρ' : ℝ, volume (eball p ρ') = volume (eball p' ρ') := by
    intro ρ'
    rw [← hpre, hmp.measure_preimage_emb hemb]
  have hle : ∀ ρ' ∈ Ioo 0 ρ, volume (Fmu E ∩ eball p ρ') ≤ volume (Fmu E ∩ eball p' ρ') := by
    intro ρ' hρ'
    rw [← hmp.measure_preimage_emb hemb (Fmu E ∩ eball p' ρ')]
    refine measure_mono fun z hz => ?_
    rw [Set.mem_inter_iff] at hz
    rw [Set.mem_preimage, Set.mem_inter_iff, ← hSp, rot_mem_eball_iff]
    refine ⟨?_, hz.2⟩
    have hzW : z ∈ W := by
      apply hsub
      have h0 : dot (z - p) (z - p) < ρ' ^ 2 := hz.2
      show dot (z - p) (z - p) < ρ ^ 2
      have : ρ' ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hρ'.2 hρ'.1.le two_ne_zero
      linarith
    obtain ⟨⟨h1, h2⟩, h3⟩ := hzW
    exact rot_mem_Fmu hsin h1 h2 h3 hz.1
  have h1 : Tendsto (fun ρ : ℝ => volume (Fmu E ∩ eball p ρ) / volume (eball p ρ))
      (𝓝[>] 0) (𝓝 1) := h
  show Tendsto (fun ρ : ℝ => volume (Fmu E ∩ eball p' ρ) / volume (eball p' ρ))
      (𝓝[>] 0) (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hρ] with ρ' hρ'
    rw [hball]
    exact ENNReal.div_le_div_right (hle ρ' hρ') _
  · exact Eventually.of_forall fun ρ' =>
      ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_right)

private lemma hasDerivAt_rot (q : Space k) (t : ℝ) :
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

private lemma pt_arg (p : Space k) : pt ‖p.1‖ (Complex.arg p.1) p.2 = p :=
  Prod.ext (Complex.norm_mul_exp_arg_mul_I p.1) rfl

/-- T4: `u = X · ν^F ≥ 0` on `∂F ∩ (ℝ²₊ × ℝ^{n-2})`. -/
theorem rotNonneg_Fset (E : Set (Space k)) : RotNonneg (Fset E) := by
  intro p hp U f hpU hf
  obtain ⟨hpF, hpq⟩ := hp
  obtain ⟨hre, him⟩ : 0 < p.1.re ∧ 0 < p.1.im := hpq
  by_contra hneg
  have hneg : fderiv ℝ f p (rotField p) < 0 := not_le.1 hneg
  have hc : HasDerivAt (fun t : ℝ => rot (-t) p) (-rotField p) 0 := by
    have := (hasDerivAt_rot p (-0)).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [show -rotField p = (-1 : ℝ) • rotField (rot (-0) p) by simp [rot]]
    exact this
  have hv : 0 < fderiv ℝ f p (-rotField p) := by rw [map_neg]; linarith
  obtain ⟨h1, h2⟩ := hf.eventually_of_deriv_pos hpF hpU (by simp [rot]) hc hv
  obtain ⟨u, hu, hu1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  obtain ⟨l, hl, hl1⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (-1 : ℝ) < 0 by norm_num)).1 h2
  set θ := Complex.arg p.1 with hθ
  set r := ‖p.1‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (fun h0 => by rw [h0] at hre; simp at hre)
  have hθ1 : θ < π / 2 := Complex.arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have hθ0 : 0 < θ := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) (fun h0 => ?_)
    have := (Complex.arg_eq_zero_iff.1 h0.symm).2
    linarith
  have hu0 : (0 : ℝ) < u := hu
  have hl0 : l < 0 := hl
  set s := min (min u (-l)) (min θ (π / 2 - θ)) / 2 with hs
  have hs0 : 0 < s := by
    rw [hs]
    have : 0 < min (min u (-l)) (min θ (π / 2 - θ)) :=
      lt_min (lt_min hu0 (by linarith)) (lt_min hθ0 (by linarith))
    linarith
  have hsm : min (min u (-l)) (min θ (π / 2 - θ)) / 2 < min (min u (-l)) (min θ (π / 2 - θ)) := by
    rw [← hs]; linarith
  have hsu : s < u := by
    have := min_le_left (min u (-l)) (min θ (π / 2 - θ))
    have := min_le_left u (-l); linarith
  have hsl : s < -l := by
    have := min_le_left (min u (-l)) (min θ (π / 2 - θ))
    have := min_le_right u (-l); linarith
  have hsθ : s < θ := by
    have := min_le_right (min u (-l)) (min θ (π / 2 - θ))
    have := min_le_left θ (π / 2 - θ); linarith
  have hsθ' : s < π / 2 - θ := by
    have := min_le_right (min u (-l)) (min θ (π / 2 - θ))
    have := min_le_right θ (π / 2 - θ); linarith
  have hext : rot (-s) p ∈ ext (Fset E) := hu1 ⟨hs0, hsu⟩
  have hin : rot (-(-s)) p ∈ Fset E := hl1 ⟨by linarith, by linarith⟩
  rw [neg_neg, ← pt_arg p, rot_pt'] at hin
  rw [← pt_arg p, rot_pt'] at hext
  have := pt_mem_Fset_of_lt E hr0 p.2 (θ := θ + s) (θ' := θ + -s) (by linarith) (by linarith)
    (by linarith) hin
  exact hext (subset_closure this)

/-! ## T7 -/

theorem rotField_refl₁ (z : Space k) : rotField (refl₁ z) = -refl₁ (rotField z) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [rotField, refl₁]

theorem rotField_refl₂ (z : Space k) : rotField (refl₂ z) = -refl₂ (rotField z) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [rotField, refl₂]

private lemma image_eq_of_symm {A : Set (Space k)} {g : Space k → Space k}
    (hinv : Function.Involutive g) (hA : ∀ z, z ∈ A ↔ g z ∈ A) (L : Space k ≃L[ℝ] Space k)
    (hL : ∀ z, L z = g z) : L '' A = A := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hL]
    exact (hA w).1 hw
  · intro hz
    exact ⟨g z, (hA z).1 hz, by rw [hL, hinv z]⟩

private lemma fderiv_rotField_transfer {A : Set (Space k)} {g : Space k → Space k}
    (L : Space k ≃L[ℝ] Space k) (hL : ∀ z, L z = g z) (hLA : L '' A = A)
    (hLX : ∀ z, rotField (g z) = -g (rotField z)) {p : Space k}
    (H : ∀ (V : Set (Space k)) (h : Space k → ℝ), g p ∈ frontier A → g p ∈ V →
      IsDefiningFunction A V h → fderiv ℝ h (g p) (rotField (g p)) = 0)
    (U : Set (Space k)) (f : Space k → ℝ) (hp : p ∈ frontier A) (hpU : p ∈ U)
    (hf : IsDefiningFunction A U f) : fderiv ℝ f p (rotField p) = 0 := by
  have hg := hf.comp_equiv L
  rw [hLA] at hg
  have hfp : f p = 0 := by
    have : p ∈ frontier A ∩ U := ⟨hp, hpU⟩
    rw [hf.2.2.2.2] at this
    exact this.2
  have hLpU : L p ∈ L '' U := ⟨p, hpU, rfl⟩
  have hLpF : L p ∈ frontier A := by
    have : L p ∈ frontier A ∩ L '' U := by
      rw [hg.2.2.2.2]
      exact ⟨hLpU, by simp [hfp]⟩
    exact this.1
  rw [hL] at hLpU hLpF
  have h1 := H _ _ hLpF hLpU hg
  rw [hLX, ← hL, ← hL, ← map_neg, fderiv_comp_equiv hf.1 hf.2.1 L hpU, map_neg] at h1
  exact neg_eq_zero.1 h1

/-- If `u = 0` on the part of the boundary in the open quadrant, then `u = 0` at every
boundary point. -/
theorem rotField_fderiv_eq_zero {A : Set (Space k)} (hsymm : IsNSymm A) (hzero : RotZero A)
    {p : Space k} (hp : p ∈ frontier A) {U : Set (Space k)} {f : Space k → ℝ} (hpU : p ∈ U)
    (hf : IsDefiningFunction A U f) : fderiv ℝ f p (rotField p) = 0 := by
  obtain ⟨L₁, hL₁⟩ := exists_cle_refl₁ (k := k)
  obtain ⟨L₂, hL₂⟩ := exists_cle_refl₂ (k := k)
  have hA₁ : L₁ '' A = A :=
    image_eq_of_symm (fun z => by simp) (fun z => hsymm.1 z) L₁ hL₁
  have hA₂ : L₂ '' A = A :=
    image_eq_of_symm (fun z => by simp) (fun z => hsymm.2.1 z) L₂ hL₂
  have hQ : ∀ q : Space k, 0 < q.1.re → 0 < q.1.im → ∀ (V : Set (Space k))
      (h : Space k → ℝ), q ∈ frontier A → q ∈ V → IsDefiningFunction A V h →
      fderiv ℝ h q (rotField q) = 0 :=
    fun q h1 h2 V h hq hqV hh => hzero q ⟨hq, ⟨h1, h2⟩⟩ V h hqV hh
  have hR₁ : ∀ q : Space k, 0 < -q.1.re → 0 < q.1.im → ∀ (V : Set (Space k))
      (h : Space k → ℝ), q ∈ frontier A → q ∈ V → IsDefiningFunction A V h →
      fderiv ℝ h q (rotField q) = 0 := by
    intro q h1 h2 V h hq hqV hh
    refine fderiv_rotField_transfer L₁ hL₁ hA₁ rotField_refl₁ ?_ V h hq hqV hh
    exact hQ _ (by simpa [refl₁] using h1) (by simpa [refl₁] using h2)
  have hR₂ : ∀ q : Space k, q.1.re ≠ 0 → 0 < -q.1.im → ∀ (V : Set (Space k))
      (h : Space k → ℝ), q ∈ frontier A → q ∈ V → IsDefiningFunction A V h →
      fderiv ℝ h q (rotField q) = 0 := by
    intro q h1 h2 V h hq hqV hh
    refine fderiv_rotField_transfer L₂ hL₂ hA₂ rotField_refl₂ ?_ V h hq hqV hh
    rcases h1.lt_or_gt with h1 | h1
    · exact hR₁ _ (by simpa [refl₂] using h1) (by simpa [refl₂] using h2)
    · exact hQ _ (by simpa [refl₂] using h1) (by simpa [refl₂] using h2)
  rcases lt_trichotomy p.1.re 0 with hre | hre | hre
  · rcases lt_trichotomy p.1.im 0 with him | him | him
    · exact hR₂ p hre.ne (by linarith) U f hp hpU hf
    · have he : rotField p = p.1.re • (e₂ : Space k) :=
        Prod.ext (Complex.ext (by simp [rotField, e₂, him]) (by simp [rotField, e₂]))
          (by simp [rotField, e₂])
      rw [he, map_smul, fderiv_e₂_eq_zero hsymm hf hp hpU him, smul_zero]
    · exact hR₁ p (by linarith) him U f hp hpU hf
  · have he : rotField p = (-p.1.im) • (e₁ : Space k) :=
      Prod.ext (Complex.ext (by simp [rotField, e₁]) (by simp [rotField, e₁, hre]))
        (by simp [rotField, e₁])
    rw [he, map_smul, fderiv_e₁_eq_zero hsymm hf hp hpU hre, smul_zero]
  · rcases lt_trichotomy p.1.im 0 with him | him | him
    · exact hR₂ p hre.ne' (by linarith) U f hp hpU hf
    · have he : rotField p = p.1.re • (e₂ : Space k) :=
        Prod.ext (Complex.ext (by simp [rotField, e₂, him]) (by simp [rotField, e₂]))
          (by simp [rotField, e₂])
      rw [he, map_smul, fderiv_e₂_eq_zero hsymm hf hp hpU him, smul_zero]
    · exact hQ p hre him U f hp hpU hf

/-- A one-variable function with derivative at least `m > 0` on `(-σ, σ)` has a zero
within `|φ 0| / m` of `0`, if `|φ 0| < m σ`. -/
private lemma exists_zero_near {φ φ' : ℝ → ℝ} {σ m : ℝ} (hm : 0 < m)
    (hd : ∀ s ∈ Ioo (-σ) σ, HasDerivAt φ (φ' s) s) (hb : ∀ s ∈ Ioo (-σ) σ, m ≤ φ' s)
    (h0 : |φ 0| < m * σ) : ∃ s, |s| ≤ |φ 0| / m ∧ s ∈ Ioo (-σ) σ ∧ φ s = 0 := by
  have hσ : 0 < σ := by
    by_contra hc
    have : m * σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le (not_lt.1 hc)
    linarith [abs_nonneg (φ 0)]
  have hcont : ContinuousOn φ (Ioo (-σ) σ) := fun s hs =>
    (hd s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (interior (Ioo (-σ) σ)) := by
    rw [interior_Ioo]
    exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  have hmv := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Ioo (-σ) σ) hcont hdiff (C := m)
    (fun s hs => by
      rw [interior_Ioo] at hs
      rw [(hd s hs).deriv]
      exact hb s hs)
  set a := |φ 0| / m with ha
  have ha0 : 0 ≤ a := div_nonneg (abs_nonneg _) hm.le
  have hma : m * a = |φ 0| := by rw [ha]; field_simp
  have haσ : a < σ := by
    by_contra hc
    have : m * σ ≤ m * a := mul_le_mul_of_nonneg_left (not_lt.1 hc) hm.le
    linarith
  have h0D : (0 : ℝ) ∈ Ioo (-σ) σ := ⟨by linarith, hσ⟩
  rcases le_or_gt 0 (φ 0) with hpos | hneg
  · have hmaD : -a ∈ Ioo (-σ) σ := ⟨by linarith, by linarith⟩
    have h1 := hmv (-a) hmaD 0 h0D (by linarith)
    rw [abs_of_nonneg hpos] at hma
    have hIcc : ContinuousOn φ (Icc (-a) 0) :=
      hcont.mono (Icc_subset_Ioo (by linarith) hσ)
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (by linarith) hIcc
      (show (0 : ℝ) ∈ Icc (φ (-a)) (φ 0) from ⟨by linarith, hpos⟩)
    exact ⟨s, abs_le.2 ⟨hs.1, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      hs0⟩
  · have haD : a ∈ Ioo (-σ) σ := ⟨by linarith, haσ⟩
    have h1 := hmv 0 h0D a haD ha0
    rw [abs_of_neg hneg] at hma
    have hIcc : ContinuousOn φ (Icc 0 a) :=
      hcont.mono (Icc_subset_Ioo (by linarith) haσ)
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ha0 hIcc
      (show (0 : ℝ) ∈ Icc (φ 0) (φ a) from ⟨hneg.le, by linarith⟩)
    exact ⟨s, abs_le.2 ⟨by linarith [hs.1], hs.2⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      hs0⟩

/-- A `C¹` function that vanishes on a regular level set `{f = 0}` is bounded by a
multiple of `|f|` near each point of it. -/
theorem exists_bound_of_vanishing {U : Set (Space k)} {f g : Space k → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) {p : Space k} (hp : p ∈ U)
    (hfp : f p = 0) (hd : fderiv ℝ f p ≠ 0) (hvan : ∀ q ∈ U, f q = 0 → g q = 0) :
    ∃ C : ℝ, ∃ V ∈ 𝓝 p, ∀ q ∈ V, |g q| ≤ C * |f q| := by
  obtain ⟨w, hw⟩ : ∃ w, 0 < fderiv ℝ f p w := by
    by_contra hcon
    apply hd
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : fderiv ℝ f p v ≤ 0 := not_lt.1 fun h => hcon ⟨v, h⟩
    have h2 : fderiv ℝ f p (-v) ≤ 0 := not_lt.1 fun h => hcon ⟨-v, h⟩
    rw [map_neg] at h2
    simp only [zero_apply]
    linarith
  set m := fderiv ℝ f p w / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hfdiff : ∀ x ∈ U, HasFDerivAt f (fderiv ℝ f x) x := fun x hx =>
    ((hf.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hgdiff : ∀ x ∈ U, DifferentiableAt ℝ g x := fun x hx =>
    (hg.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have hfcp : ContinuousAt (fderiv ℝ f) p :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hp)
  have hgcp : ContinuousAt (fderiv ℝ g) p :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hp)
  set K := ‖fderiv ℝ g p‖ + 1 with hK
  have hev1 : ∀ᶠ q in 𝓝 p, m < fderiv ℝ f q w :=
    continuousAt_const.eventually_lt (hfcp.clm_apply continuousAt_const) (by rw [hm]; linarith)
  have hev2 : ∀ᶠ q in 𝓝 p, ‖fderiv ℝ g q‖ < K :=
    (continuous_norm.continuousAt.comp hgcp).eventually_lt continuousAt_const
      (by simp only [Function.comp_apply, hK]; linarith)
  have hev3 : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev1.and (hev2.and hev3))
  set σ := δ / (2 * (‖w‖ + 1)) with hσ
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσw : σ * ‖w‖ < δ / 2 := by
    have : σ * (‖w‖ + 1) = δ / 2 := by rw [hσ]; field_simp
    nlinarith
  have hfcont : ContinuousAt f p := (hfdiff p hp).continuousAt
  have hev4 : ∀ᶠ q in 𝓝 p, |f q| < m * σ := by
    have h := hfcont.eventually_lt continuousAt_const (show f p < m * σ by
      rw [hfp]; positivity)
    have h' := continuousAt_const.eventually_lt hfcont (show -(m * σ) < f p by
      rw [hfp]; have : 0 < m * σ := by positivity
      linarith)
    filter_upwards [h, h'] with q hq hq'
    exact abs_lt.2 ⟨hq', hq⟩
  have hev5 : ∀ᶠ q in 𝓝 p, q ∈ Metric.ball p (δ / 2) := Metric.ball_mem_nhds p (half_pos hδ)
  refine ⟨K * ‖w‖ / m, {q | q ∈ Metric.ball p (δ / 2) ∧ |f q| < m * σ}, hev5.and hev4, ?_⟩
  intro q hq
  obtain ⟨hqb, hqf⟩ := hq
  have hqb' : dist q p < δ / 2 := hqb
  have hin : ∀ s ∈ Ioo (-σ) σ, q + s • w ∈ Metric.ball p δ := by
    intro s hs
    show dist (q + s • w) p < δ
    have h1 : dist (q + s • w) p ≤ dist q p + ‖s • w‖ := by
      rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
      exact norm_add_le _ _
    have h2 : ‖s • w‖ ≤ σ * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨hs.1.le, hs.2.le⟩) (norm_nonneg _)
    linarith
  have hderiv : ∀ s ∈ Ioo (-σ) σ,
      HasDerivAt (fun s : ℝ => f (q + s • w)) (fderiv ℝ f (q + s • w) w) s := by
    intro s hs
    have hx := (hball _ (hin s hs)).2.2
    have hc : HasDerivAt (fun s : ℝ => q + s • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add q
    exact (hfdiff _ hx).comp_hasDerivAt s hc
  obtain ⟨s₀, hs₀, hs₀I, hs₀0⟩ := exists_zero_near (φ := fun s : ℝ => f (q + s • w)) hm0 hderiv
    (fun s hs => (hball _ (hin s hs)).1.le) (by simpa using hqf)
  simp only [zero_smul, add_zero] at hs₀
  have hx₀ := hball _ (hin s₀ hs₀I)
  have hgx₀ : g (q + s₀ • w) = 0 := hvan _ hx₀.2.2 hs₀0
  have hqδ : q ∈ Metric.ball p δ := by
    show dist q p < δ
    linarith
  have hlip := (convex_ball p δ).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => hgdiff x (hball x hx).2.2) (fun x hx => ((hball x hx).2.1).le)
    hqδ (hin s₀ hs₀I)
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  calc |g q| = ‖g (q + s₀ • w) - g q‖ := by
        rw [hgx₀, zero_sub, norm_neg, Real.norm_eq_abs]
    _ ≤ K * ‖q + s₀ • w - q‖ := hlip
    _ = K * (|s₀| * ‖w‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    _ ≤ K * (|f q| / m * ‖w‖) := by gcongr
    _ = K * ‖w‖ / m * |f q| := by ring

/-- Grönwall on a symmetric interval: a function vanishing at `b` with `|h'| ≤ C |h|`
near `b` vanishes near `b`. -/
private lemma eq_zero_of_abs_deriv_le {h h' : ℝ → ℝ} {b ε C : ℝ}
    (hd : ∀ s, |s - b| < ε → HasDerivAt h (h' s) s)
    (hb : ∀ s, |s - b| < ε → |h' s| ≤ C * |h s|) (h0 : h b = 0) :
    ∀ s, |s - b| < ε → h s = 0 := by
  intro s hs
  rcases le_total b s with hbs | hsb
  · rw [abs_of_nonneg (sub_nonneg.2 hbs)] at hs
    have hI : ∀ x ∈ Icc b s, |x - b| < ε := fun x hx => by
      rw [abs_of_nonneg (sub_nonneg.2 hx.1)]; linarith [hx.2]
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := h) (f' := h') (K := C)
      (fun x hx => (hd x (hI x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (hI x (Ico_subset_Icc_self hx))).hasDerivWithinAt) h0
      (fun x hx => by
        simpa only [Real.norm_eq_abs] using hb x (hI x (Ico_subset_Icc_self hx)))
      s ⟨hbs, le_rfl⟩
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hsb)] at hs
    have hI : ∀ u ∈ Icc (-b) (-s), |-u - b| < ε := fun u hu => by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
    have hD : ∀ u ∈ Icc (-b) (-s), HasDerivAt (fun u => h (-u)) (-h' (-u)) u := by
      intro u hu
      have := (hd (-u) (hI u hu)).comp u (hasDerivAt_neg u)
      simpa [Function.comp_def] using this
    have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun u => h (-u))
      (f' := fun u => -h' (-u)) (K := C) (a := -b) (b := -s)
      (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hD x (Ico_subset_Icc_self hx)).hasDerivWithinAt) (by simpa using h0)
      (fun x hx => by
        simpa only [Real.norm_eq_abs, abs_neg] using hb (-x) (hI x (Ico_subset_Icc_self hx)))
      (-s) ⟨by linarith, le_rfl⟩
    simpa using this

private lemma rot_rot_neg (t : ℝ) (z : Space k) : rot t (rot (-t) z) = z := by
  refine Prod.ext ?_ rfl
  show Complex.exp ((t : ℂ) * Complex.I) * (Complex.exp (((-t : ℝ) : ℂ) * Complex.I) * z.1) = z.1
  rw [← mul_assoc, ← Complex.exp_add,
    show (t : ℂ) * Complex.I + ((-t : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
    Complex.exp_zero, one_mul]

/-- T7: if `u = 0` on the boundary in the open quadrant, the set is rotationally
invariant. -/
theorem rot_image_eq_of_rotZero (h2 : Assumed_Theorem_2) {A : Set (Space k)}
    (hA : Standing A) (hzero : RotZero A) (t : ℝ) : rot t '' A = A := by
  have hopen : IsOpen A := (h2 k A hA.isMin hA.precise).1
  have hsymm : IsNSymm A := hA.isMin.2.1
  have hcont : ∀ q : Space k, Continuous (fun s : ℝ => rot s q) := fun q =>
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_rot q s).continuousAt
  have hrot0 : ∀ q : Space k, rot 0 q = q := fun q => by simp [rot]
  have key : ∀ q ∈ A, ∀ s : ℝ, rot s q ∈ A := by
    intro q hq
    by_cases hq0 : q.1 = 0
    · intro s
      have : rot s q = q := Prod.ext (by simp [rot, hq0]) rfl
      rw [this]
      exact hq
    set T : Set ℝ := (fun s : ℝ => rot s q) ⁻¹' A with hT
    have hTo : IsOpen T := hopen.preimage (hcont q)
    have hTc : IsClosed T := by
      refine isClosed_of_closure_subset fun b hb => ?_
      by_contra hbT
      have hpA : rot b q ∉ A := hbT
      have hpcl : rot b q ∈ closure A :=
        map_mem_closure (f := fun s : ℝ => rot s q) (t := A) (hcont q) hb (fun s hs => hs)
      have hpF : rot b q ∈ frontier A := by
        rw [hopen.frontier_eq]
        exact ⟨hpcl, hpA⟩
      have hp0 : rot b q ≠ 0 := by
        intro h0
        have h1 : (rot b q).1 = 0 := by rw [h0]; rfl
        exact mul_ne_zero (Complex.exp_ne_zero _) hq0 h1
      obtain ⟨U, f, hpU, hf, hfa⟩ := exists_definingFunction h2 hA hpF hp0
      have hg : ContDiffOn ℝ 1 (fun z => fderiv ℝ f z (rotField z)) U := by
        have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hfa.fderiv.contDiffOn_of_completeSpace
        have h2 : ContDiff ℝ 1 (rotField : Space k → Space k) := by
          unfold rotField; fun_prop
        exact h1.clm_apply h2.contDiffOn
      have hvan : ∀ z ∈ U, f z = 0 → fderiv ℝ f z (rotField z) = 0 := by
        intro z hz hfz
        have : z ∈ frontier A ∩ U := by
          rw [hf.2.2.2.2]
          exact ⟨hz, hfz⟩
        exact rotField_fderiv_eq_zero hsymm hzero this.1 hz hf
      have hfp : f (rot b q) = 0 := by
        have : rot b q ∈ frontier A ∩ U := ⟨hpF, hpU⟩
        rw [hf.2.2.2.2] at this
        exact this.2
      obtain ⟨C, V, hV, hCV⟩ := exists_bound_of_vanishing hf.1 hf.2.1 hg hpU hfp
        (hf.2.2.1 _ hpU) hvan
      have hev : ∀ᶠ s in 𝓝 b, rot s q ∈ V ∩ U :=
        (hcont q).continuousAt.preimage_mem_nhds (inter_mem hV (hf.1.mem_nhds hpU))
      obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1 hev
      have hεb' : ∀ s, |s - b| < ε → rot s q ∈ V ∩ U := fun s hs =>
        hεb s (by rw [Metric.mem_ball, Real.dist_eq]; exact hs)
      have hz := eq_zero_of_abs_deriv_le (h := fun s => f (rot s q))
        (h' := fun s => fderiv ℝ f (rot s q) (rotField (rot s q))) (b := b) (ε := ε) (C := C)
        (fun s hs => by
          have hU' := (hεb' s hs).2
          have hfd : HasFDerivAt f (fderiv ℝ f (rot s q)) (rot s q) :=
            ((hf.2.1.differentiableOn one_ne_zero _ hU').differentiableAt
              (hf.1.mem_nhds hU')).hasFDerivAt
          exact hfd.comp_hasDerivAt s (hasDerivAt_rot q s))
        (fun s hs => hCV _ (hεb' s hs).1) hfp
      obtain ⟨s, hsT, hsb⟩ := Metric.mem_closure_iff.1 hb ε hε
      have hsb' : |s - b| < ε := by rw [abs_sub_comm, ← Real.dist_eq]; exact hsb
      have h0 : f (rot s q) = 0 := hz s hsb'
      have hsA : rot s q ∈ A ∩ U := ⟨hsT, (hεb' s hsb').2⟩
      rw [hf.2.2.2.1] at hsA
      have : f (rot s q) < 0 := hsA.2
      linarith
    have h0T : (0 : ℝ) ∈ T := by
      show rot 0 q ∈ A
      rw [hrot0]
      exact hq
    have hTu : T = univ := IsClopen.eq_univ ⟨hTc, hTo⟩ ⟨0, h0T⟩
    intro s
    have : s ∈ T := by rw [hTu]; exact mem_univ s
    exact this
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact key w hw t
  · intro hz
    exact ⟨rot (-t) z, key z hz (-t), rot_rot_neg t z⟩

end DoubleArc

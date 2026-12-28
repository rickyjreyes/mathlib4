/-
Copyright (c) 2026 Richard J. Reyes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard J. Reyes
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Brezis-Lieb lemma

Let `0 < p < ∞` and let `f i` be a family of functions which is bounded in `L^p` and which tends
almost everywhere to a function `g`. Fatou's lemma says that `∫ ‖g‖ ^ p ≤ liminf ∫ ‖f i‖ ^ p`. The
Brezis-Lieb lemma identifies the missing term: it is the limit of `∫ ‖f i - g‖ ^ p`.

## Main statements

* `Real.exists_abs_rpow_norm_add_sub_le`: the elementary inequality behind the proof.
* `MeasureTheory.tendsto_integral_abs_norm_rpow_sub_sub`: the Brezis-Lieb lemma, as convergence
  in `L^1`.
* `MeasureTheory.tendsto_integral_norm_rpow_sub_integral_norm_sub_rpow`: the Brezis-Lieb lemma, as
  convergence of integrals.
* `MeasureTheory.tendsto_integral_norm_sub_rpow_zero_of_tendsto_integral_norm_rpow`: convergence
  almost everywhere and convergence of the `L^p` norms imply convergence in `L^p`.

## References

* {cite "brezis_lieb_1983"}[H. Brezis and E. Lieb, _A relation between pointwise convergence of
  functions and convergence of functionals_]
-/

public section

open Filter ENNReal
open scoped Topology

/-- For every `p > 0`, adding `b` to `a` changes `‖a‖ ^ p` by at most an arbitrarily small multiple
of `‖a‖ ^ p` plus a (large) multiple of `‖b‖ ^ p`. -/
theorem Real.exists_abs_rpow_norm_add_sub_le {E : Type*} [SeminormedAddCommGroup E] {p : ℝ}
    (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : E, |‖a + b‖ ^ p - ‖a‖ ^ p| ≤ ε * ‖a‖ ^ p + C * ‖b‖ ^ p := by
  obtain ⟨δ, ⟨h₁, h₂⟩, hδ₀, hδ₁⟩ : ∃ δ : ℝ, ((1 + δ) ^ p < 1 + ε ∧ 1 - ε < (1 - δ) ^ p) ∧
      0 < δ ∧ δ < 1 := by
    have h₁ : Tendsto (fun δ : ℝ ↦ (1 + δ) ^ p) (𝓝[>] 0) (𝓝 1) := by
      have : ContinuousAt (fun δ : ℝ ↦ (1 + δ) ^ p) 0 := by fun_prop (disch := simp)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have h₂ : Tendsto (fun δ : ℝ ↦ (1 - δ) ^ p) (𝓝[>] 0) (𝓝 1) := by
      have : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ p) 0 := by fun_prop (disch := simp)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    exact (((h₁.eventually_lt_const (by linarith)).and (h₂.eventually_const_lt (by linarith))).and
      (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨(δ⁻¹ + 1) ^ p, by positivity, fun a b ↦ ?_⟩
  have hadd := norm_add_le a b
  have hsub : ‖a‖ - ‖b‖ ≤ ‖a + b‖ := by simpa using norm_sub_le_norm_add a b
  rcases le_or_gt ‖b‖ (δ * ‖a‖) with hb | hb
  · have hu : ‖a + b‖ ^ p ≤ (1 + ε) * ‖a‖ ^ p := calc
      ‖a + b‖ ^ p ≤ ((1 + δ) * ‖a‖) ^ p := by gcongr; linarith
      _ = (1 + δ) ^ p * ‖a‖ ^ p := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := by gcongr
    have hl : (1 - ε) * ‖a‖ ^ p ≤ ‖a + b‖ ^ p := calc
      (1 - ε) * ‖a‖ ^ p ≤ (1 - δ) ^ p * ‖a‖ ^ p := by gcongr
      _ = ((1 - δ) * ‖a‖) ^ p := (Real.mul_rpow (by linarith) (by positivity)).symm
      _ ≤ _ := by
        have : 0 ≤ (1 - δ) * ‖a‖ := mul_nonneg (by linarith) (by positivity)
        gcongr
        linarith
    have : 0 ≤ (δ⁻¹ + 1) ^ p * ‖b‖ ^ p := by positivity
    rw [abs_le]
    constructor <;> linarith
  · have ha : ‖a‖ ≤ δ⁻¹ * ‖b‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ hδ₀]
      linarith
    have key {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ (δ⁻¹ + 1) * ‖b‖) :
        x ^ p ≤ (δ⁻¹ + 1) ^ p * ‖b‖ ^ p := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      gcongr
    have hu := key (norm_nonneg (a + b)) (by linarith)
    have hl := key (norm_nonneg a) (by linarith [norm_nonneg b])
    have : 0 ≤ ε * ‖a‖ ^ p := by positivity
    have : 0 ≤ ‖a‖ ^ p := by positivity
    have : 0 ≤ ‖a + b‖ ^ p := by positivity
    rw [abs_le]
    constructor <;> linarith

namespace MeasureTheory
variable {α ι E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  {p : ℝ≥0∞} {l : Filter ι} {f : ι → α → E} {g : α → E}

/-- *Brezis-Lieb lemma*: if `f i` is bounded in `L^p` for some `0 < p < ∞` and tends to `g` almost
everywhere, then `‖f i‖ ^ p - ‖f i - g‖ ^ p - ‖g‖ ^ p` tends to zero in `L^1`. -/
theorem tendsto_integral_abs_norm_rpow_sub_sub [l.IsCountablyGenerated] (hp₀ : p ≠ 0)
    (hp : p ≠ ∞) (hf : ∀ i, MemLp (f i) p μ) (hg : MemLp g p μ) {C : ℝ}
    (hC : ∀ᶠ i in l, ∫ x, ‖f i x‖ ^ p.toReal ∂μ ≤ C)
    (hfg : ∀ᵐ x ∂μ, Tendsto (f · x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ ∫ x, |‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal| ∂μ)
      l (𝓝 0) := by
  set q := p.toReal with hq
  have hq₀ : 0 < q := toReal_pos hp₀ hp
  have hfi (i) : Integrable (fun x ↦ ‖f i x‖ ^ q) μ := (hf i).integrable_norm_rpow hp₀ hp
  have hgi : Integrable (fun x ↦ ‖g x‖ ^ q) μ := hg.integrable_norm_rpow hp₀ hp
  have hfgi (i) : Integrable (fun x ↦ ‖f i x - g x‖ ^ q) μ :=
    ((hf i).sub hg).integrable_norm_rpow hp₀ hp
  have hFi (i) := (((hfi i).sub (hfgi i)).sub hgi).abs
  -- The differences `f i - g` are also bounded in `L^p`.
  obtain ⟨K, hK₀, hK⟩ := Real.exists_abs_rpow_norm_add_sub_le (E := E) hq₀ one_pos
  set D := 2 * C + K * ∫ x, ‖g x‖ ^ q ∂μ
  have hD : ∀ᶠ i in l, ∫ x, ‖f i x - g x‖ ^ q ∂μ ≤ D := by
    filter_upwards [hC] with i hi
    calc ∫ x, ‖f i x - g x‖ ^ q ∂μ ≤ ∫ x, (2 * ‖f i x‖ ^ q + K * ‖g x‖ ^ q) ∂μ := by
          refine integral_mono (hfgi i) (((hfi i).const_mul _).add (hgi.const_mul _)) fun x ↦ ?_
          have := (abs_le.1 (hK (f i x) (-g x))).2
          rw [norm_neg, ← sub_eq_add_neg] at this
          linarith
      _ = 2 * ∫ x, ‖f i x‖ ^ q ∂μ + K * ∫ x, ‖g x‖ ^ q ∂μ := by
          rw [integral_add ((hfi i).const_mul _) (hgi.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ D := by unfold D; gcongr
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨ε, hε, hεD⟩ : ∃ ε > 0, ε * D < δ / 2 := by
    have : Tendsto (fun ε : ℝ ↦ ε * D) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ ↦ ε * D := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((this.eventually_lt_const (half_pos hδ)).and self_mem_nhdsWithin).exists.imp
      fun _ h ↦ ⟨h.2, h.1⟩
  obtain ⟨K', hK'₀, hK'⟩ := Real.exists_abs_rpow_norm_add_sub_le (E := E) hq₀ hε
  -- The part of the integrand not controlled by `ε * ‖f i x - g x‖ ^ q` is dominated by `‖g‖ ^ q`.
  let W (i : ι) (x : α) : ℝ :=
    max (|‖f i x‖ ^ q - ‖f i x - g x‖ ^ q - ‖g x‖ ^ q| - ε * ‖f i x - g x‖ ^ q) 0
  have hWm (i) : AEStronglyMeasurable (W i) μ :=
    (((hFi i).sub ((hfgi i).const_mul ε)).sup (integrable_zero _ _ _)).aestronglyMeasurable
  have hWb (i x) : ‖W i x‖ ≤ (K' + 1) * ‖g x‖ ^ q := by
    have h := hK' (f i x - g x) (g x)
    rw [sub_add_cancel] at h
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have := abs_sub (‖f i x‖ ^ q - ‖f i x - g x‖ ^ q) (‖g x‖ ^ q)
    rw [abs_of_nonneg (by positivity : 0 ≤ ‖g x‖ ^ q)] at this
    linarith
  have hWi (i) : Integrable (W i) μ :=
    (hgi.const_mul (K' + 1)).mono' (hWm i) (.of_forall (hWb i))
  have hW : Tendsto (fun i ↦ ∫ x, W i x ∂μ) l (𝓝 0) := by
    rw [← integral_zero α ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall hWm)
      (.of_forall fun i ↦ .of_forall (hWb i)) (hgi.const_mul (K' + 1)) ?_
    filter_upwards [hfg] with x hx
    have h₁ : Tendsto (fun i ↦ ‖f i x‖ ^ q) l (𝓝 (‖g x‖ ^ q)) :=
      hx.norm.rpow_const (.inr hq₀.le)
    have h₂ : Tendsto (fun i ↦ ‖f i x - g x‖ ^ q) l (𝓝 0) := by
      simpa [hq₀.ne'] using (hx.sub_const (g x)).norm.rpow_const (.inr hq₀.le)
    simpa using (((h₁.sub h₂).sub_const (‖g x‖ ^ q)).abs.sub (h₂.const_mul ε)).max
      (tendsto_const_nhds (x := (0 : ℝ)))
  filter_upwards [hD, hW.eventually_lt_const (half_pos hδ)] with i hi hWδ
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  calc ∫ x, |‖f i x‖ ^ q - ‖f i x - g x‖ ^ q - ‖g x‖ ^ q| ∂μ
      ≤ ∫ x, (W i x + ε * ‖f i x - g x‖ ^ q) ∂μ := by
        refine integral_mono (hFi i) ((hWi i).add ((hfgi i).const_mul ε)) fun x ↦ ?_
        rw [← sub_le_iff_le_add]
        exact le_max_left _ _
    _ = ∫ x, W i x ∂μ + ε * ∫ x, ‖f i x - g x‖ ^ q ∂μ := by
        rw [integral_add (hWi i) ((hfgi i).const_mul ε), integral_const_mul]
    _ ≤ ∫ x, W i x ∂μ + ε * D := by gcongr
    _ < δ := by linarith

/-- *Brezis-Lieb lemma*: if `f i` is bounded in `L^p` for some `0 < p < ∞` and tends to `g` almost
everywhere, then `∫ ‖f i‖ ^ p - ∫ ‖f i - g‖ ^ p` tends to `∫ ‖g‖ ^ p`. -/
theorem tendsto_integral_norm_rpow_sub_integral_norm_sub_rpow [l.IsCountablyGenerated]
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hf : ∀ i, MemLp (f i) p μ) (hg : MemLp g p μ) {C : ℝ}
    (hC : ∀ᶠ i in l, ∫ x, ‖f i x‖ ^ p.toReal ∂μ ≤ C)
    (hfg : ∀ᵐ x ∂μ, Tendsto (f · x) l (𝓝 (g x))) :
    Tendsto (fun i ↦ ∫ x, ‖f i x‖ ^ p.toReal ∂μ - ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ) l
      (𝓝 (∫ x, ‖g x‖ ^ p.toReal ∂μ)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun i ↦ ?_)
    (tendsto_integral_abs_norm_rpow_sub_sub hp₀ hp hf hg hC hfg)
  have hfi := (hf i).integrable_norm_rpow hp₀ hp
  have hfgi : Integrable (fun x ↦ ‖f i x - g x‖ ^ p.toReal) μ :=
    ((hf i).sub hg).integrable_norm_rpow hp₀ hp
  have hgi := hg.integrable_norm_rpow hp₀ hp
  have h : ∫ x, (‖f i x‖ ^ p.toReal - ‖f i x - g x‖ ^ p.toReal - ‖g x‖ ^ p.toReal) ∂μ =
      ∫ x, ‖f i x‖ ^ p.toReal ∂μ - ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ -
        ∫ x, ‖g x‖ ^ p.toReal ∂μ := by
    rw [integral_sub (by exact hfi.sub hfgi) hgi, integral_sub hfi hfgi]
  exact h ▸ norm_integral_le_integral_norm _

/-- If `f i` tends to `g` almost everywhere and `∫ ‖f i‖ ^ p` tends to `∫ ‖g‖ ^ p` for some
`0 < p < ∞`, then `f i` tends to `g` in `L^p`. -/
theorem tendsto_integral_norm_sub_rpow_zero_of_tendsto_integral_norm_rpow [l.IsCountablyGenerated]
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hf : ∀ i, MemLp (f i) p μ) (hg : MemLp g p μ)
    (hfg : ∀ᵐ x ∂μ, Tendsto (f · x) l (𝓝 (g x)))
    (h : Tendsto (fun i ↦ ∫ x, ‖f i x‖ ^ p.toReal ∂μ) l (𝓝 (∫ x, ‖g x‖ ^ p.toReal ∂μ))) :
    Tendsto (fun i ↦ ∫ x, ‖f i x - g x‖ ^ p.toReal ∂μ) l (𝓝 0) := by
  simpa using h.sub (tendsto_integral_norm_rpow_sub_integral_norm_sub_rpow hp₀ hp hf hg
    (h.eventually_le_const (lt_add_one _)) hfg)

end MeasureTheory

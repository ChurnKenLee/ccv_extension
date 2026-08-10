import PanelIVCCV.ShockDesign

/-!
# Non-iid shock-block triangular-array asymptotics

All rows live on one measurable sample space, while `P n` is the row-specific
probability measure and `Area n` is the row-specific finite set of independent
OEWS blocks. The primitive condition is fourth-moment negligibility, not a
pre-assumed central limit theorem.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Complex Filter Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace ContinuousCCV.PanelIV

section Definitions

variable {Ω : Type _} [MeasurableSpace Ω]
variable (Area : ℕ → Type _) [∀ n, Fintype (Area n)]

/-- Sum of all area-block scores in row `n`. -/
def totalScore (X : (n : ℕ) → Area n → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ b : Area n, X n b ω

/-- Sum of block second moments in row `n`. -/
def totalVariance
    (X : (n : ℕ) → Area n → Ω → ℝ) (P : ℕ → Measure Ω) (n : ℕ) : ℝ :=
  ∑ b : Area n, ∫ ω, (X n b ω) ^ 2 ∂P n

/-- Feasible block-score variance, the sum of squared realized area scores. -/
def varianceHat (X : (n : ℕ) → Area n → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ b : Area n, (X n b ω) ^ 2

/-- Lyapunov no-dominant-area ratio `Σ_b E[X_nb^4] / V_n^2`. -/
def fourthMomentRatio
    (X : (n : ℕ) → Area n → Ω → ℝ) (P : ℕ → Measure Ω) (n : ℕ) : ℝ :=
  (∑ b : Area n, ∫ ω, (X n b ω) ^ 4 ∂P n) / (totalVariance Area X P n) ^ 2

/-- Total score normalized by the square root of its row variance. -/
def normalizedTotalScore
    (X : (n : ℕ) → Area n → Ω → ℝ) (P : ℕ → Measure Ω) (n : ℕ) (ω : Ω) : ℝ :=
  totalScore Area X n ω / Real.sqrt (totalVariance Area X P n)

/-- Inverse feasible-SE ratio `sqrt(V_n) / sqrt(Vhat_n)`. -/
def inverseSERatio
    (X : (n : ℕ) → Area n → Ω → ℝ) (P : ℕ → Measure Ω) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (totalVariance Area X P n) / Real.sqrt (varianceHat Area X n ω)

/--
Convergence in probability when the probability law is allowed to vary by row.
Mathlib's `TendstoInMeasure` fixes one measure, so triangular arrays with laws
`P n` require the row-wise formulation below.
-/
def TendstoInRowMeasure (P : ℕ → Measure Ω) (f : ℕ → Ω → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P n {ω | ε ≤ |f n ω - c|}) atTop (nhds 0)

/-- Continuous mapping for convergence in row-varying probability measures. -/
theorem TendstoInRowMeasure.continuousAt_comp
    {P : ℕ → Measure Ω} {f : ℕ → Ω → ℝ} {c : ℝ}
    (h : TendstoInRowMeasure P f c) (g : ℝ → ℝ) (hg : ContinuousAt g c) :
    TendstoInRowMeasure P (fun n ω => g (f n ω)) (g c) := by
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := (Metric.continuousAt_iff.1 hg) ε hε
  have hupper := h δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ => bot_le)
    (Filter.Eventually.of_forall fun n => measure_mono ?_)
  intro ω hω
  by_contra hnot
  have hclose : dist (f n ω) c < δ := by
    simpa [Real.dist_eq] using lt_of_not_ge hnot
  have hout := hmap hclose
  exact (not_lt_of_ge hω) (by simpa [Real.dist_eq] using hout)

/-- Binary continuous mapping for two sequences under the same row laws. -/
theorem TendstoInRowMeasure.continuousAt_comp₂
    {P : ℕ → Measure Ω} {f g : ℕ → Ω → ℝ} {a b : ℝ}
    (hf : TendstoInRowMeasure P f a) (hg : TendstoInRowMeasure P g b)
    (k : ℝ × ℝ → ℝ) (hk : ContinuousAt k (a, b)) :
    TendstoInRowMeasure P (fun n ω => k (f n ω, g n ω)) (k (a, b)) := by
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := (Metric.continuousAt_iff.1 hk) ε hε
  have hupper : Tendsto
      (fun n => P n {ω | δ ≤ |f n ω - a|} +
        P n {ω | δ ≤ |g n ω - b|}) atTop (nhds 0) := by
    simpa using (hf δ hδ).add (hg δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ => bot_le)
    (Filter.Eventually.of_forall fun n => ?_)
  calc
    P n {ω | ε ≤ |k (f n ω, g n ω) - k (a, b)|} ≤
        P n ({ω | δ ≤ |f n ω - a|} ∪ {ω | δ ≤ |g n ω - b|}) := by
      apply measure_mono
      intro ω hω
      by_contra hout
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hout
      have hp : dist (f n ω, g n ω) (a, b) < δ := by
        rw [Prod.dist_eq]
        exact max_lt (by simpa [Real.dist_eq] using hout.1)
          (by simpa [Real.dist_eq] using hout.2)
      exact (not_lt_of_ge hω) (by simpa [Real.dist_eq] using hmap hp)
    _ ≤ P n {ω | δ ≤ |f n ω - a|} + P n {ω | δ ≤ |g n ω - b|} :=
      measure_union_le _ _

/-- Domination by a nonnegative `o_p(1)` sequence implies row-wise convergence. -/
theorem TendstoInRowMeasure.of_abs_sub_le_zero
    {P : ℕ → Measure Ω} {f upper : ℕ → Ω → ℝ} {c : ℝ}
    (hupper : TendstoInRowMeasure P upper 0)
    (hnonneg : ∀ n ω, 0 ≤ upper n ω)
    (hdom : ∀ n ω, |f n ω - c| ≤ upper n ω) :
    TendstoInRowMeasure P f c := by
  intro ε hε
  have hu := hupper ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu
    (Filter.Eventually.of_forall fun _ => bot_le)
    (Filter.Eventually.of_forall fun n => measure_mono ?_)
  intro ω hω
  have : ε ≤ upper n ω := hω.trans (hdom n ω)
  simpa [abs_of_nonneg (hnonneg n ω)] using this

/-- For a constant row law, row-wise convergence is ordinary convergence in probability. -/
theorem tendstoInRowMeasure_const_iff
    {P : Measure Ω} {f : ℕ → Ω → ℝ} {c : ℝ} :
    TendstoInRowMeasure (fun _ : ℕ => P) f c ↔
      TendstoInMeasure P f atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_dist]
  constructor <;> intro h ε hε
  · simpa [Real.dist_eq] using h ε hε
  · simpa [Real.dist_eq] using h ε hε

end Definitions

section ExponentialRemainder

/-- Quadratic Taylor polynomial of `exp(I x)` at zero. -/
def complexExpQuadratic (x : ℝ) : ℂ :=
  1 + Complex.I * (x : ℂ) - (x : ℂ) ^ 2 / 2

/--
Global cubic Taylor remainder for the unit-modulus complex exponential. The
bound is global because every derivative of `x ↦ exp(I x)` has norm one.
-/
theorem norm_exp_I_mul_sub_quadratic_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - complexExpQuadratic x‖ ≤ |x| ^ 3 / 6 := by
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num [complexExpQuadratic]
  letI : NormedSpace ℝ ℂ := NormedAlgebra.toNormedSpace ℂ
  let f : ℝ → ℂ := fun s => Complex.exp (Complex.I * (s : ℂ))
  have hf (t : ℝ) : HasDerivAt f
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    simpa [f, Complex.ofRealCLM_apply, mul_comm] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  have hcont : ContDiff ℝ (⊤ : WithTop ℕ∞) f := by
    have hi : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun _ : ℝ => Complex.I) := contDiff_const
    have hc := hi.mul (Complex.ofRealCLM.contDiff (n := (⊤ : WithTop ℕ∞)))
    simpa [f, Complex.ofRealCLM_apply] using hc.cexp
  have hiter (n : ℕ) : iteratedDeriv n f =
      fun t : ℝ => Complex.I ^ n * Complex.exp (Complex.I * (t : ℂ)) := by
    induction n with
    | zero => rw [iteratedDeriv_zero]; simp [f]
    | succ n hn =>
        rw [iteratedDeriv_succ, hn]
        funext t
        rw [show deriv (fun t : ℝ => Complex.I ^ n *
            Complex.exp (Complex.I * (t : ℂ))) t =
              Complex.I ^ n * (Complex.I * Complex.exp (Complex.I * (t : ℂ))) by
          exact ((hf t).const_mul (Complex.I ^ n)).deriv]
        rw [pow_succ]
        ring
  have hu : UniqueDiffOn ℝ (uIcc 0 x) := uniqueDiffOn_uIcc (Ne.symm hx)
  have hwithin (n : ℕ) (t : ℝ) (ht : t ∈ uIcc 0 x) :
      iteratedDerivWithin n f (uIcc 0 x) t =
        Complex.I ^ n * Complex.exp (Complex.I * (t : ℂ)) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      (hcont.contDiffAt.of_le (by simp)) ht, hiter]
  have hpoly : taylorWithinEval f 2 (uIcc 0 x) 0 x = complexExpQuadratic x := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero, pow_zero, zero_add,
      Nat.factorial_one, pow_one, Nat.factorial_two, Nat.cast_ofNat]
    rw [hwithin 0 0 left_mem_uIcc, hwithin 1 0 left_mem_uIcc,
      hwithin 2 0 left_mem_uIcc]
    simp [complexExpQuadratic]
    ring
  have hrem := taylor_integral_remainder
    (f := f) (x₀ := (0 : ℝ)) (x := x) (n := 2)
    (hcont.contDiffOn.of_le (by norm_num))
  rw [hpoly] at hrem
  norm_num [Nat.factorial] at hrem
  change ‖f x - complexExpQuadratic x‖ ≤ _
  rw [hrem]
  have hnorm : ∀ t ∈ uIoc (0 : ℝ) x,
      ‖((x - t) ^ 2 / (2 : ℝ)) • iteratedDerivWithin 3 f (uIcc 0 x) t‖ ≤
        (x - t) ^ 2 / 2 := by
    intro t ht
    rw [hwithin 3 t (uIoc_subset_uIcc ht)]
    have hexp : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_pow, norm_I,
      one_pow, one_mul, hexp, mul_one]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
  have hbound := intervalIntegral.norm_integral_le_abs_of_norm_le (μ := volume)
    (ae_restrict_of_forall_mem measurableSet_uIoc hnorm)
    ((by fun_prop : Continuous (fun t : ℝ => (x - t)^2 / 2)).intervalIntegrable _ _)
  have hscalar (t : ℝ) (z : ℂ) :
      (((x : ℂ) - (t : ℂ)) ^ 2 / 2) * z = ((x - t)^2 / 2 : ℝ) • z := by
    rw [Complex.real_smul]
    push_cast
    ring
  simp_rw [hscalar]
  refine hbound.trans_eq ?_
  have hint : (∫ t in (0 : ℝ)..x, (x - t)^2 / 2) = x^3 / 6 := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const]
    have hp : (fun t : ℝ => (x - t) ^ 2) = fun t => x^2 - 2*x*t + t^2 := by
      funext t
      ring
    rw [hp,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous (fun t : ℝ => x^2 - 2*x*t)).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun t : ℝ => t^2)).intervalIntegrable _ _),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous (fun _t : ℝ => x^2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun t : ℝ => 2*x*t)).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    ring
  rw [hint, abs_div, abs_pow]
  norm_num

/-- A global quadratic remainder bound for the negative real exponential. -/
theorem abs_exp_neg_sub_one_add_le_sq (a : ℝ) (ha : 0 ≤ a) :
    |Real.exp (-a) - (1 - a)| ≤ a ^ 2 := by
  have hnonneg : 0 ≤ Real.exp (-a) - (1 - a) := by
    linarith [Real.one_sub_le_exp_neg a]
  rw [abs_of_nonneg hnonneg]
  by_cases hle : a ≤ 1
  · have ht := Real.abs_exp_sub_one_sub_id_le
      (x := -a) (by simpa [abs_of_nonneg ha] using hle)
    have hnonneg' : 0 ≤ Real.exp (-a) - 1 - (-a) := by linarith
    rw [abs_of_nonneg hnonneg'] at ht
    convert ht using 1 <;> ring
  · have hexp : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsq : a ≤ a ^ 2 := by nlinarith
    nlinarith

end ExponentialRemainder

section CharacteristicProducts

/--
The characteristic function of a finite sum of independent, measurable block
scores is the product of the block characteristic functions.
-/
theorem charFun_independent_finite_sum_eq_product
    {Ω B : Type _} [MeasurableSpace Ω] [Fintype B]
    (P : Measure Ω) (Y : B → Ω → ℝ)
    (hMeas : ∀ b, AEMeasurable (Y b) P)
    (hIndep : iIndepFun Y P) (t : ℝ) :
    charFun (P.map (fun ω => ∑ b : B, Y b ω)) t =
      ∏ b : B, charFun (P.map (Y b)) t := by
  simpa using congrFun (hIndep.charFun_map_fun_sum_eq_prod hMeas) t

/--
Telescoping comparison of two finite products. Unit-norm factors make the
product error no larger than the sum of the coordinate errors.
-/
theorem finiteProduct_telescope_norm_le
    {B : Type _} [Fintype B] (f g : B → ℂ)
    (hf : ∀ b, ‖f b‖ ≤ 1) (hg : ∀ b, ‖g b‖ ≤ 1) :
    ‖(∏ b : B, f b) - ∏ b : B, g b‖ ≤ ∑ b : B, ‖f b - g b‖ := by
  classical
  have haux : ∀ s : Finset B,
      ‖(∏ b ∈ s, f b) - ∏ b ∈ s, g b‖ ≤ ∑ b ∈ s, ‖f b - g b‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
        have hfp : ‖∏ b ∈ s, f b‖ ≤ 1 :=
          (Finset.norm_prod_le s f).trans
            (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun b _ => hf b))
        have hgp : ‖∏ b ∈ s, g b‖ ≤ 1 :=
          (Finset.norm_prod_le s g).trans
            (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun b _ => hg b))
        calc
          ‖f a * ∏ b ∈ s, f b - g a * ∏ b ∈ s, g b‖ =
              ‖(f a - g a) * (∏ b ∈ s, f b) +
                g a * ((∏ b ∈ s, f b) - ∏ b ∈ s, g b)‖ := by
                congr 1
                ring
          _ ≤ ‖(f a - g a) * (∏ b ∈ s, f b)‖ +
              ‖g a * ((∏ b ∈ s, f b) - ∏ b ∈ s, g b)‖ := norm_add_le _ _
          _ = ‖f a - g a‖ * ‖∏ b ∈ s, f b‖ +
              ‖g a‖ * ‖(∏ b ∈ s, f b) - ∏ b ∈ s, g b‖ := by
                rw [norm_mul, norm_mul]
          _ ≤ ‖f a - g a‖ * 1 + 1 * (∑ b ∈ s, ‖f b - g b‖) := by
                gcongr
                exact hg a
          _ = ‖f a - g a‖ + ∑ b ∈ s, ‖f b - g b‖ := by ring
  exact haux Finset.univ

end CharacteristicProducts

section PrimitiveArrayCLT

variable {Ω : Type _} [MeasurableSpace Ω]
variable (Area : ℕ → Type _) [∀ n, Fintype (Area n)]
variable (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
variable (X : (n : ℕ) → Area n → Ω → ℝ)

/-- Absolute third-moment remainder normalized by `V_n^(3/2)`. -/
def thirdMomentRatio (n : ℕ) : ℝ :=
  (∑ b : Area n, ∫ ω, |X n b ω| ^ 3 ∂P n) /
    (totalVariance Area X P n) ^ (3 / 2 : ℝ)

/-- Lindeberg tail ratio at a fixed positive threshold. -/
def lindebergRatio (threshold : ℝ) (n : ℕ) : ℝ :=
  (∑ b : Area n,
      ∫ ω in { ω | threshold * Real.sqrt (totalVariance Area X P n) < |X n b ω| },
        (X n b ω) ^ 2 ∂P n) /
    totalVariance Area X P n

/--
Primitive assumptions for a non-iid block triangular array. No distributional
limit or variance-estimator consistency is included as an assumption.
-/
structure BlockTriangularArrayAssumptions : Prop where
  aemeasurable : ∀ n b, AEMeasurable (X n b) (P n)
  rowIndependent : ∀ n, iIndepFun (X n) (P n)
  mean_zero : ∀ n b, ∫ ω, X n b ω ∂P n = 0
  fourth_integrable : ∀ n b, Integrable (fun ω => (X n b ω) ^ 4) (P n)
  totalVariance_pos : ∀ n, 0 < totalVariance Area X P n
  fourthMomentRatio_tendsto_zero :
    Tendsto (fourthMomentRatio Area X P) atTop (nhds 0)

/-- A finite fourth moment on a probability space supplies the second moment
needed to define the block variance. -/
private lemma integrable_sq_of_integrable_fourth
    {S : Type _} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {Y : S → ℝ} (hY : AEMeasurable Y μ)
    (h4 : Integrable (fun ω => (Y ω) ^ 4) μ) :
    Integrable (fun ω => (Y ω) ^ 2) μ := by
  have h4' : Integrable (fun ω => ((Y ω) ^ 2) ^ 2) μ := by
    simpa [← pow_mul] using h4
  exact ((memLp_two_iff_integrable_sq
    (hY.pow_const 2).aestronglyMeasurable).2 h4').integrable (by norm_num)

private lemma charFun_sub_quadratic_norm_le
    {S : Type _} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (Z : S → ℝ) (hZ : AEMeasurable Z μ)
    (hmean : ∫ ω, Z ω ∂μ = 0)
    (h4 : Integrable (fun ω => (Z ω) ^ 4) μ) (u : ℝ) :
    ‖charFun (μ.map Z) u -
        ((1 : ℂ) - ((u ^ 2 * (∫ ω, (Z ω)^2 ∂μ) / 2 : ℝ) : ℂ))‖ ≤
      |u| ^ 3 * (∫ ω, |Z ω| ^ 3 ∂μ) / 6 := by
  have h4norm : Integrable (fun ω => ‖Z ω‖ ^ 4) μ := by
    simpa [Real.norm_eq_abs, abs_pow] using h4.norm
  have h1norm : Integrable (fun ω => ‖Z ω‖ ^ 1) μ :=
    integrable_norm_pow_of_le hZ.aestronglyMeasurable (by omega) h4norm
  have h2norm : Integrable (fun ω => ‖Z ω‖ ^ 2) μ :=
    integrable_norm_pow_of_le hZ.aestronglyMeasurable (by omega) h4norm
  have h3norm : Integrable (fun ω => ‖Z ω‖ ^ 3) μ :=
    integrable_norm_pow_of_le hZ.aestronglyMeasurable (by omega) h4norm
  have h1 : Integrable Z μ :=
    (integrable_norm_iff hZ.aestronglyMeasurable).mp (by simpa using h1norm)
  have h2 : Integrable (fun ω => (Z ω) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using h2norm
  have h3 : Integrable (fun ω => |Z ω| ^ 3) μ := by
    simpa [Real.norm_eq_abs] using h3norm
  have hexp : Integrable
      (fun ω => Complex.exp (Complex.I * (((Z ω * u : ℝ) : ℂ)))) μ := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards with ω
    rw [Complex.norm_exp]
    simp
  have hlin : Integrable
      (fun ω => Complex.I * (((Z ω * u : ℝ) : ℂ))) μ := by
    simpa [mul_comm] using ((h1.mul_const u).ofReal.const_mul Complex.I)
  have hquad : Integrable
      (fun ω => (((Z ω * u : ℝ) : ℂ) ^ 2 / 2)) μ := by
    have hreal : Integrable (fun ω => (Z ω * u) ^ 2) μ := by
      simpa [mul_pow, mul_comm] using h2.const_mul (u ^ 2)
    simpa using hreal.ofReal.div_const (2 : ℂ)
  have hpoly : Integrable (fun ω => complexExpQuadratic (Z ω * u)) μ := by
    exact (((integrable_const (1 : ℂ)).add hlin).sub hquad).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  have hchar : charFun (μ.map Z) u =
      ∫ ω, Complex.exp (Complex.I * (((Z ω * u : ℝ) : ℂ))) ∂μ := by
    rw [charFun_apply, integral_map]
    · congr with ω
      simp [mul_comm]
    · exact hZ
    · fun_prop
  have hpolyint : (∫ ω, complexExpQuadratic (Z ω * u) ∂μ) =
      (1 : ℂ) - ((u ^ 2 * (∫ ω, (Z ω)^2 ∂μ) / 2 : ℝ) : ℂ) := by
    have hsum : Integrable
        (fun ω => (1 : ℂ) + Complex.I * (((Z ω * u : ℝ) : ℂ))) μ := by
      exact ((integrable_const (1 : ℂ)).add hlin).congr
        (Filter.Eventually.of_forall fun _ => rfl)
    have hlinint : (∫ ω, Complex.I * (((Z ω * u : ℝ) : ℂ)) ∂μ) = 0 := by
      calc
        (∫ ω, Complex.I * (((Z ω * u : ℝ) : ℂ)) ∂μ) =
            Complex.I * ∫ ω, (((Z ω * u : ℝ) : ℂ)) ∂μ := by
              rw [integral_const_mul]
        _ = Complex.I * ((∫ ω, Z ω * u ∂μ : ℝ) : ℂ) :=
          congrArg (fun z : ℂ => Complex.I * z)
            (integral_ofReal (μ := μ) (f := fun ω => Z ω * u))
        _ = 0 := by rw [integral_mul_const, hmean]; simp
    have hquadint : (∫ ω, (((Z ω * u : ℝ) : ℂ) ^ 2 / 2) ∂μ) =
        ((u ^ 2 * (∫ ω, (Z ω)^2 ∂μ) / 2 : ℝ) : ℂ) := by
      calc
        (∫ ω, (((Z ω * u : ℝ) : ℂ) ^ 2 / 2) ∂μ) =
            ∫ ω, ((u ^ 2 * (Z ω)^2 / 2 : ℝ) : ℂ) ∂μ := by
              congr with ω
              push_cast
              ring
        _ = ((∫ ω, u ^ 2 * (Z ω)^2 / 2 ∂μ : ℝ) : ℂ) :=
          integral_ofReal (μ := μ) (f := fun ω => u ^ 2 * (Z ω)^2 / 2)
        _ = ((u ^ 2 * (∫ ω, (Z ω)^2 ∂μ) / 2 : ℝ) : ℂ) := by
              rw [integral_div, integral_const_mul]
    calc
      (∫ ω, complexExpQuadratic (Z ω * u) ∂μ) =
          (∫ ω, (1 : ℂ) + Complex.I * (((Z ω * u : ℝ) : ℂ)) ∂μ) -
            ∫ ω, (((Z ω * u : ℝ) : ℂ) ^ 2 / 2) ∂μ := by
              rw [← integral_sub hsum hquad]
              congr with ω
      _ = ((∫ _ω, (1 : ℂ) ∂μ) +
            ∫ ω, Complex.I * (((Z ω * u : ℝ) : ℂ)) ∂μ) -
            ∫ ω, (((Z ω * u : ℝ) : ℂ) ^ 2 / 2) ∂μ := by
              rw [integral_add (integrable_const (1 : ℂ)) hlin]
      _ = (1 : ℂ) - ((u ^ 2 * (∫ ω, (Z ω)^2 ∂μ) / 2 : ℝ) : ℂ) := by
        rw [integral_const, hlinint, hquadint]
        simp
  rw [hchar, ← hpolyint, ← integral_sub hexp hpoly]
  refine (norm_integral_le_of_norm_le
    (h3.const_mul (|u| ^ 3 / 6)) ?_).trans_eq ?_
  · filter_upwards with ω
    have hr := norm_exp_I_mul_sub_quadratic_le (Z ω * u)
    calc
      ‖Complex.exp (Complex.I * (((Z ω * u : ℝ) : ℂ))) -
          complexExpQuadratic (Z ω * u)‖
          ≤ |Z ω * u| ^ 3 / 6 := hr
      _ = |u| ^ 3 / 6 * |Z ω| ^ 3 := by
        rw [abs_mul]
        ring
  · rw [integral_const_mul]
    ring

private lemma norm_one_sub_sub_exp_neg_le_sq (a : ℝ) (ha : 0 ≤ a) :
    ‖(1 : ℂ) - (a : ℂ) - Complex.exp (-(a : ℂ))‖ ≤ a ^ 2 := by
  have hc : (1 : ℂ) - (a : ℂ) - Complex.exp (-(a : ℂ)) =
      (((1 - a) - Real.exp (-a) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact abs_exp_neg_sub_one_add_le_sq a ha

private lemma charFun_sub_gaussian_norm_le
    {S : Type _} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (Z : S → ℝ) (hZ : AEMeasurable Z μ)
    (hmean : ∫ ω, Z ω ∂μ = 0)
    (h4 : Integrable (fun ω => (Z ω) ^ 4) μ) (u : ℝ)
    (hfourth : (∫ ω, (Z ω)^2 ∂μ)^2 ≤ ∫ ω, (Z ω)^4 ∂μ) :
    ‖charFun (μ.map Z) u -
        Complex.exp (-(u^2) * (∫ ω, (Z ω)^2 ∂μ) / 2)‖ ≤
      |u|^3 * (∫ ω, |Z ω|^3 ∂μ) / 6 +
        u^4 * (∫ ω, (Z ω)^4 ∂μ) / 4 := by
  let m2 : ℝ := ∫ ω, (Z ω)^2 ∂μ
  let m4 : ℝ := ∫ ω, (Z ω)^4 ∂μ
  let a : ℝ := u ^ 2 * m2 / 2
  have hm2 : 0 ≤ m2 := integral_nonneg fun _ => sq_nonneg _
  have hm4 : 0 ≤ m4 := integral_nonneg fun _ => by positivity
  have ha : 0 ≤ a := by positivity
  have htaylor := charFun_sub_quadratic_norm_le μ Z hZ hmean h4 u
  have harg : (-(u^2) * (m2 : ℂ) / 2) = -(a : ℂ) := by
    norm_cast
    dsimp [a]
    ring
  have hgauss :
      ‖((1 : ℂ) - (a : ℂ)) - Complex.exp (-(u^2) * m2 / 2)‖ ≤
        u ^ 4 * m4 / 4 := by
    calc
      ‖((1 : ℂ) - (a : ℂ)) - Complex.exp (-(u^2) * m2 / 2)‖ =
          ‖((1 : ℂ) - (a : ℂ)) - Complex.exp (-(a : ℂ))‖ := by rw [harg]
      _ ≤ a ^ 2 := norm_one_sub_sub_exp_neg_le_sq a ha
      _ ≤ u ^ 4 * m4 / 4 := by
        calc
          a ^ 2 = u ^ 4 * m2 ^ 2 / 4 := by dsimp [a]; ring
          _ ≤ u ^ 4 * m4 / 4 := by gcongr
  calc
    ‖charFun (μ.map Z) u - Complex.exp (-(u^2) * m2 / 2)‖ =
        ‖(charFun (μ.map Z) u - ((1 : ℂ) - (a : ℂ))) +
          (((1 : ℂ) - (a : ℂ)) - Complex.exp (-(u^2) * m2 / 2))‖ := by
            congr 1
            ring
    _ ≤ ‖charFun (μ.map Z) u - ((1 : ℂ) - (a : ℂ))‖ +
          ‖((1 : ℂ) - (a : ℂ)) - Complex.exp (-(u^2) * m2 / 2)‖ := norm_add_le _ _
    _ ≤ |u|^3 * (∫ ω, |Z ω|^3 ∂μ) / 6 + u^4 * m4 / 4 := by
      apply add_le_add
      · simpa [a, m2] using htaylor
      · exact hgauss

private lemma integral_abs_cube_le_sqrt_mul_sqrt
    {S : Type _} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (Z : S → ℝ) (hZ : AEMeasurable Z μ)
    (h4 : Integrable (fun ω => (Z ω) ^ 4) μ) :
    (∫ ω, |Z ω| ^ 3 ∂μ) ≤
      Real.sqrt (∫ ω, (Z ω)^2 ∂μ) * Real.sqrt (∫ ω, (Z ω)^4 ∂μ) := by
  have h4norm : Integrable (fun ω => ‖Z ω‖ ^ 4) μ := by
    simpa [Real.norm_eq_abs, abs_pow] using h4.norm
  have h2norm : Integrable (fun ω => ‖Z ω‖ ^ 2) μ :=
    integrable_norm_pow_of_le hZ.aestronglyMeasurable (by omega) h4norm
  have h2 : Integrable (fun ω => (Z ω)^2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using h2norm
  have h4' : Integrable (fun ω => ((Z ω)^2)^2) μ := by
    simpa [← pow_mul] using h4
  have hmem2 : MemLp Z 2 μ :=
    (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).2 h2
  have hmem22 : MemLp (fun ω => (Z ω)^2) 2 μ :=
    (memLp_two_iff_integrable_sq
      (hZ.pow_const 2).aestronglyMeasurable).2 h4'
  have hh := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2)
    Real.HolderConjugate.two_two (by simpa using hmem2) (by simpa using hmem22)
  simp only [Real.norm_eq_abs, abs_pow] at hh
  simp only [Real.rpow_two] at hh
  have he2 : (∫ ω, |Z ω| ^ 2 ∂μ) = ∫ ω, (Z ω)^2 ∂μ := by
    congr with ω
    exact sq_abs (Z ω)
  have he4 : (∫ ω, (|Z ω| ^ 2) ^ 2 ∂μ) = ∫ ω, (Z ω)^4 ∂μ := by
    congr with ω
    rw [sq_abs]
    ring
  calc
    (∫ ω, |Z ω| ^ 3 ∂μ) = ∫ ω, |Z ω| * |Z ω| ^ 2 ∂μ := by
      congr with ω
      ring
    _ ≤ (∫ ω, |Z ω| ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫ ω, (|Z ω| ^ 2) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := hh
    _ = (∫ ω, (Z ω)^2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫ ω, (Z ω)^4 ∂μ) ^ (1 / 2 : ℝ) := by
      exact congrArg₂ (· * ·)
        (congrArg (fun x : ℝ => x ^ (1 / 2 : ℝ)) he2)
        (congrArg (fun x : ℝ => x ^ (1 / 2 : ℝ)) he4)
    _ = Real.sqrt (∫ ω, (Z ω)^2 ∂μ) *
        Real.sqrt (∫ ω, (Z ω)^4 ∂μ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- The normalized row-total characteristic function converges pointwise to `exp(-t²/2)`. -/
theorem normalizedTotalScore_charFun_tendsto
    (h : BlockTriangularArrayAssumptions Area P X) (t : ℝ) :
    Tendsto
      (fun n => charFun ((P n).map (normalizedTotalScore Area X P n)) t)
      atTop (nhds (Complex.exp (-t ^ 2 / 2))) := by
  -- Total variance V_n = Σ_b E[X_nb²]
  set V := fun n : ℕ => totalVariance Area X P n with hVdef
  have hVpos : ∀ n, 0 < V n := h.totalVariance_pos
  have hVpos' : ∀ n, V n ≠ 0 := fun n => by linarith [hVpos n]
  have hVsqrt_pos : ∀ n, 0 < Real.sqrt (V n) := fun n =>
    Real.sqrt_pos.mpr (hVpos n)
  have hVsqrt_ne_zero : ∀ n, Real.sqrt (V n) ≠ 0 := fun n => by
    linarith [hVsqrt_pos n]
  -- Normalized block score: Y_nb = X_nb / √V_n
  set Y := fun n b ω => X n b ω / Real.sqrt (V n) with hYdef
  -- AEMeasurable and independence for Y
  have hY_aemeasurable (n b) : AEMeasurable (Y n b) (P n) := by
    dsimp [Y]
    exact (h.aemeasurable n b).div_const (Real.sqrt (V n))
  have hY_indep (n) : iIndepFun (Y n) (P n) :=
    (h.rowIndependent n).comp (fun _b => fun x => x / Real.sqrt (V n))
      (fun _b => measurable_id.div_const (Real.sqrt (V n)))
  -- Factor the characteristic function using independence
  have h_factor (n : ℕ) : charFun ((P n).map (normalizedTotalScore Area X P n)) t =
      ∏ b : Area n, charFun ((P n).map (Y n b)) t := by
    have hfun : normalizedTotalScore Area X P n = fun ω => ∑ b : Area n, Y n b ω := by
      funext ω
      simp [normalizedTotalScore, totalScore, Y, Finset.sum_div, V]
    rw [hfun]
    simpa using charFun_independent_finite_sum_eq_product (P n) (Y n)
      (hY_aemeasurable n) (hY_indep n) t
  -- The sum of normalized second moments equals 1
  have h_sum_sq (n : ℕ) : (∑ b : Area n, ∫ ω, (Y n b ω)^2 ∂P n) = 1 := by
    calc
      (∑ b : Area n, ∫ ω, (Y n b ω)^2 ∂P n) =
          (∑ b : Area n, ∫ ω, (X n b ω)^2 / (V n) ∂P n) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp [Y]
        congr with ω
        rw [div_pow, Real.sq_sqrt (hVpos n).le]
      _ = (∑ b : Area n, (∫ ω, (X n b ω)^2 ∂P n) / (V n)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_div]
      _ = ((∑ b : Area n, ∫ ω, (X n b ω)^2 ∂P n) : ℝ) / (V n) := by
        rw [Finset.sum_div]
      _ = V n / V n := by rfl
      _ = 1 := by field_simp [hVpos' n]
  -- Helper: fourth moment bound via Cauchy-Schwarz
  have h_fourth_bound (n b) : (∫ ω, (Y n b ω)^2 ∂P n)^2 ≤ ∫ ω, (Y n b ω)^4 ∂P n := by
    have hY4 : Integrable (fun ω => (Y n b ω)^4) (P n) := by
      have hdiv := (h.fourth_integrable n b).div_const ((Real.sqrt (V n)) ^ 4)
      simpa [Y, div_pow] using hdiv
    have hY4' : Integrable (fun ω => ((Y n b ω)^2)^2) (P n) := by
      simpa [← pow_mul] using hY4
    have hmem : MemLp (fun ω => (Y n b ω)^2) 2 (P n) :=
      (memLp_two_iff_integrable_sq
        ((hY_aemeasurable n b).pow_const 2).aestronglyMeasurable).2 hY4'
    have hv := variance_nonneg (fun ω => (Y n b ω)^2) (P n)
    rw [variance_eq_sub hmem] at hv
    simpa [Pi.pow_apply, ← pow_mul] using hv
  -- For each block, bound |charFun - exp(-t² * E[Y²]/2)|
  have h_block_bound (n : ℕ) (b : Area n) :
      ‖charFun ((P n).map (Y n b)) t - Complex.exp (-(t^2) * (∫ ω, (Y n b ω)^2 ∂P n) / 2)‖ ≤
      |t|^3 * (∫ ω, |Y n b ω|^3 ∂P n) / 6 + t^4 * (∫ ω, (Y n b ω)^4 ∂P n) / 4 := by
    have hY4 : Integrable (fun ω => (Y n b ω)^4) (P n) := by
      have hdiv := (h.fourth_integrable n b).div_const ((Real.sqrt (V n)) ^ 4)
      simpa [Y, div_pow] using hdiv
    have hYmean : ∫ ω, Y n b ω ∂P n = 0 := by
      dsimp [Y]
      rw [integral_div, h.mean_zero]
      simp
    exact charFun_sub_gaussian_norm_le (P n) (Y n b) (hY_aemeasurable n b)
      hYmean hY4 t (h_fourth_bound n b)
  -- Product bound using finiteProduct_telescope_norm_le
  have h_prod_bound (n : ℕ) :
      ‖(∏ b : Area n, charFun ((P n).map (Y n b)) t) -
       ∏ b : Area n, Complex.exp (-(t^2) * (∫ ω, (Y n b ω)^2 ∂P n) / 2)‖ ≤
      ∑ b : Area n, (‖charFun ((P n).map (Y n b)) t -
        Complex.exp (-(t^2) * (∫ ω, (Y n b ω)^2 ∂P n) / 2)‖) := by
    refine finiteProduct_telescope_norm_le _ _ (fun b => ?_) (fun b => ?_)
    · -- ‖charFun‖ ≤ 1 (characteristic function of a probability measure has norm ≤ 1)
      letI : IsProbabilityMeasure ((P n).map (Y n b)) :=
        Measure.isProbabilityMeasure_map (hY_aemeasurable n b)
      exact norm_charFun_le_one t
    · -- ‖exp(-t²*E[Y²]/2)‖ ≤ 1
      have h_nonpos : -(t^2) * (∫ ω, (Y n b ω)^2 ∂P n) / 2 ≤ 0 := by
        have hint : 0 ≤ ∫ ω, (Y n b ω)^2 ∂P n := integral_nonneg fun _ => sq_nonneg _
        nlinarith [sq_nonneg t]
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      norm_num
      rw [show ((t : ℂ) ^ 2).re = t ^ 2 by simp [pow_two]]
      convert h_nonpos using 1 <;> ring
  -- The product of exponentials telescopes to exp(-t²/2)
  have h_exp_prod (n : ℕ) :
      ∏ b : Area n, Complex.exp (-(t^2) * (∫ ω, (Y n b ω)^2 ∂P n) / 2) =
      Complex.exp (-(t^2) / 2) := by
    calc
      ∏ b : Area n, Complex.exp (-(t^2) * (∫ ω, (Y n b ω)^2 ∂P n) / 2) =
          Complex.exp (∑ b : Area n, (-(t^2) * (∫ ω, (Y n b ω)^2 ∂P n) / 2)) := by
        rw [Complex.exp_sum]
      _ = Complex.exp (-(t^2) / 2 * (∑ b : Area n, ∫ ω, (Y n b ω)^2 ∂P n)) := by
        congr 1
        push_cast
        rw [Finset.mul_sum]
        ring_nf
      _ = Complex.exp (-(t^2) / 2 * 1) := by simp [h_sum_sq n]
      _ = Complex.exp (-(t^2) / 2) := by ring_nf
  -- Combine everything
  have h_main (n : ℕ) :
      ‖charFun ((P n).map (normalizedTotalScore Area X P n)) t - Complex.exp (-(t^2) / 2)‖ ≤
      (∑ b : Area n, (‖charFun ((P n).map (Y n b)) t -
        Complex.exp (-(t^2) * (∫ ω, (Y n b ω)^2 ∂P n) / 2)‖)) := by
    rw [h_factor n]
    calc
      ‖(∏ b : Area n, charFun ((P n).map (Y n b)) t) - Complex.exp (-(t^2) / 2)‖ =
        ‖(∏ b : Area n, charFun ((P n).map (Y n b)) t) -
          ∏ b : Area n, Complex.exp (-(t^2) * (∫ ω, (Y n b ω)^2 ∂P n) / 2)‖ := by
            rw [h_exp_prod n]
      _ ≤
          ∑ b : Area n, (‖charFun ((P n).map (Y n b)) t -
            Complex.exp (-(t^2) * (∫ ω, (Y n b ω)^2 ∂P n) / 2)‖) := h_prod_bound n
  let R4 : ℕ → ℝ := fun n => ∑ b : Area n, ∫ ω, (Y n b ω)^4 ∂P n
  let R3 : ℕ → ℝ := fun n => ∑ b : Area n, ∫ ω, |Y n b ω|^3 ∂P n
  have hY4 (n : ℕ) (b : Area n) : Integrable (fun ω => (Y n b ω)^4) (P n) := by
    have hdiv := (h.fourth_integrable n b).div_const ((Real.sqrt (V n)) ^ 4)
    simpa [Y, div_pow] using hdiv
  have hR4_eq (n : ℕ) : R4 n = fourthMomentRatio Area X P n := by
    have hsqrt4 : (Real.sqrt (V n)) ^ 4 = (V n) ^ 2 := by
      calc
        (Real.sqrt (V n)) ^ 4 = ((Real.sqrt (V n)) ^ 2) ^ 2 := by ring
        _ = (V n) ^ 2 := by rw [Real.sq_sqrt (hVpos n).le]
    dsimp [R4, fourthMomentRatio, Y]
    change (∑ b : Area n, ∫ ω, (X n b ω / Real.sqrt (V n)) ^ 4 ∂P n) =
      (∑ b : Area n, ∫ ω, (X n b ω)^4 ∂P n) / (V n)^2
    calc
      (∑ b : Area n, ∫ ω, (X n b ω / Real.sqrt (V n)) ^ 4 ∂P n) =
          ∑ b : Area n, (∫ ω, (X n b ω)^4 ∂P n) / (Real.sqrt (V n))^4 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            calc
              (∫ ω, (X n b ω / Real.sqrt (V n)) ^ 4 ∂P n) =
                  ∫ ω, (X n b ω)^4 / (Real.sqrt (V n))^4 ∂P n := by
                    congr with ω
                    rw [div_pow]
              _ = (∫ ω, (X n b ω)^4 ∂P n) / (Real.sqrt (V n))^4 := by
                rw [integral_div]
      _ = (∑ b : Area n, ∫ ω, (X n b ω)^4 ∂P n) /
          (Real.sqrt (V n))^4 := by rw [Finset.sum_div]
      _ = (∑ b : Area n, ∫ ω, (X n b ω)^4 ∂P n) / (V n)^2 := by
        rw [hsqrt4]
  have hR4_tendsto : Tendsto R4 atTop (nhds 0) :=
    h.fourthMomentRatio_tendsto_zero.congr (fun n => (hR4_eq n).symm)
  have hR4_nonneg (n : ℕ) : 0 ≤ R4 n := by
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hR3_nonneg (n : ℕ) : 0 ≤ R3 n := by
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hR3_le (n : ℕ) : R3 n ≤ Real.sqrt (R4 n) := by
    calc
      R3 n ≤ ∑ b : Area n,
          Real.sqrt (∫ ω, (Y n b ω)^2 ∂P n) *
            Real.sqrt (∫ ω, (Y n b ω)^4 ∂P n) := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact integral_abs_cube_le_sqrt_mul_sqrt (P n) (Y n b)
          (hY_aemeasurable n b) (hY4 n b)
      _ ≤ Real.sqrt (∑ b : Area n, ∫ ω, (Y n b ω)^2 ∂P n) *
          Real.sqrt (∑ b : Area n, ∫ ω, (Y n b ω)^4 ∂P n) := by
        simpa using Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Area n))
          (fun b => integral_nonneg fun _ => sq_nonneg _)
          (fun b => integral_nonneg fun _ => by positivity)
      _ = Real.sqrt (R4 n) := by rw [h_sum_sq n]; simp [R4]
  have hR3_tendsto : Tendsto R3 atTop (nhds 0) := by
    apply squeeze_zero hR3_nonneg hR3_le
    simpa using hR4_tendsto.sqrt
  have herror_le (n : ℕ) :
      (∑ b : Area n, ‖charFun ((P n).map (Y n b)) t -
        Complex.exp (-(t^2) * (∫ ω, (Y n b ω)^2 ∂P n) / 2)‖) ≤
      |t|^3 * R3 n / 6 + t^4 * R4 n / 4 := by
    calc
      (∑ b : Area n, ‖charFun ((P n).map (Y n b)) t -
          Complex.exp (-(t^2) * (∫ ω, (Y n b ω)^2 ∂P n) / 2)‖) ≤
          ∑ b : Area n, (|t|^3 * (∫ ω, |Y n b ω|^3 ∂P n) / 6 +
            t^4 * (∫ ω, (Y n b ω)^4 ∂P n) / 4) := by
              exact Finset.sum_le_sum fun b _ => h_block_bound n b
      _ = |t|^3 * R3 n / 6 + t^4 * R4 n / 4 := by
        dsimp [R3, R4]
        rw [Finset.sum_add_distrib]
        congr 1
        · simp_rw [mul_div_assoc]
          rw [← Finset.mul_sum, Finset.sum_div]
        · simp_rw [mul_div_assoc]
          rw [← Finset.mul_sum, Finset.sum_div]
  have hupper_tendsto : Tendsto
      (fun n => |t|^3 * R3 n / 6 + t^4 * R4 n / 4) atTop (nhds 0) := by
    have h3 : Tendsto (fun n => |t|^3 * R3 n / 6) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hR3_tendsto).div_const 6
    have h4 : Tendsto (fun n => t^4 * R4 n / 4) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hR4_tendsto).div_const 4
    simpa using h3.add h4
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (h_main n).trans (herror_le n))
  exact hupper_tendsto

/--
Non-iid block triangular-array CLT proved from fourth-moment negligibility.
The row law and the finite area type may both vary with `n`.
-/
theorem blockScore_tendstoInDistribution_gaussian
    {Ωlim : Type _} [MeasurableSpace Ωlim]
    {Plim : Measure Ωlim} [IsProbabilityMeasure Plim]
    (Z : Ωlim → ℝ) (hZ : HasLaw Z (gaussianReal 0 1) Plim)
    (h : BlockTriangularArrayAssumptions Area P X) :
    TendstoInDistribution
      (normalizedTotalScore Area X P) atTop Z P Plim := by
  refine {
    forall_aemeasurable := ?_
    tendsto := ?_
  }
  · intro n
    exact (Finset.aemeasurable_fun_sum Finset.univ
      (fun b _ => h.aemeasurable n b)).div_const _
  · refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 (fun t => ?_)
    rw! [hZ.map_eq]
    simpa [charFun_gaussianReal, neg_div] using
      normalizedTotalScore_charFun_tendsto Area P X h t

/--
Feasible squared block scores are ratio-consistent under the primitive
fourth-moment condition.  The proof uses independence of the squared blocks,
`IndepFun.variance_sum`, and Chebyshev's inequality under each row law `P n`.
-/
theorem varianceHat_div_totalVariance_tendstoInMeasure_one
    (h : BlockTriangularArrayAssumptions Area P X) :
    TendstoInRowMeasure P
      (fun n ω => varianceHat Area X n ω / totalVariance Area X P n) 1 := by
  intro ε hε
  let V : ℕ → ℝ := fun n => totalVariance Area X P n
  let Z : (n : ℕ) → Area n → Ω → ℝ := fun n b ω => (X n b ω) ^ 2
  have hVpos (n : ℕ) : 0 < V n := h.totalVariance_pos n
  have hZmem (n : ℕ) (b : Area n) : MemLp (Z n b) 2 (P n) := by
    refine (memLp_two_iff_integrable_sq
      ((h.aemeasurable n b).pow_const 2).aestronglyMeasurable).2 ?_
    simpa [Z, ← pow_mul] using h.fourth_integrable n b
  have hsum_mem (n : ℕ) :
      MemLp (fun ω => varianceHat Area X n ω) 2 (P n) := by
    have hs := memLp_finsetSum' (Finset.univ : Finset (Area n))
      (fun b _ => hZmem n b)
    convert hs using 1
    funext ω
    simp [varianceHat, Z, Finset.sum_apply]
  have hmean (n : ℕ) :
      ∫ ω, varianceHat Area X n ω ∂P n = V n := by
    change (∫ ω, ∑ b : Area n, Z n b ω ∂P n) = V n
    rw [integral_finsetSum (Finset.univ : Finset (Area n))
      (fun b _ => (hZmem n b).integrable (by norm_num))]
    rfl
  have hindep (n : ℕ) : Set.Pairwise (↑(Finset.univ : Finset (Area n)))
      (fun b c => Z n b ⟂ᵢ[P n] Z n c) := by
    intro b _ c _ hbc
    simpa [Z, Function.comp_def] using
      ((h.rowIndependent n).indepFun hbc).comp
        (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hvar (n : ℕ) :
      Var[fun ω => varianceHat Area X n ω; P n] =
        ∑ b : Area n, Var[Z n b; P n] := by
    rw [show (fun ω => varianceHat Area X n ω) =
        ∑ b : Area n, Z n b by
          funext ω; simp [varianceHat, Z]]
    simpa using IndepFun.variance_sum (fun b _ => hZmem n b) (hindep n)
  have hvar_le (n : ℕ) :
      Var[fun ω => varianceHat Area X n ω; P n] ≤
        ∑ b : Area n, ∫ ω, (X n b ω) ^ 4 ∂P n := by
    rw [hvar n]
    refine Finset.sum_le_sum fun b _ => ?_
    have hb := variance_le_expectation_sq (hZmem n b).1
    simpa [Z, Pi.pow_apply, ← pow_mul] using hb
  have hbound (n : ℕ) :
      P n {ω | ε ≤
          |varianceHat Area X n ω / totalVariance Area X P n - 1|} ≤
        ENNReal.ofReal (fourthMomentRatio Area X P n / ε ^ 2) := by
    have hVne : V n ≠ 0 := (hVpos n).ne'
    have hset :
        {ω | ε ≤ |varianceHat Area X n ω / V n - 1|} =
          {ω | ε * V n ≤ |varianceHat Area X n ω - V n|} := by
      ext ω
      have hid : varianceHat Area X n ω / V n - 1 =
          (varianceHat Area X n ω - V n) / V n := by
        field_simp
      rw [Set.mem_setOf_eq, Set.mem_setOf_eq, hid, abs_div,
        abs_of_pos (hVpos n)]
      exact le_div_iff₀ (hVpos n)
    change P n {ω | ε ≤ |varianceHat Area X n ω / V n - 1|} ≤ _
    rw [hset]
    have hcheb := meas_ge_le_variance_div_sq (hsum_mem n)
      (mul_pos hε (hVpos n))
    rw [hmean n] at hcheb
    refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      Var[fun ω => varianceHat Area X n ω; P n] / (ε * V n) ^ 2 ≤
          (∑ b : Area n, ∫ ω, (X n b ω) ^ 4 ∂P n) / (ε * V n) ^ 2 := by
            gcongr
            exact hvar_le n
      _ = fourthMomentRatio Area X P n / ε ^ 2 := by
        dsimp [fourthMomentRatio, V]
        field_simp
        <;> ring
  have hu : Tendsto
      (fun n => ENNReal.ofReal (fourthMomentRatio Area X P n / ε ^ 2))
      atTop (nhds 0) := by
    have hr : Tendsto (fun n => fourthMomentRatio Area X P n / ε ^ 2)
        atTop (nhds 0) := by
      simpa using h.fourthMomentRatio_tendsto_zero.div_const (ε ^ 2)
    simpa using ENNReal.tendsto_ofReal hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu
    (Filter.Eventually.of_forall fun _ => bot_le)
    (Filter.Eventually.of_forall hbound)

/-- Square-root consistency of the feasible variance ratio. -/
theorem sqrt_varianceHat_div_totalVariance_tendstoInMeasure_one
    (h : BlockTriangularArrayAssumptions Area P X) :
    TendstoInRowMeasure P
      (fun n ω => Real.sqrt
        (varianceHat Area X n ω / totalVariance Area X P n)) 1 := by
  simpa using
    (varianceHat_div_totalVariance_tendstoInMeasure_one Area P X h).continuousAt_comp
      Real.sqrt (Real.continuous_sqrt.continuousAt)

/-- Consistency of the inverse feasible-SE multiplier used for studentization. -/
theorem inverseSERatio_tendstoInMeasure_one
    (h : BlockTriangularArrayAssumptions Area P X) :
    TendstoInRowMeasure P (inverseSERatio Area X P) 1 := by
  let g : ℝ → ℝ := fun x => 1 / Real.sqrt x
  have hg : ContinuousAt g 1 := by
    exact continuousAt_const.div continuousAt_id.sqrt (by norm_num)
  have hc :=
    (varianceHat_div_totalVariance_tendstoInMeasure_one Area P X h).continuousAt_comp g hg
  have heq (n : ℕ) (ω : Ω) :
      g (varianceHat Area X n ω / totalVariance Area X P n) =
        inverseSERatio Area X P n ω := by
    have hV : 0 < totalVariance Area X P n := h.totalVariance_pos n
    have hVH : 0 ≤ varianceHat Area X n ω := by
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp [g, inverseSERatio]
    rw [Real.sqrt_div hVH]
    by_cases hz : Real.sqrt (varianceHat Area X n ω) = 0
    · simp [hz]
    · field_simp [hz, (Real.sqrt_pos.mpr hV).ne']
  convert hc using 1
  · funext n ω
    exact (heq n ω).symm
  · simp [g]

/-- Fourth-moment negligibility implies the Lyapunov third-moment remainder vanishes. -/
theorem thirdMomentRatio_tendsto_zero
    (h : BlockTriangularArrayAssumptions Area P X) :
    Tendsto (thirdMomentRatio Area P X) atTop (nhds 0) := by
  let V : ℕ → ℝ := fun n => totalVariance Area X P n
  let S4 : ℕ → ℝ := fun n => ∑ b : Area n, ∫ ω, (X n b ω) ^ 4 ∂P n
  have hVpos (n : ℕ) : 0 < V n := h.totalVariance_pos n
  have hS4nonneg (n : ℕ) : 0 ≤ S4 n := by
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
  have hthird_nonneg (n : ℕ) : 0 ≤ thirdMomentRatio Area P X n := by
    exact div_nonneg
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity)
      (Real.rpow_nonneg (hVpos n).le _)
  have hthird_le (n : ℕ) :
      thirdMomentRatio Area P X n ≤ Real.sqrt (fourthMomentRatio Area X P n) := by
    have hsum : (∑ b : Area n, ∫ ω, |X n b ω| ^ 3 ∂P n) ≤
        Real.sqrt (V n) * Real.sqrt (S4 n) := by
      calc
        (∑ b : Area n, ∫ ω, |X n b ω| ^ 3 ∂P n) ≤
            ∑ b : Area n,
              Real.sqrt (∫ ω, (X n b ω)^2 ∂P n) *
                Real.sqrt (∫ ω, (X n b ω)^4 ∂P n) := by
          refine Finset.sum_le_sum fun b _ => ?_
          exact integral_abs_cube_le_sqrt_mul_sqrt (P n) (X n b)
            (h.aemeasurable n b) (h.fourth_integrable n b)
        _ ≤ Real.sqrt (∑ b : Area n, ∫ ω, (X n b ω)^2 ∂P n) *
              Real.sqrt (∑ b : Area n, ∫ ω, (X n b ω)^4 ∂P n) := by
          simpa using Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Area n))
            (fun b => integral_nonneg fun _ => sq_nonneg _)
            (fun b => integral_nonneg fun _ => by positivity)
        _ = Real.sqrt (V n) * Real.sqrt (S4 n) := rfl
    have hsqrtV : 0 < Real.sqrt (V n) := Real.sqrt_pos.mpr (hVpos n)
    have hrpow : V n ^ (3 / 2 : ℝ) = Real.sqrt (V n) ^ (3 : ℝ) := by
      simpa using Real.rpow_div_two_eq_sqrt (r := 3) (hVpos n).le
    have hsqrt_rpow : Real.sqrt (V n) ^ (3 : ℝ) =
        Real.sqrt (V n) ^ (3 : ℕ) := by
      rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      thirdMomentRatio Area P X n =
          (∑ b : Area n, ∫ ω, |X n b ω| ^ 3 ∂P n) /
            Real.sqrt (V n) ^ (3 : ℝ) := by
              dsimp [thirdMomentRatio]
              rw [hrpow]
      _ ≤ (Real.sqrt (V n) * Real.sqrt (S4 n)) /
            Real.sqrt (V n) ^ (3 : ℝ) := by gcongr
      _ = Real.sqrt (S4 n) / V n := by
        rw [hsqrt_rpow]
        calc
          Real.sqrt (V n) * Real.sqrt (S4 n) / Real.sqrt (V n) ^ 3 =
              Real.sqrt (S4 n) / Real.sqrt (V n)^2 := by
                field_simp [hsqrtV.ne']
          _ = Real.sqrt (S4 n) / V n := by
            rw [Real.sq_sqrt (hVpos n).le]
      _ = Real.sqrt (S4 n / (V n)^2) := by
        rw [Real.sqrt_div (hS4nonneg n), Real.sqrt_sq_eq_abs,
          abs_of_pos (hVpos n)]
      _ = Real.sqrt (fourthMomentRatio Area X P n) := rfl
  apply squeeze_zero hthird_nonneg hthird_le
  simpa using h.fourthMomentRatio_tendsto_zero.sqrt

/--
The primitive fourth-moment condition implies Lindeberg at every positive
threshold; no Lindeberg or CLT conclusion is assumed in the array structure.
-/
theorem lindebergRatio_tendsto_zero
    (h : BlockTriangularArrayAssumptions Area P X)
    (threshold : ℝ) (hthreshold : 0 < threshold) :
    Tendsto (lindebergRatio Area P X threshold) atTop (nhds 0) := by
  let V : ℕ → ℝ := fun n => totalVariance Area X P n
  have hVpos (n : ℕ) : 0 < V n := h.totalVariance_pos n
  have htail_le (n : ℕ) (b : Area n) :
      (∫ ω in {ω | threshold * Real.sqrt (V n) < |X n b ω|},
          (X n b ω)^2 ∂P n) ≤
        (∫ ω, (X n b ω)^4 ∂P n) / (threshold^2 * V n) := by
    let A : Set Ω := {ω | threshold * Real.sqrt (V n) < |X n b ω|}
    have h2 := integrable_sq_of_integrable_fourth (h.aemeasurable n b)
      (h.fourth_integrable n b)
    have hden : 0 < threshold^2 * V n := mul_pos (sq_pos_of_pos hthreshold) (hVpos n)
    have hupper : Integrable (fun ω => (X n b ω)^4 / (threshold^2 * V n)) (P n) :=
      (h.fourth_integrable n b).div_const _
    have hA : NullMeasurableSet A (P n) :=
      nullMeasurableSet_lt aemeasurable_const (h.aemeasurable n b).abs
    have hpoint (ω : Ω) (hω : ω ∈ A) :
        (X n b ω)^2 ≤ (X n b ω)^4 / (threshold^2 * V n) := by
      change threshold * Real.sqrt (V n) < |X n b ω| at hω
      apply (le_div_iff₀ hden).2
      have hsqrt : (Real.sqrt (V n))^2 = V n := Real.sq_sqrt (hVpos n).le
      have hsq : (threshold * Real.sqrt (V n))^2 < |X n b ω|^2 := by
        nlinarith [abs_nonneg (X n b ω), mul_pos hthreshold
          (Real.sqrt_pos.mpr (hVpos n))]
      calc
        (X n b ω)^2 * (threshold^2 * V n) =
            (X n b ω)^2 * (threshold * Real.sqrt (V n))^2 := by
              rw [mul_pow, hsqrt]
        _ ≤ (X n b ω)^2 * |X n b ω|^2 :=
          mul_le_mul_of_nonneg_left hsq.le (sq_nonneg _)
        _ = (X n b ω)^4 := by rw [sq_abs]; ring
    calc
      (∫ ω in A, (X n b ω)^2 ∂P n) ≤
          ∫ ω in A, (X n b ω)^4 / (threshold^2 * V n) ∂P n :=
        setIntegral_mono_on₀ h2.integrableOn hupper.integrableOn hA hpoint
      _ ≤ ∫ ω, (X n b ω)^4 / (threshold^2 * V n) ∂P n :=
        setIntegral_le_integral hupper
          (Filter.Eventually.of_forall fun _ => div_nonneg (by positivity) hden.le)
      _ = (∫ ω, (X n b ω)^4 ∂P n) / (threshold^2 * V n) := by
        rw [integral_div]
  have hratio_nonneg (n : ℕ) : 0 ≤ lindebergRatio Area P X threshold n := by
    exact div_nonneg
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (hVpos n).le
  have hratio_le (n : ℕ) :
      lindebergRatio Area P X threshold n ≤
        fourthMomentRatio Area X P n / threshold^2 := by
    dsimp [lindebergRatio]
    change (∑ b : Area n,
        ∫ ω in {ω | threshold * Real.sqrt (V n) < |X n b ω|},
          (X n b ω)^2 ∂P n) / V n ≤ _
    calc
      _ ≤ (∑ b : Area n,
          (∫ ω, (X n b ω)^4 ∂P n) / (threshold^2 * V n)) / V n := by
            exact div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun b _ => htail_le n b) (hVpos n).le
      _ = fourthMomentRatio Area X P n / threshold^2 := by
        change ((∑ b : Area n, (∫ ω, (X n b ω)^4 ∂P n) /
            (threshold^2 * V n)) / V n) =
          ((∑ b : Area n, ∫ ω, (X n b ω)^4 ∂P n) / (V n)^2) / threshold^2
        rw [← Finset.sum_div, div_div, div_div]
        congr 1
        ring
  apply squeeze_zero hratio_nonneg hratio_le
  simpa using h.fourthMomentRatio_tendsto_zero.div_const (threshold^2)

end PrimitiveArrayCLT

end ContinuousCCV.PanelIV

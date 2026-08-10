import ContinuousCCV

/-!
# Finite-dimensional FWL and just-identified IV algebra

This module supplies the fixed-design linear algebra used by the panel-IV
shock-block construction. Nuisance columns may encode county effects, year
effects, and included controls after collinear columns have been removed.
-/

noncomputable section

open scoped BigOperators Matrix
open Finset

namespace ContinuousCCV.PanelIV

section FiniteLinearAlgebra

variable {I K : Type _} [Fintype I] [Fintype K]

/-- Dot product of two real vectors indexed by a finite type. -/
def dot (x y : I → ℝ) : ℝ :=
  ∑ i : I, x i * y i

/-- Apply a finite kernel to a vector. -/
def kernelApply (A : I → I → ℝ) (x : I → ℝ) : I → ℝ :=
  Matrix.mulVec A x

/-- Product of two finite kernels. -/
def kernelMul (A B : I → I → ℝ) : I → I → ℝ :=
  let Am : Matrix I I ℝ := fun i j => A i j
  let Bm : Matrix I I ℝ := fun i j => B i j
  Am * Bm

/-- Identity kernel on a finite index type. -/
def identityKernel [DecidableEq I] : I → I → ℝ :=
  (1 : Matrix I I ℝ)

/-- Gram matrix of the nuisance-column array `X`. -/
def nuisanceGram (X : I → K → ℝ) : K → K → ℝ :=
  let Xm : Matrix I K ℝ := fun i k => X i k
  Xm.transpose * Xm

/-- Observation-space projection kernel `X (X'X)⁻¹ X'`. -/
def projectionKernel (X : I → K → ℝ) (Ginv : K → K → ℝ) : I → I → ℝ :=
  let Xm : Matrix I K ℝ := fun i k => X i k
  let H : Matrix K K ℝ := fun a b => Ginv a b
  Xm * (H * Xm.transpose)

/-- Concrete residual kernel `I - X (X'X)⁻¹ X'`. -/
def residualKernel [DecidableEq I]
    (X : I → K → ℝ) (Ginv : K → K → ℝ) : I → I → ℝ :=
  let Im : Matrix I I ℝ := 1
  let P : Matrix I I ℝ := fun i j => projectionKernel X Ginv i j
  Im - P

/-- The nuisance columns are linearly independent. -/
def HasFullColumnRank (X : I → K → ℝ) : Prop :=
  let Xm : Matrix I K ℝ := fun i k => X i k
  ∀ c : K → ℝ, Xm *ᵥ c = 0 → c = 0

/-- `Ginv` is both a left and a right inverse of the nuisance Gram matrix. -/
def IsTwoSidedGramInverse [DecidableEq K]
    (X : I → K → ℝ) (Ginv : K → K → ℝ) : Prop :=
  let G : Matrix K K ℝ := fun a b => nuisanceGram X a b
  let H : Matrix K K ℝ := fun a b => Ginv a b
  H * G = 1 ∧ G * H = 1

/--
`M` is the residual maker for nuisance columns `X`: it is a symmetric
idempotent kernel, kills every nuisance column, and fixes every vector
orthogonal to those columns.
-/
structure IsResidualMakerFor (M : I → I → ℝ) (X : I → K → ℝ) : Prop where
  symmetric : ∀ i j : I, M i j = M j i
  idempotent : ∀ i j : I, kernelMul M M i j = M i j
  annihilates : ∀ a : K, kernelApply M (fun i => X i a) = 0
  fixes_orthogonal : ∀ v : I → ℝ, (∀ a : K, dot (fun i => X i a) v = 0) →
    kernelApply M v = v

/--
The concrete kernel `I - X (X'X)⁻¹ X'` is a residual maker for a full-rank
nuisance basis when the supplied Gram inverse is genuinely two-sided.
-/
theorem residualKernel_isResidualMaker [DecidableEq I] [DecidableEq K]
    (X : I → K → ℝ) (Ginv : K → K → ℝ)
    (hFull : HasFullColumnRank X)
    (hInv : IsTwoSidedGramInverse X Ginv) :
    IsResidualMakerFor (residualKernel X Ginv) X := by
  let Xm : Matrix I K ℝ := fun i k => X i k
  let G : Matrix K K ℝ := fun a b => nuisanceGram X a b
  let H : Matrix K K ℝ := fun a b => Ginv a b
  let P : Matrix I I ℝ := Xm * (H * Xm.transpose)
  let M : Matrix I I ℝ := 1 - P
  have hM_eq : (residualKernel X Ginv : Matrix I I ℝ) = M := by rfl
  change H * G = 1 ∧ G * H = 1 at hInv
  rcases hInv with ⟨hLeft, hRight⟩
  have hGramSym : Matrix.transpose G = G := by
    simp [G, nuisanceGram, Matrix.transpose_mul]
  have hTransposeLeft : Matrix.transpose H * G = 1 := by
    calc
      Matrix.transpose H * G = Matrix.transpose (G * H) := by
        rw [Matrix.transpose_mul, hGramSym]
      _ = 1 := by rw [hRight, Matrix.transpose_one]
  have hHsym : Matrix.transpose H = H := by
    calc
      Matrix.transpose H = Matrix.transpose H * 1 := by simp
      _ = Matrix.transpose H * (G * H) := by rw [hRight]
      _ = (Matrix.transpose H * G) * H := by rw [Matrix.mul_assoc]
      _ = 1 * H := by rw [hTransposeLeft]
      _ = H := by simp
  have hPTranspose : Matrix.transpose P = P := by
    change Matrix.transpose (Xm * (H * Xm.transpose)) = Xm * (H * Xm.transpose)
    calc
      Matrix.transpose (Xm * (H * Xm.transpose)) =
          Matrix.transpose (H * Xm.transpose) * Matrix.transpose Xm := by
        rw [Matrix.transpose_mul]
      _ = Matrix.transpose (Matrix.transpose Xm) * Matrix.transpose H *
          Matrix.transpose Xm := by rw [Matrix.transpose_mul]
      _ = Xm * H * Matrix.transpose Xm := by
        rw [Matrix.transpose_transpose, hHsym]
      _ = Xm * (H * Matrix.transpose Xm) := by rw [Matrix.mul_assoc]
  have hG_eq : G = Xm.transpose * Xm := by rfl
  have hPIdem : P * P = P := by
    calc
      P * P = Xm * (H * (Xm.transpose * (Xm * (H * Xm.transpose)))) := by
        simp [P, Matrix.mul_assoc]
      _ = Xm * (H * ((Xm.transpose * Xm) * (H * Xm.transpose))) := by
        rw [Matrix.mul_assoc Xm.transpose Xm (H * Xm.transpose)]
      _ = Xm * ((H * (Xm.transpose * Xm)) * (H * Xm.transpose)) := by
        rw [Matrix.mul_assoc H (Xm.transpose * Xm) (H * Xm.transpose)]
      _ = Xm * ((H * G) * (H * Xm.transpose)) := by rw [hG_eq]
      _ = Xm * (H * Xm.transpose) := by rw [hLeft, Matrix.one_mul]
      _ = P := by rfl
  have hMTranspose : Matrix.transpose M = M := by
    simp [M, hPTranspose]
  have hMIdem : M * M = M := by
    calc
      M * M = (1 - P) * (1 - P) := by rfl
      _ = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hPIdem]; abel
      _ = M := by rfl
  have hPX : P * Xm = Xm := by
    calc
      P * Xm = Xm * (H * (Xm.transpose * Xm)) := by
        simp [P, Matrix.mul_assoc]
      _ = Xm * (H * G) := by rw [hG_eq]
      _ = Xm := by rw [hLeft, Matrix.mul_one]
  refine {
    symmetric := ?_
    idempotent := ?_
    annihilates := ?_
    fixes_orthogonal := ?_
  }
  · intro i j
    rw [hM_eq]
    simpa [Matrix.transpose_apply] using congrFun (congrFun hMTranspose j) i
  · intro i j
    have hij := congrFun (congrFun hMIdem i) j
    simpa [kernelMul, hM_eq] using hij
  · intro a
    rw [hM_eq]
    change (1 - P) *ᵥ (fun i => X i a) = 0
    have hPcol : P *ᵥ (fun i => X i a) = (fun i => X i a) := by
      funext i
      change (P * Xm) i a = Xm i a
      exact congrFun (congrFun hPX i) a
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPcol, sub_self]
  · intro v hv
    have hXTv : Xm.transpose *ᵥ v = 0 := by
      funext a
      change (∑ i : I, X i a * v i) = 0
      exact hv a
    have hPv : P *ᵥ v = 0 := by
      calc
        P *ᵥ v = Xm *ᵥ (H *ᵥ (Xm.transpose *ᵥ v)) := by
          simp [P, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hXTv]; simp
    rw [hM_eq]
    change (1 - P) *ᵥ v = v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPv, sub_zero]

end FiniteLinearAlgebra

section JustIdentifiedIV

variable {I K : Type _} [Fintype I] [Fintype K]

/-- Residualize a finite vector by applying a residual-maker kernel. -/
def residualize (M : I → I → ℝ) (x : I → ℝ) : I → ℝ :=
  kernelApply M x

/-- Linear combination of the included nuisance columns. -/
def nuisanceFit (X : I → K → ℝ) (gamma : K → ℝ) (i : I) : ℝ :=
  ∑ a : K, X i a * gamma a

/--
The nuisance coefficient obtained by applying the supplied Gram inverse to
`X'v`.
-/
def nuisanceCoefficient
    (X : I → K → ℝ) (Ginv : K → K → ℝ) (v : I → ℝ) (a : K) : ℝ :=
  ∑ b : K, Ginv a b * dot (fun i => X i b) v

/-- Structural residual for a candidate coefficient and included nuisances. -/
def fullIVResidual
    (X : I → K → ℝ) (d y : I → ℝ) (beta : ℝ) (gamma : K → ℝ) (i : I) : ℝ :=
  y i - beta * d i - nuisanceFit X gamma i

/--
The complete just-identified IV moment system: every included nuisance column
and the excluded instrument are orthogonal to the structural residual.
-/
def FullIVMomentSystem
    (X : I → K → ℝ) (z d y : I → ℝ) (beta : ℝ) (gamma : K → ℝ) : Prop :=
  (∀ a : K, dot (fun i => X i a) (fullIVResidual X d y beta gamma) = 0) ∧
    dot z (fullIVResidual X d y beta gamma) = 0

/-- Residualized just-identified IV ratio `(z'y)/(z'd)`. -/
def justIDBetaHat (z d y : I → ℝ) : ℝ :=
  dot z y / dot z d

/-- The finite dot product is symmetric. -/
theorem dot_comm (x y : I → ℝ) : dot x y = dot y x := by
  classical
  unfold dot
  apply Finset.sum_congr rfl
  intro i _hi
  ring

/-- A symmetric kernel can be moved between the two arguments of `dot`. -/
theorem dot_kernelApply_left
    (M : I → I → ℝ) (x y : I → ℝ)
    (hSym : ∀ i j : I, M i j = M j i) :
    dot (kernelApply M x) y = dot x (kernelApply M y) := by
  classical
  unfold dot kernelApply
  calc
    (∑ i : I, (∑ j : I, M i j * x j) * y i) =
        ∑ i : I, ∑ j : I, M i j * x j * y i := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [Finset.sum_mul]
    _ = ∑ j : I, ∑ i : I, M i j * x j * y i := by rw [Finset.sum_comm]
    _ = ∑ j : I, ∑ i : I, x j * (M j i * y i) := by
          apply Finset.sum_congr rfl
          intro j _hj
          apply Finset.sum_congr rfl
          intro i _hi
          rw [hSym i j]
          ring
    _ = ∑ j : I, x j * ∑ i : I, M j i * y i := by
          apply Finset.sum_congr rfl
          intro j _hj
          rw [Finset.mul_sum]

/-- Kernel application preserves vector subtraction. -/
theorem kernelApply_sub (M : I → I → ℝ) (x y : I → ℝ) :
    kernelApply M (fun i => x i - y i) =
      fun i => kernelApply M x i - kernelApply M y i := by
  classical
  funext i
  change (∑ j : I, M i j * (x j - y j)) =
    (∑ j : I, M i j * x j) - ∑ j : I, M i j * y j
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _hj
  ring

/-- Kernel application commutes with scalar multiplication. -/
theorem kernelApply_smul (M : I → I → ℝ) (c : ℝ) (x : I → ℝ) :
    kernelApply M (fun i => c * x i) = fun i => c * kernelApply M x i := by
  classical
  funext i
  change (∑ j : I, M i j * (c * x j)) = c * ∑ j : I, M i j * x j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  ring

/-- Applying an idempotent residual maker twice has no further effect. -/
theorem residualize_idempotent
    (M : I → I → ℝ) (X : I → K → ℝ) (hM : IsResidualMakerFor M X)
    (v : I → ℝ) :
    residualize M (residualize M v) = residualize M v := by
  classical
  funext i
  unfold residualize kernelApply
  calc
    (∑ j : I, M i j * ∑ k : I, M j k * v k) =
        ∑ k : I, (∑ j : I, M i j * M j k) * v k := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _hk
          apply Finset.sum_congr rfl
          intro j _hj
          ring
    _ = ∑ k : I, M i k * v k := by
          apply Finset.sum_congr rfl
          intro k _hk
          rw [show (∑ j : I, M i j * M j k) = M i k by
            exact hM.idempotent i k]

/-- Residualization distributes over vector subtraction. -/
theorem residualize_sub (M : I → I → ℝ) (x y : I → ℝ) :
    residualize M (fun i => x i - y i) =
      fun i => residualize M x i - residualize M y i := by
  simpa [residualize] using kernelApply_sub M x y

/-- Residualization commutes with multiplication by a real scalar. -/
theorem residualize_smul (M : I → I → ℝ) (c : ℝ) (x : I → ℝ) :
    residualize M (fun i => c * x i) =
      fun i => c * residualize M x i := by
  simpa [residualize] using kernelApply_smul M c x

/-- A residual maker annihilates every fitted nuisance linear combination. -/
theorem residualize_nuisanceFit_eq_zero
    (M : I → I → ℝ) (X : I → K → ℝ) (hM : IsResidualMakerFor M X)
    (gamma : K → ℝ) :
    residualize M (nuisanceFit X gamma) = 0 := by
  let Mm : Matrix I I ℝ := fun i j => M i j
  let Xm : Matrix I K ℝ := fun i a => X i a
  have hMX : Mm * Xm = 0 := by
    ext i a
    change kernelApply M (fun j => X j a) i = 0
    rw [hM.annihilates a]
    rfl
  change Mm *ᵥ (Xm *ᵥ gamma) = 0
  rw [Matrix.mulVec_mulVec, hMX]
  simp

/-- Residualizing `y - beta*d` residualizes its two components. -/
theorem residualize_candidateResidual
    (M : I → I → ℝ) (y d : I → ℝ) (beta : ℝ) :
    residualize M (fun i => y i - beta * d i) =
      fun i => residualize M y i - beta * residualize M d i := by
  rw [residualize_sub M y (fun i => beta * d i)]
  rw [residualize_smul M beta d]

/--
The concrete residualization equals subtracting the fitted nuisance component
formed with the supplied Gram inverse.
-/
theorem residualize_eq_sub_nuisanceFit [DecidableEq I] [DecidableEq K]
    (X : I → K → ℝ) (Ginv : K → K → ℝ) (v : I → ℝ) :
    residualize (residualKernel X Ginv) v =
      fun i => v i - nuisanceFit X (nuisanceCoefficient X Ginv v) i := by
  let Xm : Matrix I K ℝ := fun i k => X i k
  let H : Matrix K K ℝ := fun a b => Ginv a b
  let P : Matrix I I ℝ := Xm * (H * Xm.transpose)
  change (1 - P) *ᵥ v = fun i => v i - nuisanceFit X (nuisanceCoefficient X Ginv v) i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  congr 1
  change P *ᵥ v = fun i => nuisanceFit X (nuisanceCoefficient X Ginv v) i
  calc
    P *ᵥ v = Xm *ᵥ (H *ᵥ (Xm.transpose *ᵥ v)) := by
      simp [P, ← Matrix.mulVec_mulVec]
    _ = fun i => nuisanceFit X (nuisanceCoefficient X Ginv v) i := by
      rfl

/--
Exact just-ID score identity. The instrument-treatment denominator is required
to be nonzero; no division-by-zero convention is used.
-/
theorem justIDBetaHat_sub
    (z d y : I → ℝ) (beta : ℝ) (hDen : dot z d ≠ 0) :
    justIDBetaHat z d y - beta =
      dot z (fun i => y i - beta * d i) / dot z d := by
  classical
  unfold justIDBetaHat
  have hScore :
      dot z (fun i => y i - beta * d i) =
        dot z y - beta * dot z d := by
    unfold dot
    calc
      (∑ i : I, z i * (y i - beta * d i)) =
          ∑ i : I, (z i * y i - beta * (z i * d i)) := by
            apply Finset.sum_congr rfl
            intro i _hi
            ring
      _ = (∑ i : I, z i * y i) - ∑ i : I, beta * (z i * d i) := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ i : I, z i * y i) - beta * (∑ i : I, z i * d i) := by
            rw [Finset.mul_sum]
  rw [hScore]
  field_simp [hDen]

/--
The excluded-instrument score is zero exactly when the coefficient equals the
just-ID ratio, provided its denominator is nonzero.
-/
theorem score_eq_zero_iff_eq_justIDBetaHat
    (z d y : I → ℝ) (beta : ℝ) (hDen : dot z d ≠ 0) :
    dot z (fun i => y i - beta * d i) = 0 ↔
      beta = justIDBetaHat z d y := by
  constructor
  · intro hScore
    have h := justIDBetaHat_sub z d y beta hDen
    rw [hScore, zero_div] at h
    linarith
  · intro hBeta
    subst beta
    have h := justIDBetaHat_sub z d y (justIDBetaHat z d y) hDen
    have hz : justIDBetaHat z d y - justIDBetaHat z d y = 0 := sub_self _
    rw [hz] at h
    exact (div_eq_zero_iff).mp h.symm |>.resolve_right hDen

/--
FWL equivalence: a coefficient can be completed with included-nuisance
coefficients to solve the full IV moment system exactly when it equals the
residualized just-ID ratio. All relevance requirements are explicit.
-/
theorem fullIVMomentSystem_iff_justIDBetaHat [DecidableEq I] [DecidableEq K]
    (X : I → K → ℝ) (Ginv : K → K → ℝ)
    (z d y : I → ℝ) (beta : ℝ)
    (hFull : HasFullColumnRank X)
    (hInv : IsTwoSidedGramInverse X Ginv)
    (hDen :
      dot (residualize (residualKernel X Ginv) z)
        (residualize (residualKernel X Ginv) d) ≠ 0) :
    (∃ gamma : K → ℝ, FullIVMomentSystem X z d y beta gamma) ↔
      beta = justIDBetaHat
        (residualize (residualKernel X Ginv) z)
        (residualize (residualKernel X Ginv) d)
        (residualize (residualKernel X Ginv) y) := by
  let M : I → I → ℝ := residualKernel X Ginv
  let rz : I → ℝ := residualize M z
  let rd : I → ℝ := residualize M d
  let ry : I → ℝ := residualize M y
  let v : I → ℝ := fun i => y i - beta * d i
  have hM : IsResidualMakerFor M X :=
    residualKernel_isResidualMaker X Ginv hFull hInv
  have hCandidate : residualize M v = fun i => ry i - beta * rd i := by
    exact residualize_candidateResidual M y d beta
  have hProjectDot (a b : I → ℝ) :
      dot (residualize M a) (residualize M b) = dot a (residualize M b) := by
    calc
      dot (residualize M a) (residualize M b) =
          dot a (residualize M (residualize M b)) := by
            exact dot_kernelApply_left M a (residualize M b) hM.symmetric
      _ = dot a (residualize M b) := by
            rw [residualize_idempotent M X hM b]
  constructor
  · rintro ⟨gamma, hNuisance, hExcluded⟩
    let r : I → ℝ := fullIVResidual X d y beta gamma
    have hrFixed : residualize M r = r := hM.fixes_orthogonal r hNuisance
    have hrEq : r = residualize M v := by
      calc
        r = residualize M r := hrFixed.symm
        _ = residualize M (fun i => v i - nuisanceFit X gamma i) := by rfl
        _ = fun i => residualize M v i - residualize M (nuisanceFit X gamma) i := by
              rw [residualize_sub]
        _ = residualize M v := by
              rw [residualize_nuisanceFit_eq_zero M X hM gamma]
              simp
    have hScore : dot rz (fun i => ry i - beta * rd i) = 0 := by
      rw [← hCandidate, ← hrEq]
      calc
        dot rz r = dot z (residualize M r) := by
          exact dot_kernelApply_left M z r hM.symmetric
        _ = dot z r := by rw [hrFixed]
        _ = 0 := hExcluded
    exact (score_eq_zero_iff_eq_justIDBetaHat rz rd ry beta hDen).mp hScore
  · intro hBeta
    let gamma : K → ℝ := nuisanceCoefficient X Ginv v
    have hrEq : fullIVResidual X d y beta gamma = residualize M v := by
      rw [residualize_eq_sub_nuisanceFit X Ginv v]
      rfl
    have hScore : dot rz (fun i => ry i - beta * rd i) = 0 :=
      (score_eq_zero_iff_eq_justIDBetaHat rz rd ry beta hDen).mpr hBeta
    refine ⟨gamma, ?_⟩
    unfold FullIVMomentSystem
    rw [hrEq]
    constructor
    · intro a
      calc
        dot (fun i => X i a) (residualize M v) =
            dot (residualize M (fun i => X i a)) v := by
              exact (dot_kernelApply_left M (fun i => X i a) v hM.symmetric).symm
        _ = 0 := by
              change dot (kernelApply M (fun i => X i a)) v = 0
              rw [hM.annihilates a]
              simp [dot]
    · rw [← hProjectDot z v, hCandidate]
      exact hScore

/-- A scalar instrument represented with the singleton instrument index. -/
def unitInstrument (z : I → ℝ) (i : I) (_ : Unit) : ℝ :=
  z i

/-- A scalar singleton-index weight matrix. -/
def unitWeight (w : ℝ) (_ _ : Unit) : ℝ :=
  w

/--
The existing generic 2SLS estimator reduces to the just-ID ratio for a
singleton instrument index when both the scalar weight and first-stage moment
are nonzero.
-/
theorem twoSLS_unit_eq_justIDBetaHat
    (z d y : I → ℝ) (w : ℝ)
    (hw : w ≠ 0) (hFirstStage : dot z d ≠ 0) :
    InstrumentalVariables.betaHat (unitInstrument z) (unitWeight w) d y =
      justIDBetaHat z d y := by
  classical
  unfold InstrumentalVariables.betaHat InstrumentalVariables.denom
    InstrumentalVariables.projectedTreatment
    InstrumentalVariables.instrumentLinearCombination
    InstrumentalVariables.instrumentMoment VectorTreatment.matVec
    unitInstrument unitWeight justIDBetaHat dot
  simp only [Fintype.sum_unique]
  have hNum :
      (∑ x : I, z x * (w * ∑ i : I, z i * d i) * y x) =
        (w * ∑ x : I, z x * d x) * (∑ x : I, z x * y x) := by
    calc
      (∑ x : I, z x * (w * ∑ i : I, z i * d i) * y x) =
          ∑ x : I, (w * ∑ i : I, z i * d i) * (z x * y x) := by
            apply Finset.sum_congr rfl
            intro i _hi
            ring
      _ = (w * ∑ x : I, z x * d x) * (∑ x : I, z x * y x) := by
            simpa using
              (Finset.mul_sum (Finset.univ : Finset I)
                (fun x : I => z x * y x) (w * ∑ x : I, z x * d x)).symm
  have hDenom :
      (∑ x : I, z x * (w * ∑ i : I, z i * d i) * d x) =
        (w * ∑ x : I, z x * d x) * (∑ x : I, z x * d x) := by
    calc
      (∑ x : I, z x * (w * ∑ i : I, z i * d i) * d x) =
          ∑ x : I, (w * ∑ i : I, z i * d i) * (z x * d x) := by
            apply Finset.sum_congr rfl
            intro i _hi
            ring
      _ = (w * ∑ x : I, z x * d x) * (∑ x : I, z x * d x) := by
            simpa using
              (Finset.mul_sum (Finset.univ : Finset I)
                (fun x : I => z x * d x) (w * ∑ x : I, z x * d x)).symm
  rw [hNum, hDenom]
  unfold dot at hFirstStage
  field_simp [hw, hFirstStage]

end JustIdentifiedIV

section ResidualizedExposure

variable {I Area Time : Type _}
variable [Fintype I] [Fintype Area] [Fintype Time]

/-- Exposure array after applying the observation-space residual maker. -/
def residualizedExposure
    (M : I → I → ℝ) (L : I → Area → Time → ℝ)
    (i : I) (b : Area) (t : Time) : ℝ :=
  ∑ j : I, M i j * L j b t

/-- Instrument constructed by aggregating exposure-weighted area-time shocks. -/
def exposureInstrument
    (L : I → Area → Time → ℝ) (epsilon : Area → Time → ℝ) (i : I) : ℝ :=
  ∑ b : Area, ∑ t : Time, L i b t * epsilon b t

/--
Residualizing the constructed instrument equals constructing the instrument
from the residualized exposure array.
-/
theorem residualize_exposureInstrument
    (M : I → I → ℝ) (L : I → Area → Time → ℝ)
    (epsilon : Area → Time → ℝ) :
    residualize M (exposureInstrument L epsilon) =
      exposureInstrument (residualizedExposure M L) epsilon := by
  classical
  ext i
  unfold residualize kernelApply exposureInstrument residualizedExposure
  calc
    (∑ j : I, M i j * (∑ b : Area, ∑ t : Time, L j b t * epsilon b t)) =
        ∑ j : I, ∑ b : Area, ∑ t : Time, M i j * (L j b t * epsilon b t) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Finset.mul_sum]
    _ = ∑ j : I, ∑ b : Area, ∑ t : Time, (M i j * L j b t) * epsilon b t := by
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    _ = ∑ b : Area, ∑ j : I, ∑ t : Time,
          (M i j * L j b t) * epsilon b t := by
      rw [Finset.sum_comm]
    _ = ∑ b : Area, ∑ t : Time, ∑ j : I,
          (M i j * L j b t) * epsilon b t := by
      apply Finset.sum_congr rfl
      intro b _hb
      rw [Finset.sum_comm]
    _ = ∑ b : Area, ∑ t : Time, (∑ j : I, M i j * L j b t) * epsilon b t := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]

end ResidualizedExposure

end ContinuousCCV.PanelIV

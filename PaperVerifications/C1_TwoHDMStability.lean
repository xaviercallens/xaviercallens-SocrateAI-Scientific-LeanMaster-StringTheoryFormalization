/-!
# C1 (`arXiv:2603.08139v2`): Exact Rational 2HDM Future-Lightcone Gram Map, Tangential Curvature & Counterexamples

**Paper:** Joseph Tooby-Smith, *Formalizing the stability of the two Higgs doublet model
potential into Lean: identifying an error in the literature*, `arXiv:2603.08139v2` (Apr 2026).
**Full Real-Analytic Companion (`Mathlib` + `nanoda_bin` replayed):**
`SocrateAI-Scientific-Agora-LeanMaster` (`DualScaleStream2/FrontierDS/TwoHDMStabilityBridge.lean`,
PR #37, AMCP receipt `amcp-0a487e396f114a5b`), which proves the full real equivalence
`PotentialIsStable P ↔ ThreeQuantifierStable ...` over `ℂ² × ℂ²` and `B³ ⊂ ℝ³`.

## Scope (Mathlib-Free Lean 4.33.1 Core)
Provides a standalone, zero-`Mathlib` verification of the exact algebraic core of Cycle C1:
1. Exact complex-doublet Gram-vector future-lightcone identity over ALL rational doublets
   `H ∈ (ℚ²)² × (ℚ²)²`: `K₀² - ‖K⃗‖² = 4 |det(Φ₁, Φ₂)|² ≥ 0` (exact Lagrange/Cauchy–Schwarz
   determinant identity), with boundary sphere `S²` (`‖K⃗‖² = K₀²`) characterizing proportional
   doublets `Φ₁ ∥ Φ₂`.
2. Exact projected tangent-plane curvature operator `T(k) = P_k E P_k - (1/2)(∇J₄(k)·k) P_k`:
   `T(k) k = 0`, `uᵀ T(k) u = Q_tan(k; u)` for all `u ⊥ k`, and the exact 2D Cayley–Hamilton
   degenerate-tangent identity `T(k)² - tr(T(k)) T(k) + Δ₂(T(k)) P_k = 0` for all symmetric `E`
   and all unit vectors `k ∈ S²`.
3. Direct quantitative consequence: whenever `Δ₂(T(k)) = 0`, `tr(T(k)) > 0`, and
   `T(k)(P_k ξ) = tr(T(k)) • (P_k ξ)`, every tangent vector `u ⊥ k` obeys
   `tr(T(k)) · (ξ·u)² ≤ ‖P_k ξ‖² · Q_tan(k; u)` (preventing unbounded boundary escape).
4. Exact replay of Tooby-Smith's counterexample (`J₂ = k₂, J₄ = (1 - k₁)²`, `∇J₄(e₁) = 0`)
   AND our new nonzero-gradient indefinite-quartic counterexample (`α = 2, λ₄ = -2`,
   `J₂ = k₂, J₄ = 2(1 - k₁) - k₂²`), plus compiled positive stability controls (`c = 1/4`,
   `Δ₂(T) = 1/2 > 0`).

## Caveats (Rule 6)
Compactness arguments on `B³ ⊂ ℝ³` (Weierstrass extreme-value theorem, `∃ c` elimination
on `ℝ`) require `Mathlib` topology and are formalized in `SocrateAI-Scientific-Agora-LeanMaster`
PR #37. This file certifies the exact algebraic core and counterexample witnesses with zero
`Mathlib` dependency.
-/

namespace SocrateAI.PaperVerifications.C1

/-- Explicit 3-vector over `ℚ`. -/
structure Vec3 where
  x0 : Rat
  x1 : Rat
  x2 : Rat
  deriving Repr, DecidableEq

/-- Explicit `3 × 3` matrix over `ℚ`. -/
structure Mat3 where
  m00 : Rat
  m01 : Rat
  m02 : Rat
  m10 : Rat
  m11 : Rat
  m12 : Rat
  m20 : Rat
  m21 : Rat
  m22 : Rat
  deriving Repr, DecidableEq

/-- Symmetry predicate for `Mat3`. -/
def Mat3.IsSymm (A : Mat3) : Prop :=
  A.m01 = A.m10 ∧ A.m02 = A.m20 ∧ A.m12 = A.m21

/-- Euclidean dot product on `Vec3`. -/
def vdot (u v : Vec3) : Rat :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2

/-- Squared Euclidean norm on `Vec3`. -/
def vnormSq (u : Vec3) : Rat :=
  vdot u u

/-- Scalar-vector product. -/
def vsmul (s : Rat) (u : Vec3) : Vec3 :=
  ⟨s * u.x0, s * u.x1, s * u.x2⟩

/-- Vector subtraction. -/
def vsub (u v : Vec3) : Vec3 :=
  ⟨u.x0 - v.x0, u.x1 - v.x1, u.x2 - v.x2⟩

/-- Matrix-vector product. -/
def mvec (A : Mat3) (u : Vec3) : Vec3 :=
  ⟨A.m00 * u.x0 + A.m01 * u.x1 + A.m02 * u.x2,
   A.m10 * u.x0 + A.m11 * u.x1 + A.m12 * u.x2,
   A.m20 * u.x0 + A.m21 * u.x1 + A.m22 * u.x2⟩

/-- Matrix-matrix product. -/
def mmul (A B : Mat3) : Mat3 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10 + A.m02 * B.m20,
   A.m00 * B.m01 + A.m01 * B.m11 + A.m02 * B.m21,
   A.m00 * B.m02 + A.m01 * B.m12 + A.m02 * B.m22,
   A.m10 * B.m00 + A.m11 * B.m10 + A.m12 * B.m20,
   A.m10 * B.m01 + A.m11 * B.m11 + A.m12 * B.m21,
   A.m10 * B.m02 + A.m11 * B.m12 + A.m12 * B.m22,
   A.m20 * B.m00 + A.m21 * B.m10 + A.m22 * B.m20,
   A.m20 * B.m01 + A.m21 * B.m11 + A.m22 * B.m21,
   A.m20 * B.m02 + A.m21 * B.m12 + A.m22 * B.m22⟩

/-- Matrix addition and scalar multiplication. -/
def madd (A B : Mat3) : Mat3 :=
  ⟨A.m00 + B.m00, A.m01 + B.m01, A.m02 + B.m02,
   A.m10 + B.m10, A.m11 + B.m11, A.m12 + B.m12,
   A.m20 + B.m20, A.m21 + B.m21, A.m22 + B.m22⟩

def msmul (s : Rat) (A : Mat3) : Mat3 :=
  ⟨s * A.m00, s * A.m01, s * A.m02,
   s * A.m10, s * A.m11, s * A.m12,
   s * A.m20, s * A.m21, s * A.m22⟩

/-- Matrix trace. -/
def mtrace (A : Mat3) : Rat :=
  A.m00 + A.m11 + A.m22

/-- Orthogonal projection `P_k v = v - (k·v) k` onto `k⊥`. -/
def projPerp (k v : Vec3) : Vec3 :=
  vsub v (vsmul (vdot k v) k)

/-- Orthogonal projection matrix `P_k = I₃ - k kᵀ`. -/
def projMat (k : Vec3) : Mat3 :=
  ⟨1 - k.x0 * k.x0, -k.x0 * k.x1, -k.x0 * k.x2,
   -k.x1 * k.x0, 1 - k.x1 * k.x1, -k.x1 * k.x2,
   -k.x2 * k.x0, -k.x2 * k.x1, 1 - k.x2 * k.x2⟩

/-- Pair of rational-component complex `SU(2)` Higgs doublets `(Φ₁, Φ₂) ∈ (ℚ + iℚ)² × (ℚ + iℚ)²`. -/
structure RatDoublet where
  a1 : Rat
  b1 : Rat
  c1 : Rat
  d1 : Rat
  a2 : Rat
  b2 : Rat
  c2 : Rat
  d2 : Rat
  deriving Repr, DecidableEq

/-- Squared norm `‖Φ₁‖²` and `‖Φ₂‖²`. -/
def normSq1 (H : RatDoublet) : Rat := H.a1 ^ 2 + H.b1 ^ 2 + H.c1 ^ 2 + H.d1 ^ 2
def normSq2 (H : RatDoublet) : Rat := H.a2 ^ 2 + H.b2 ^ 2 + H.c2 ^ 2 + H.d2 ^ 2

/-- Real and imaginary parts of `Φ₁† Φ₂`. -/
def innerRe (H : RatDoublet) : Rat := H.a1 * H.a2 + H.b1 * H.b2 + H.c1 * H.c2 + H.d1 * H.d2
def innerIm (H : RatDoublet) : Rat := H.a1 * H.b2 - H.b1 * H.a2 + H.c1 * H.d2 - H.d1 * H.c2

/-- Time-like Gram component `K₀ = ‖Φ₁‖² + ‖Φ₂‖²` (Eq. 2 of `arXiv:2603.08139v2`). -/
def gramK0 (H : RatDoublet) : Rat := normSq1 H + normSq2 H

/-- Spatial Gram 3-vector `K⃗ = (2 Re(Φ₁†Φ₂), 2 Im(Φ₁†Φ₂), ‖Φ₁‖² - ‖Φ₂‖²)`. -/
def gramKVec (H : RatDoublet) : Vec3 :=
  ⟨2 * innerRe H, 2 * innerIm H, normSq1 H - normSq2 H⟩

/-- Reduced mass function `J₂(k) = ξ₀ + ξ·k` (Eq. 11). -/
def J2 (ξ0 : Rat) (ξ k : Vec3) : Rat :=
  ξ0 + vdot ξ k

/-- Reduced quartic function `J₄(k) = η₀₀ + 2 η₀·k + kᵀ E k` (Eq. 12). -/
def J4 (η00 : Rat) (η0 : Vec3) (E : Mat3) (k : Vec3) : Rat :=
  η00 + 2 * vdot η0 k + vdot k (mvec E k)

/-- Gradient `∇J₄(k) = 2 (η₀ + E k)`. -/
def gradJ4 (η0 : Vec3) (E : Mat3) (k : Vec3) : Vec3 :=
  vsmul 2 ⟨η0.x0 + (mvec E k).x0, η0.x1 + (mvec E k).x1, η0.x2 + (mvec E k).x2⟩

/-- Tangential second-order curvature `Q_tan(k; u) = uᵀ E u - (1/2)(∇J₄(k)·k) ‖u‖²`. -/
def QTan (η0 : Vec3) (E : Mat3) (k u : Vec3) : Rat :=
  vdot u (mvec E u) - (1 / 2) * vdot (gradJ4 η0 E k) k * vnormSq u

/-- Projected tangential curvature operator `T(k) = P_k E P_k - (1/2)(∇J₄(k)·k) P_k`. -/
def tanOp (η0 : Vec3) (E : Mat3) (k : Vec3) : Mat3 :=
  let P := projMat k
  let α2 := -(1 / 2) * vdot (gradJ4 η0 E k) k
  madd (mmul (mmul P E) P) (msmul α2 P)

/-- Trace of `T(k)` (`λ₁ + λ₂` on `k⊥`). -/
def tanTrace (η0 : Vec3) (E : Mat3) (k : Vec3) : Rat :=
  mtrace (tanOp η0 E k)

/-- Second symmetric invariant `Δ₂(T(k)) = (1/2)((tr T)² - tr(T²))` (`λ₁ λ₂` on `k⊥`). -/
def tanDet2 (η0 : Vec3) (E : Mat3) (k : Vec3) : Rat :=
  let T := tanOp η0 E k
  (1 / 2) * (mtrace T ^ 2 - mtrace (mmul T T))

/-- Maniatis et al. (2006) Condition C over the rational unit ball `B³`. -/
def ConditionC_Rat (ξ0 : Rat) (ξ : Vec3) (η00 : Rat) (η0 : Vec3) (E : Mat3) : Prop :=
  ∀ k : Vec3, vnormSq k ≤ 1 →
    0 ≤ J4 η00 η0 E k ∧ (J4 η00 η0 E k = 0 → 0 ≤ J2 ξ0 ξ k)

/-- Pure-universal (`∀`-only) 2HDM stability predicate `ThreeQuantifierStable` (Cycle C1) over `ℚ`. -/
def ThreeQuantifierStable_Rat (ξ0 : Rat) (ξ : Vec3) (η00 : Rat) (η0 : Vec3) (E : Mat3) : Prop :=
  ∀ k : Vec3, vnormSq k ≤ 1 →
    0 ≤ J4 η00 η0 E k
    ∧ (J4 η00 η0 E k = 0 → 0 ≤ J2 ξ0 ξ k)
    ∧ (vnormSq k = 1 → J4 η00 η0 E k = 0 → J2 ξ0 ξ k = 0 →
        tanDet2 η0 E k = 0 →
        (tanTrace η0 E k = 0 → projPerp k ξ = ⟨0, 0, 0⟩)
        ∧ mvec (tanOp η0 E k) (projPerp k ξ) = vsmul (tanTrace η0 E k) (projPerp k ξ))

/-- Exact Lagrange/Cauchy–Schwarz determinant identity for ALL rational Higgs doublets:
    `K₀² - ‖K⃗‖² = 4 |det(Φ₁, Φ₂)|²`. -/
theorem gram_lightcone_determinant_identity (H : RatDoublet) :
    (gramK0 H) ^ 2 - vnormSq (gramKVec H)
      = 4 * ((H.a1 * H.c2 - H.b1 * H.d2 - H.c1 * H.a2 + H.d1 * H.b2) ^ 2
           + (H.a1 * H.d2 + H.b1 * H.c2 - H.c1 * H.b2 - H.d1 * H.a2) ^ 2) := by
  unfold gramK0 gramKVec vnormSq vdot normSq1 normSq2 innerRe innerIm
  grind

/-- Every rational Higgs doublet maps into the future lightcone `{K₀ ≥ 0, ‖K⃗‖² ≤ K₀²}`. -/
theorem gram_in_future_lightcone (H : RatDoublet) :
    0 ≤ gramK0 H ∧ vnormSq (gramKVec H) ≤ (gramK0 H) ^ 2 := by
  have sq_nn : ∀ r : Rat, 0 ≤ r ^ 2 := fun r => by
    have h : r ^ 2 = r * r := by grind
    rw [h]
    by_cases h0 : 0 ≤ r
    · exact Rat.mul_nonneg h0 h0
    · have h0' : 0 ≤ -r := by grind
      have hm := Rat.mul_nonneg h0' h0'
      grind
  constructor
  · unfold gramK0 normSq1 normSq2
    have h1 := sq_nn H.a1; have h2 := sq_nn H.b1; have h3 := sq_nn H.c1; have h4 := sq_nn H.d1
    have h5 := sq_nn H.a2; have h6 := sq_nn H.b2; have h7 := sq_nn H.c2; have h8 := sq_nn H.d2
    grind
  · have hid := gram_lightcone_determinant_identity H
    have hre := sq_nn (H.a1 * H.c2 - H.b1 * H.d2 - H.c1 * H.a2 + H.d1 * H.b2)
    have him := sq_nn (H.a1 * H.d2 + H.b1 * H.c2 - H.c1 * H.b2 - H.d1 * H.a2)
    grind

/-- For every unit vector `k ∈ S²`, the projected tangent operator annihilates `k`: `T(k) k = 0`. -/
theorem tanOp_annihilates_normal (η0 : Vec3) (E : Mat3) (k : Vec3) (hk : vnormSq k = 1) :
    mvec (tanOp η0 E k) k = ⟨0, 0, 0⟩ := by
  unfold tanOp projMat madd mmul msmul mvec at *
  unfold vnormSq vdot at hk
  congr 1 <;> grind

/-- For every unit vector `k ∈ S²` and tangent vector `u ⊥ k`, `uᵀ T(k) u = Q_tan(k; u)`. -/
theorem tanOp_quad_eq_QTan (η0 : Vec3) (E : Mat3) (k u : Vec3)
    (hk : vnormSq k = 1) (hu : vdot k u = 0) :
    vdot u (mvec (tanOp η0 E k) u) = QTan η0 E k u := by
  unfold tanOp QTan projMat madd mmul msmul mvec vnormSq vdot at *
  grind

/-- Exact 2D Cayley–Hamilton identity on the tangent plane `k⊥`:
    for ANY symmetric `E`, ANY `η₀`, ANY unit vector `k ∈ S²`, and ANY `u ⊥ k`,
    `T(k)(T(k) u) = tr(T(k)) • (T(k) u) - Δ₂(T(k)) • u`. -/
theorem tanOp_cayley_hamilton_on_tangent (η0 : Vec3) (E : Mat3) (k u : Vec3)
    (hE : E.IsSymm) (hk : vnormSq k = 1) (hu : vdot k u = 0) :
    mvec (tanOp η0 E k) (mvec (tanOp η0 E k) u)
      = vsub (vsmul (tanTrace η0 E k) (mvec (tanOp η0 E k) u))
             (vsmul (tanDet2 η0 E k) u) := by
  -- Abstract T := tanOp η0 E k, which is symmetric and annihilates k
  have hTsym : (tanOp η0 E k).IsSymm := by
    rcases hE with ⟨h01, h02, h12⟩
    unfold Mat3.IsSymm tanOp projMat madd mmul msmul
    refine ⟨by grind, by grind, by grind⟩
  have hTk : mvec (tanOp η0 E k) k = ⟨0, 0, 0⟩ := tanOp_annihilates_normal η0 E k hk
  -- General 3x3 symmetric Cayley-Hamilton on k⊥ (needs only T symmetric, T k = 0, k ≠ 0, k·u = 0)
  have hcoord0 : ∀ (t00 t01 t02 t11 t12 t22 k0 k1 k2 u0 u1 u2 : Rat),
      k0 ≠ 0 →
      t00 * k0 + t01 * k1 + t02 * k2 = 0 →
      t01 * k0 + t11 * k1 + t12 * k2 = 0 →
      t02 * k0 + t12 * k1 + t22 * k2 = 0 →
      k0 * u0 + k1 * u1 + k2 * u2 = 0 →
      let tu0 := t00 * u0 + t01 * u1 + t02 * u2
      let tu1 := t01 * u0 + t11 * u1 + t12 * u2
      let tu2 := t02 * u0 + t12 * u1 + t22 * u2
      let tr := t00 + t11 + t22
      let det2 := t00 * t11 + t00 * t22 + t11 * t22 - t01 ^ 2 - t02 ^ 2 - t12 ^ 2
      (t00 * tu0 + t01 * tu1 + t02 * tu2 = tr * tu0 - det2 * u0)
      ∧ (t01 * tu0 + t11 * tu1 + t12 * tu2 = tr * tu1 - det2 * u1)
      ∧ (t02 * tu0 + t12 * tu1 + t22 * tu2 = tr * tu2 - det2 * u2) := by
    intro t00 t01 t02 t11 t12 t22 k0 k1 k2 u0 u1 u2 hk0 h0 h1 h2 hku
    let p : Rat := k0⁻¹
    have hp : k0 * p = 1 := by dsimp [p]; grind
    have ht01 : t01 = -p * (t11 * k1 + t12 * k2) := by grind
    have ht02 : t02 = -p * (t12 * k1 + t22 * k2) := by grind
    have ht00 : t00 = p * p * (t11 * k1 ^ 2 + 2 * t12 * k1 * k2 + t22 * k2 ^ 2) := by grind
    have hu0 : u0 = -p * (k1 * u1 + k2 * u2) := by grind
    subst ht00 ht01 ht02 hu0
    refine ⟨by grind, by grind, by grind⟩
  have hgen : ∀ (T : Mat3), T.IsSymm → mvec T k = ⟨0, 0, 0⟩ →
      mvec T (mvec T u)
        = vsub (vsmul (mtrace T) (mvec T u))
               (vsmul ((1 / 2) * (mtrace T ^ 2 - mtrace (mmul T T))) u) := by
    intro T hTs hT0
    rcases hTs with ⟨hs01, hs02, hs12⟩
    have hT0x : T.m00 * k.x0 + T.m01 * k.x1 + T.m02 * k.x2 = 0 := congrArg Vec3.x0 hT0
    have hT0y : T.m10 * k.x0 + T.m11 * k.x1 + T.m12 * k.x2 = 0 := congrArg Vec3.x1 hT0
    have hT0z : T.m20 * k.x0 + T.m21 * k.x1 + T.m22 * k.x2 = 0 := congrArg Vec3.x2 hT0
    have hdet_eq : (1 / 2) * (mtrace T ^ 2 - mtrace (mmul T T))
        = T.m00 * T.m11 + T.m00 * T.m22 + T.m11 * T.m22 - T.m01 ^ 2 - T.m02 ^ 2 - T.m12 ^ 2 := by
      unfold mtrace mmul; grind
    unfold vnormSq vdot at hk
    unfold vdot at hu
    have hk_nz : k.x0 ≠ 0 ∨ k.x1 ≠ 0 ∨ k.x2 ≠ 0 := by
      by_cases h0 : k.x0 = 0
      · by_cases h1 : k.x1 = 0
        · right; right; grind
        · right; left; exact h1
      · left; exact h0
    rw [hdet_eq]
    unfold mvec vsub vsmul mtrace
    rcases hk_nz with hk0 | hk1 | hk2
    · have hc := hcoord0 T.m00 T.m01 T.m02 T.m11 T.m12 T.m22 k.x0 k.x1 k.x2 u.x0 u.x1 u.x2
        hk0 hT0x (by rw [hs01]; exact hT0y) (by rw [hs02, hs12]; exact hT0z) hu
      rcases hc with ⟨hc0, hc1, hc2⟩
      rw [← hs01, ← hs02, ← hs12]
      congr 1
    · have hc := hcoord0 T.m11 T.m01 T.m12 T.m00 T.m02 T.m22 k.x1 k.x0 k.x2 u.x1 u.x0 u.x2
        hk1 (by rw [hs01]; clear hT0x hT0z hk hu hTsym hTk hdet_eq hcoord0; grind)
            (by clear hT0y hT0z hk hu hTsym hTk hdet_eq hcoord0; grind)
            (by rw [hs02, hs12]; clear hT0x hT0y hk hu hTsym hTk hdet_eq hcoord0; grind)
            (by clear hT0x hT0y hT0z hk hTsym hTk hdet_eq hcoord0; grind)
      rcases hc with ⟨hc0, hc1, hc2⟩
      rw [← hs01, ← hs02, ← hs12]
      congr 1
      · clear hT0x hT0y hT0z hk hu hTsym hTk hdet_eq hcoord0 hc0 hc2
        grind
      · clear hT0x hT0y hT0z hk hu hTsym hTk hdet_eq hcoord0 hc1 hc2
        grind
      · clear hT0x hT0y hT0z hk hu hTsym hTk hdet_eq hcoord0 hc0 hc1
        grind
    · have hc := hcoord0 T.m22 T.m02 T.m12 T.m00 T.m01 T.m11 k.x2 k.x0 k.x1 u.x2 u.x0 u.x1
        hk2 (by rw [hs02, hs12]; clear hT0x hT0y hk hu hTsym hTk hdet_eq hcoord0; grind)
            (by clear hT0y hT0z hk hu hTsym hTk hdet_eq hcoord0; grind)
            (by rw [hs01]; clear hT0x hT0z hk hu hTsym hTk hdet_eq hcoord0; grind)
            (by clear hT0x hT0y hT0z hk hTsym hTk hdet_eq hcoord0; grind)
      rcases hc with ⟨hc0, hc1, hc2⟩
      rw [← hs01, ← hs02, ← hs12]
      congr 1
      · clear hT0x hT0y hT0z hk hu hTsym hTk hdet_eq hcoord0 hc0 hc2
        grind
      · clear hT0x hT0y hT0z hk hu hTsym hTk hdet_eq hcoord0 hc0 hc1
        grind
      · clear hT0x hT0y hT0z hk hu hTsym hTk hdet_eq hcoord0 hc1 hc2
        grind
  unfold tanTrace tanDet2
  exact hgen (tanOp η0 E k) hTsym hTk

/-- Quantitative degenerate-tangent stability bound (Cycle C1 core mechanism):
    whenever `Δ₂(T(k)) = 0`, `tr(T(k)) > 0`, and `T(k)(P_k ξ) = tr(T(k)) • (P_k ξ)`,
    every tangent vector `u ⊥ k` satisfies `tr(T(k)) · (ξ·u)² ≤ ‖P_k ξ‖² · Q_tan(k; u)`
    (ruling out unbounded directional escape along any zero-curvature tangent direction). -/
theorem degenerate_tangent_cauchy_bound (η0 ξ : Vec3) (E : Mat3) (k u : Vec3)
    (hE : E.IsSymm) (hk : vnormSq k = 1) (hu : vdot k u = 0)
    (hdet : tanDet2 η0 E k = 0)
    (htr : 0 < tanTrace η0 E k)
    (heig : mvec (tanOp η0 E k) (projPerp k ξ) = vsmul (tanTrace η0 E k) (projPerp k ξ)) :
    tanTrace η0 E k * (vdot ξ u) ^ 2 ≤ vnormSq (projPerp k ξ) * QTan η0 E k u := by
  let T := tanOp η0 E k
  let p := projPerp k ξ
  let w := mvec T u
  have hTsym : T.IsSymm := by
    rcases hE with ⟨h01, h02, h12⟩
    unfold T Mat3.IsSymm tanOp projMat madd mmul msmul
    refine ⟨by grind, by grind, by grind⟩
  have hch := tanOp_cayley_hamilton_on_tangent η0 E k u hE hk hu
  rw [hdet] at hch
  -- Step 1: ‖T u‖² = uᵀ T² u = (tr T) · Q_tan(k; u)
  have hw_norm : vnormSq w = tanTrace η0 E k * QTan η0 E k u := by
    have hq := tanOp_quad_eq_QTan η0 E k u hk hu
    have h1 : vnormSq w = vdot u (mvec T w) := by
      rcases hTsym with ⟨hs01, hs02, hs12⟩
      unfold w vnormSq vdot mvec
      grind
    rw [h1]
    change vdot u (mvec (tanOp η0 E k) (mvec (tanOp η0 E k) u)) = tanTrace η0 E k * QTan η0 E k u
    rw [hch]
    unfold vsub vsmul vdot at *
    grind
  -- Step 2: p · (T u) = (T p) · u = (tr T) (p · u) = (tr T) (ξ · u)
  have hdot : vdot p w = tanTrace η0 E k * vdot ξ u := by
    have hsym_dot : vdot p w = vdot (mvec T p) u := by
      rcases hTsym with ⟨hs01, hs02, hs12⟩
      unfold w vdot mvec
      grind
    rw [hsym_dot]
    change vdot (mvec (tanOp η0 E k) (projPerp k ξ)) u = tanTrace η0 E k * vdot ξ u
    rw [heig]
    unfold projPerp vsub vsmul vdot at *
    grind
  -- Step 3: Cauchy-Schwarz in ℚ³: (p · w)² ≤ ‖p‖² ‖w‖²
  have hcs : (vdot p w) ^ 2 ≤ vnormSq p * vnormSq w := by
    have sq_nn : ∀ r : Rat, 0 ≤ r ^ 2 := fun r => by
      have h : r ^ 2 = r * r := by grind
      rw [h]
      by_cases h0 : 0 ≤ r
      · exact Rat.mul_nonneg h0 h0
      · have h0' : 0 ≤ -r := by grind
        have hm := Rat.mul_nonneg h0' h0'
        grind
    have hlag : vnormSq p * vnormSq w - (vdot p w) ^ 2
        = (p.x0 * w.x1 - p.x1 * w.x0) ^ 2
        + (p.x1 * w.x2 - p.x2 * w.x1) ^ 2
        + (p.x2 * w.x0 - p.x0 * w.x2) ^ 2 := by
      unfold vnormSq vdot; grind
    have h1 := sq_nn (p.x0 * w.x1 - p.x1 * w.x0)
    have h2 := sq_nn (p.x1 * w.x2 - p.x2 * w.x1)
    have h3 := sq_nn (p.x2 * w.x0 - p.x0 * w.x2)
    grind
  -- Step 4: Divide by tr T > 0
  rw [hdot, hw_norm] at hcs
  have hdiff : tanTrace η0 E k * (vnormSq p * QTan η0 E k u - tanTrace η0 E k * (vdot ξ u) ^ 2)
      = vnormSq p * (tanTrace η0 E k * QTan η0 E k u) - (tanTrace η0 E k * vdot ξ u) ^ 2 := by
    grind
  have hprod_nn : 0 ≤ tanTrace η0 E k * (vnormSq p * QTan η0 E k u - tanTrace η0 E k * (vdot ξ u) ^ 2) := by
    grind
  apply Classical.byContradiction
  intro hlt
  have hneg_pos : 0 < -(vnormSq p * QTan η0 E k u - tanTrace η0 E k * (vdot ξ u) ^ 2) := by grind
  have hmul := Rat.mul_pos htr hneg_pos
  grind

/-! ### Independent Replay & New Counterexample + Compiled Sharpness Controls -/

/-- Tooby-Smith (`arXiv:2603.08139v2`) counterexample parameters: `J₂ = k₂, J₄ = (1 - k₁)²`. -/
def tsXi : Vec3 := ⟨0, 1, 0⟩
def tsEta0 : Vec3 := ⟨-1, 0, 0⟩
def tsE : Mat3 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Tooby-Smith counterexample satisfies Maniatis Condition C globally on `B³`, yet violates
    `ThreeQuantifierStable_Rat` at `k = e₁ = (1, 0, 0)`. -/
theorem tooby_smith_satisfies_condC_fails_threeQuantifier :
    ConditionC_Rat 0 tsXi 1 tsEta0 tsE
    ∧ ¬ ThreeQuantifierStable_Rat 0 tsXi 1 tsEta0 tsE := by
  have sq_nn : ∀ r : Rat, 0 ≤ r ^ 2 := fun r => by
    have h : r ^ 2 = r * r := by grind
    rw [h]
    by_cases h0 : 0 ≤ r
    · exact Rat.mul_nonneg h0 h0
    · have h0' : 0 ≤ -r := by grind
      have hm := Rat.mul_nonneg h0' h0'
      grind
  constructor
  · intro k hk
    unfold vnormSq at hk
    unfold J4 J2 tsXi tsEta0 tsE vdot mvec at *
    have hJ4 : 1 + 2 * (-1 * k.x0 + 0 * k.x1 + 0 * k.x2)
        + (k.x0 * (1 * k.x0 + 0 * k.x1 + 0 * k.x2)
         + k.x1 * (0 * k.x0 + 0 * k.x1 + 0 * k.x2)
         + k.x2 * (0 * k.x0 + 0 * k.x1 + 0 * k.x2)) = (1 - k.x0) ^ 2 := by grind
    refine ⟨by rw [hJ4]; exact sq_nn (1 - k.x0), ?_⟩
    intro hz
    rw [hJ4] at hz
    have hx0 : k.x0 = 1 := by
      apply Classical.byContradiction
      intro hne
      have hpos : 0 < (1 - k.x0) ^ 2 := by
        have h : (1 - k.x0) ^ 2 = (1 - k.x0) * (1 - k.x0) := by grind
        rw [h]
        by_cases hgt : 0 < 1 - k.x0
        · exact Rat.mul_pos hgt hgt
        · have hneg : 0 < -(1 - k.x0) := by grind
          have hm := Rat.mul_pos hneg hneg
          grind
      grind
    have hx1sq := sq_nn k.x1
    have hx2sq := sq_nn k.x2
    have hx1_0 : k.x1 * k.x1 = 0 := by grind
    have hx1 : k.x1 = 0 := by grind
    grind
  · intro h3
    have hspec := h3 ⟨1, 0, 0⟩ (by unfold vnormSq vdot; grind)
    have hcond := hspec.2.2
      (by unfold vnormSq vdot; grind)
      (by unfold J4 tsEta0 tsE vdot mvec; grind)
      (by unfold J2 tsXi vdot; grind)
      (by unfold tanDet2 tanOp projMat gradJ4 tsEta0 tsE madd mmul msmul mtrace mvec vdot vsmul; grind)
    have hproj0 := hcond.1
      (by unfold tanTrace tanOp projMat gradJ4 tsEta0 tsE madd mmul msmul mtrace mvec vdot vsmul; grind)
    have hx1eq := congrArg Vec3.x1 hproj0
    unfold projPerp vsub vsmul vdot tsXi at hx1eq
    grind

/-- New Cycle C1 counterexample (`α = 2, λ₄ = -2`): `J₂ = k₂, J₄ = 2(1 - k₁) - k₂²`
    (nonzero boundary gradient `∇J₄(e₁) = (-2, 0, 0)` and indefinite `E`). -/
def newEta0 : Vec3 := ⟨-1, 0, 0⟩
def newE : Mat3 := ⟨0, 0, 0, 0, -1, 0, 0, 0, 0⟩

/-- New nonzero-gradient counterexample satisfies Condition C globally on `B³`, has strictly
    nonzero gradient at `e₁`, and violates `ThreeQuantifierStable_Rat` at `e₁`. -/
theorem new_nonzero_grad_satisfies_condC_fails_threeQuantifier :
    ConditionC_Rat 0 tsXi 2 newEta0 newE
    ∧ gradJ4 newEta0 newE ⟨1, 0, 0⟩ ≠ ⟨0, 0, 0⟩
    ∧ ¬ ThreeQuantifierStable_Rat 0 tsXi 2 newEta0 newE := by
  have sq_nn : ∀ r : Rat, 0 ≤ r ^ 2 := fun r => by
    have h : r ^ 2 = r * r := by grind
    rw [h]
    by_cases h0 : 0 ≤ r
    · exact Rat.mul_nonneg h0 h0
    · have h0' : 0 ≤ -r := by grind
      have hm := Rat.mul_nonneg h0' h0'
      grind
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hJ4_eq : J4 2 newEta0 newE k = 2 * (1 - k.x0) - k.x1 ^ 2 := by
      unfold J4 newEta0 newE vdot mvec; grind
    have hJ4_ge : (1 - k.x0) ^ 2 + k.x2 ^ 2 ≤ J4 2 newEta0 newE k := by
      rw [hJ4_eq]
      unfold vnormSq vdot at hk
      grind
    have h1 := sq_nn (1 - k.x0)
    have h2 := sq_nn k.x2
    refine ⟨by grind, ?_⟩
    intro hz
    have hsq0 : (1 - k.x0) ^ 2 = 0 := by grind
    have hx0 : k.x0 = 1 := by
      apply Classical.byContradiction
      intro hne
      have hpos : 0 < (1 - k.x0) ^ 2 := by
        have h : (1 - k.x0) ^ 2 = (1 - k.x0) * (1 - k.x0) := by grind
        rw [h]
        by_cases hgt : 0 < 1 - k.x0
        · exact Rat.mul_pos hgt hgt
        · have hneg : 0 < -(1 - k.x0) := by grind
          have hm := Rat.mul_pos hneg hneg
          grind
      grind
    have hx1sq := sq_nn k.x1
    unfold vnormSq vdot at hk
    have hx1_0 : k.x1 * k.x1 = 0 := by grind
    have hx1 : k.x1 = 0 := by grind
    unfold J2 tsXi vdot
    grind
  · intro heq
    have hx0 := congrArg Vec3.x0 heq
    unfold gradJ4 newEta0 newE mvec vsmul at hx0
    grind
  · intro h3
    have hspec := h3 ⟨1, 0, 0⟩ (by unfold vnormSq vdot; grind)
    have hcond := hspec.2.2
      (by unfold vnormSq vdot; grind)
      (by unfold J4 newEta0 newE vdot mvec; grind)
      (by unfold J2 tsXi vdot; grind)
      (by unfold tanDet2 tanOp projMat gradJ4 newEta0 newE madd mmul msmul mtrace mvec vdot vsmul; grind)
    have heig := congrArg Vec3.x1 hcond.2
    unfold tanTrace tanOp projPerp projMat gradJ4 newEta0 newE tsXi madd mmul msmul mtrace mvec vdot vsub vsmul at heig
    grind

/-- Positive sharpness control N1: aligning `ξ = (1, 0, 0)` with the normal at `e₁` on the SAME
    indefinite quartic `J₄ = 2(1 - k₁) - k₂²` restores global stability with `c = 1/4`
    (`J₂(k) < 0 → J₂(k)² ≤ J₄(k)` for all `k ∈ B³`). -/
theorem ctl_restored_indefinite_stable :
    ∀ k : Vec3, vnormSq k ≤ 1 →
      0 ≤ J4 2 newEta0 newE k
      ∧ (J2 (-1) ⟨1, 0, 0⟩ k < 0 → (J2 (-1) ⟨1, 0, 0⟩ k) ^ 2 ≤ 4 * (1 / 4) * J4 2 newEta0 newE k) := by
  have sq_nn : ∀ r : Rat, 0 ≤ r ^ 2 := fun r => by
    have h : r ^ 2 = r * r := by grind
    rw [h]
    by_cases h0 : 0 ≤ r
    · exact Rat.mul_nonneg h0 h0
    · have h0' : 0 ≤ -r := by grind
      have hm := Rat.mul_nonneg h0' h0'
      grind
  intro k hk
  unfold vnormSq at hk
  unfold J4 J2 newEta0 newE vdot mvec at *
  have h1 := sq_nn (1 - k.x0)
  have h2 := sq_nn k.x2
  refine ⟨by grind, ?_⟩
  intro _
  grind

/-- Positive sharpness control N2: changing `-k₂²` to `-(1/2) k₂²` gives `Δ₂(T(e₁)) = 1/2 > 0`
    and restores `ThreeQuantifierStable_Rat` even with `ξ = (0, 1, 0)`. -/
def posDetE : Mat3 := ⟨0, 0, 0, 0, -(1 / 2), 0, 0, 0, 0⟩

theorem ctl_positive_delta2_stable :
    tanDet2 newEta0 posDetE ⟨1, 0, 0⟩ = 1 / 2
    ∧ ThreeQuantifierStable_Rat 0 tsXi 2 newEta0 posDetE := by
  have sq_nn : ∀ r : Rat, 0 ≤ r ^ 2 := fun r => by
    have h : r ^ 2 = r * r := by grind
    rw [h]
    by_cases h0 : 0 ≤ r
    · exact Rat.mul_nonneg h0 h0
    · have h0' : 0 ≤ -r := by grind
      have hm := Rat.mul_nonneg h0' h0'
      grind
  have hdet_e1 : tanDet2 newEta0 posDetE ⟨1, 0, 0⟩ = 1 / 2 := by
    unfold tanDet2 tanOp projMat gradJ4 newEta0 posDetE madd mmul msmul mtrace mvec vdot vsmul
    grind
  refine ⟨hdet_e1, ?_⟩
  intro k hk
  have hJ4_val : J4 2 newEta0 posDetE k = 2 * (1 - k.x0) - (1 / 2) * k.x1 ^ 2 := by
    unfold J4 newEta0 posDetE vdot mvec; grind
  have hJ4_ge : (1 - k.x0) ^ 2 + (1 / 2) * k.x1 ^ 2 + k.x2 ^ 2 ≤ J4 2 newEta0 posDetE k := by
    rw [hJ4_val]
    unfold vnormSq vdot at hk
    grind
  have h1 := sq_nn (1 - k.x0)
  have h2 := sq_nn k.x1
  have h3 := sq_nn k.x2
  have hnonneg : 0 ≤ J4 2 newEta0 posDetE k := by grind
  have hzero_is_e1 : J4 2 newEta0 posDetE k = 0 → k = ⟨1, 0, 0⟩ := by
    intro hz
    have h10 : (1 - k.x0) ^ 2 = 0 := by grind
    have h20 : k.x1 ^ 2 = 0 := by grind
    have h30 : k.x2 ^ 2 = 0 := by grind
    have hx0 : k.x0 = 1 := by
      apply Classical.byContradiction
      intro hne
      have hpos : 0 < (1 - k.x0) ^ 2 := by
        have h : (1 - k.x0) ^ 2 = (1 - k.x0) * (1 - k.x0) := by grind
        rw [h]
        by_cases hgt : 0 < 1 - k.x0
        · exact Rat.mul_pos hgt hgt
        · have hneg : 0 < -(1 - k.x0) := by grind
          have hm := Rat.mul_pos hneg hneg
          grind
      grind
    have hx1 : k.x1 = 0 := by
      have h : k.x1 * k.x1 = 0 := by grind
      grind
    have hx2 : k.x2 = 0 := by
      have h : k.x2 * k.x2 = 0 := by grind
      grind
    cases k
    congr 1
  refine ⟨hnonneg, ?_, ?_⟩
  · intro hz
    have hke1 := hzero_is_e1 hz
    rw [hke1]
    unfold J2 tsXi vdot
    grind
  · intro _ hz _ hdet0
    have hke1 := hzero_is_e1 hz
    rw [hke1, hdet_e1] at hdet0
    grind

end SocrateAI.PaperVerifications.C1

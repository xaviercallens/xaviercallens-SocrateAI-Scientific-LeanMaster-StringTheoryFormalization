/-!
# P0-3 (`arXiv:2610.31456` & `FrustratedMatter`): Exact 3D Bain-Path Dual-Lattice Isometry & Max-Min Frustration

**Sources:**
- S. Luo, J. Wei, *3D Yukawa Lattice Energy & Bain Barrier Critical Screening `κ*`*, `arXiv:2610.31456` (Lemma A.6).
- `SocrateAI-Scientific-FrustratedMatter` (`FOUNDATIONS.md`, `experiments/P0_bridge/arblat.py`,
  `experiments/dsw_g2_yukawa/e2_yukawa_bain.py`, merged PR #3).

## Scope (Mathlib-Free Lean 4.33.1 Core)
Parameterizes the 3D Body-Centered Tetragonal (BCT) Bain path by the exact squared aspect
ratio `τ = (c/a)² ∈ ℚ⁺` (`τ = 1` is BCC, `τ = 2` is FCC, `τ² = 2` is the isodual `m.c.c.`
lattice `c/a = 2^{1/4}`). Proves **universally over all `τ ∈ ℚ⁺`**:
1. Exact determinant `det G(τ) = τ / 4` and exact matrix inverse `G(τ)⁻¹`.
2. Exact unimodular `SL(3, ℤ)` dual-lattice isometry `U G(τ)⁻¹ Uᵀ = 2 G(2/τ)` (`det U = 1`),
   proving `BCT(τ)* ≅ BCT(2/τ)` (in particular `BCC* ≅ FCC` and `m.c.c.* ≅ m.c.c.`).
3. Exact polynomial factorization `τ (2 + τ)³ - 4 (τ + 1)³ = (τ² - 2) ((τ + 1)² + 1)` governing
   the covolume-1 minimal-squared-norm cubes `N(τ)³` and `N*(τ)³`.
4. Strict Pareto frontier monotonicity on the entire Bain arc `τ ∈ [1, 2]` and strict
   max-min dominance of the `m.c.c.` neighbourhood over both BCC and FCC (`27/16`).

## Caveats (Rule 6)
This module formalizes exact algebraic lattice duality and minimal-norm Pareto geometry on the
3D BCT Bain path. Full Ewald theta/Yukawa energy inequalities (`a > a_c ≈ 10.7445`,
`κ* ≈ 1.71792186847`) are certified separately by 200-bit Arb ball arithmetic in
`SocrateAI-Scientific-FrustratedMatter`.
-/

namespace SocrateAI.PaperVerifications.P0_3

/-- Minimal `3 × 3` rational matrix representation (Mathlib-free). -/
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

/-- `3 × 3` identity matrix. -/
def id3 : Mat3 :=
  ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

/-- `3 × 3` matrix transpose. -/
def transpose3 (A : Mat3) : Mat3 :=
  ⟨A.m00, A.m10, A.m20, A.m01, A.m11, A.m21, A.m02, A.m12, A.m22⟩

/-- Scalar multiplication of a `3 × 3` matrix. -/
def scale3 (s : Rat) (A : Mat3) : Mat3 :=
  ⟨s * A.m00, s * A.m01, s * A.m02,
   s * A.m10, s * A.m11, s * A.m12,
   s * A.m20, s * A.m21, s * A.m22⟩

/-- `3 × 3` matrix multiplication. -/
def mul3 (A B : Mat3) : Mat3 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10 + A.m02 * B.m20,
   A.m00 * B.m01 + A.m01 * B.m11 + A.m02 * B.m21,
   A.m00 * B.m02 + A.m01 * B.m12 + A.m02 * B.m22,
   A.m10 * B.m00 + A.m11 * B.m10 + A.m12 * B.m20,
   A.m10 * B.m01 + A.m11 * B.m11 + A.m12 * B.m21,
   A.m10 * B.m02 + A.m11 * B.m12 + A.m12 * B.m22,
   A.m20 * B.m00 + A.m21 * B.m10 + A.m22 * B.m20,
   A.m20 * B.m01 + A.m21 * B.m11 + A.m22 * B.m21,
   A.m20 * B.m02 + A.m21 * B.m12 + A.m22 * B.m22⟩

/-- Exact determinant of a `3 × 3` rational matrix. -/
def det3 (A : Mat3) : Rat :=
  A.m00 * (A.m11 * A.m22 - A.m12 * A.m21)
  - A.m01 * (A.m10 * A.m22 - A.m12 * A.m20)
  + A.m02 * (A.m10 * A.m21 - A.m11 * A.m20)

/-- Exact rational Gram matrix `G(τ)` of `BCT(τ)` (`τ = (c/a)²`), matching `arblat.py`:
    basis `(1,0,0), (0,1,0), (1/2, 1/2, √τ/2)`. -/
def bctGram (tau : Rat) : Mat3 :=
  ⟨1, 0, 1 / 2,
   0, 1, 1 / 2,
   1 / 2, 1 / 2, (2 + tau) / 4⟩

/-- Exact inverse Gram matrix `G(τ)⁻¹` for `τ ≠ 0`. -/
def bctGramInv (tau : Rat) : Mat3 :=
  ⟨1 + 1 / tau, 1 / tau, -2 / tau,
   1 / tau, 1 + 1 / tau, -2 / tau,
   -2 / tau, -2 / tau, 4 / tau⟩

/-- Explicit unimodular integer change-of-basis matrix `U ∈ SL(3, ℤ)` realizing `BCT(τ)* ≅ BCT(2/τ)`. -/
def bainDualU : Mat3 :=
  ⟨1, 1, 1,
   1, -1, 0,
   1, 0, 0⟩

/-- Exact cube of the covolume-1 minimal squared norm `N(BCT(τ))³ = (2 + τ)³ / (16 τ)` on `τ ∈ [1, 2]`. -/
def bctMinNormCube (tau : Rat) : Rat :=
  (2 + tau) ^ 3 / (16 * tau)

/-- Exact cube of the covolume-1 dual minimal squared norm `N*(BCT(τ))³ = (τ + 1)³ / (4 τ²)`. -/
def bctDualMinNormCube (tau : Rat) : Rat :=
  (tau + 1) ^ 3 / (4 * tau ^ 2)

/-- Exact determinant of `bctGram tau` equals `τ / 4` for all `τ ∈ ℚ`. -/
theorem bctGram_det (tau : Rat) : det3 (bctGram tau) = tau / 4 := by
  unfold det3 bctGram
  grind

/-- Exact matrix inverse identity `G(τ) · G(τ)⁻¹ = I₃` for all `τ ≠ 0`. -/
theorem bctGram_inv_right (tau : Rat) (ht : tau ≠ 0) :
    mul3 (bctGram tau) (bctGramInv tau) = id3 := by
  unfold mul3 bctGram bctGramInv id3
  congr 1 <;> grind

/-- The change-of-basis matrix `bainDualU` is unimodular (`det U = 1`, hence `U ∈ SL(3, ℤ)`). -/
theorem bainDualU_unimodular : det3 bainDualU = 1 := by
  unfold det3 bainDualU
  grind

/-- Exact Bain-path dual-lattice isometry: for EVERY `τ ≠ 0`,
    `U · G(τ)⁻¹ · Uᵀ = 2 · G(2 / τ)`, proving `BCT(τ)*` is isometric to `BCT(2 / τ)`. -/
theorem bct_exact_dual_isometry (tau : Rat) (ht : tau ≠ 0) :
    mul3 (mul3 bainDualU (bctGramInv tau)) (transpose3 bainDualU)
      = scale3 2 (bctGram (2 / tau)) := by
  have _ := ht
  unfold mul3 bainDualU bctGramInv transpose3 scale3 bctGram
  congr 1 <;> grind

/-- Bain duality `τ ↦ 2 / τ` is an exact involution on `ℚ \ {0}` swapping BCC (`1`) and FCC (`2`). -/
theorem bct_duality_involution (tau : Rat) (ht : tau ≠ 0) :
    2 / (2 / tau) = tau := by
  grind

/-- Substituting `τ ↦ 2 / τ` into `bctMinNormCube` yields `bctDualMinNormCube τ` identically. -/
theorem bct_dual_norm_cube_eq (tau : Rat) (ht : tau ≠ 0) :
    bctMinNormCube (2 / tau) = bctDualMinNormCube tau := by
  unfold bctMinNormCube bctDualMinNormCube
  grind

/-- Exact polynomial factorization governing direct vs dual minimal norms on the Bain path:
    `τ (2 + τ)³ - 4 (τ + 1)³ = (τ² - 2) ((τ + 1)² + 1)`. -/
theorem bct_norm_diff_factorization (tau : Rat) :
    tau * (2 + tau) ^ 3 - 4 * (tau + 1) ^ 3 = (tau ^ 2 - 2) * ((tau + 1) ^ 2 + 1) := by
  grind

/-- Strict ordering characterization: for every `τ > 0`, `N(τ)³ < N*(τ)³ ↔ τ² < 2`
    (BCC side) and `N*(τ)³ < N(τ)³ ↔ 2 < τ²` (FCC side). -/
theorem bct_isodual_order_iff (tau : Rat) (ht : 0 < tau) :
    (bctMinNormCube tau < bctDualMinNormCube tau ↔ tau ^ 2 < 2)
    ∧ (bctDualMinNormCube tau < bctMinNormCube tau ↔ 2 < tau ^ 2) := by
  unfold bctMinNormCube bctDualMinNormCube
  have htsq : 0 < tau ^ 2 := by
    have heq : tau ^ 2 = tau * tau := by grind
    rw [heq]; exact Rat.mul_pos ht ht
  have hden_pos : 0 < 16 * tau ^ 2 := Rat.mul_pos (by grind) htsq
  have hden_inv : 0 < (16 * tau ^ 2)⁻¹ := Rat.inv_pos.mpr hden_pos
  have hsq : 0 ≤ (tau + 1) ^ 2 := by
    have h1 : 0 ≤ tau + 1 := by grind
    have h2 : (tau + 1) ^ 2 = (tau + 1) * (tau + 1) := by grind
    rw [h2]; exact Rat.mul_nonneg h1 h1
  have hfac_pos : 0 < (tau + 1) ^ 2 + 1 := by grind
  have hdiff : (2 + tau) ^ 3 / (16 * tau) - (tau + 1) ^ 3 / (4 * tau ^ 2)
      = ((tau ^ 2 - 2) * ((tau + 1) ^ 2 + 1)) * (16 * tau ^ 2)⁻¹ := by
    have hne : tau ≠ 0 := by grind
    grind
  constructor
  · constructor
    · intro hlt
      apply Classical.byContradiction
      intro hge
      have hnn : 0 ≤ tau ^ 2 - 2 := by grind
      have hmul : 0 ≤ ((tau ^ 2 - 2) * ((tau + 1) ^ 2 + 1)) * (16 * tau ^ 2)⁻¹ :=
        Rat.mul_nonneg (Rat.mul_nonneg hnn (by grind)) (by grind)
      grind
    · intro hlt
      have hpos : 0 < ((2 - tau ^ 2) * ((tau + 1) ^ 2 + 1)) * (16 * tau ^ 2)⁻¹ :=
        Rat.mul_pos (Rat.mul_pos (by grind) hfac_pos) hden_inv
      grind
  · constructor
    · intro hlt
      apply Classical.byContradiction
      intro hle
      have hnn : 0 ≤ 2 - tau ^ 2 := by grind
      have hmul : 0 ≤ ((2 - tau ^ 2) * ((tau + 1) ^ 2 + 1)) * (16 * tau ^ 2)⁻¹ :=
        Rat.mul_nonneg (Rat.mul_nonneg hnn (by grind)) (by grind)
      grind
    · intro hlt
      have hpos : 0 < ((tau ^ 2 - 2) * ((tau + 1) ^ 2 + 1)) * (16 * tau ^ 2)⁻¹ :=
        Rat.mul_pos (Rat.mul_pos (by grind) hfac_pos) hden_inv
      grind

/-- `N(τ)³` is strictly increasing for all `1 ≤ t₁ < t₂` (every step from BCC toward FCC
    strictly improves the direct lattice packing density). -/
theorem bct_minNormCube_strictMono_on_bain {t1 t2 : Rat}
    (h1 : 1 ≤ t1) (h12 : t1 < t2) :
    bctMinNormCube t1 < bctMinNormCube t2 := by
  unfold bctMinNormCube
  have ht1 : 0 < t1 := by grind
  have ht2 : 0 < t2 := by grind
  have hden : 0 < 16 * t1 * t2 := Rat.mul_pos (Rat.mul_pos (by grind) ht1) ht2
  have hinv : 0 < (16 * t1 * t2)⁻¹ := Rat.inv_pos.mpr hden
  have hprod_gt : 1 < t1 * t2 := by
    have hdiff : t1 * t2 - 1 = (t1 - 1) * t2 + (t2 - 1) := by grind
    have hnn : 0 ≤ (t1 - 1) * t2 := Rat.mul_nonneg (by grind) (by grind)
    grind
  have hsum_gt : 8 < t1 + t2 + 6 := by grind
  have hquad_pos : 0 < t1 * t2 * (t1 + t2 + 6) - 8 := by
    have hmul : 0 < (t1 * t2 - 1) * (t1 + t2 + 6) :=
      Rat.mul_pos (by grind) (by grind)
    grind
  have hnum_pos : 0 < (t2 - t1) * (t1 * t2 * (t1 + t2 + 6) - 8) :=
    Rat.mul_pos (by grind) hquad_pos
  have hfrac : (2 + t2) ^ 3 / (16 * t2) - (2 + t1) ^ 3 / (16 * t1)
      = ((t2 - t1) * (t1 * t2 * (t1 + t2 + 6) - 8)) * (16 * t1 * t2)⁻¹ := by
    have h1ne : t1 ≠ 0 := by grind
    have h2ne : t2 ≠ 0 := by grind
    grind
  have hpos : 0 < ((t2 - t1) * (t1 * t2 * (t1 + t2 + 6) - 8)) * (16 * t1 * t2)⁻¹ :=
    Rat.mul_pos hnum_pos hinv
  grind

/-- `N*(τ)³` is strictly decreasing for all `0 < t₁ < t₂ ≤ 2` (every step from BCC toward FCC
    strictly degrades the dual lattice packing density). -/
theorem bct_dualMinNormCube_strictAnti_on_bain {t1 t2 : Rat}
    (h1 : 0 < t1) (h12 : t1 < t2) (h2 : t2 ≤ 2) :
    bctDualMinNormCube t2 < bctDualMinNormCube t1 := by
  have ht2 : 0 < t2 := by grind
  have h1ne : t1 ≠ 0 := by grind
  have h2ne : t2 ≠ 0 := by grind
  rw [← bct_dual_norm_cube_eq t2 h2ne, ← bct_dual_norm_cube_eq t1 h1ne]
  have hge1 : 1 ≤ 2 / t2 := by
    have hdiff : 2 / t2 - 1 = (2 - t2) * t2⁻¹ := by grind
    have hinv_nn : 0 ≤ t2⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr ht2)
    have hnn : 0 ≤ (2 - t2) * t2⁻¹ := Rat.mul_nonneg (by grind) hinv_nn
    grind
  have hlt : 2 / t2 < 2 / t1 := by
    have hdiff : 2 / t1 - 2 / t2 = (2 * (t2 - t1)) * (t1 * t2)⁻¹ := by grind
    have hpos : 0 < (2 * (t2 - t1)) * (t1 * t2)⁻¹ :=
      Rat.mul_pos (by grind) (Rat.inv_pos.mpr (Rat.mul_pos h1 ht2))
    grind
  exact bct_minNormCube_strictMono_on_bain hge1 hlt

/-- Exact strict Pareto frontier along the Bain arc `1 ≤ t₁ < t₂ ≤ 2`:
    no BCT lattice dominates another in both `N` and `N*` simultaneously. -/
theorem bct_pareto_frontier_bain {t1 t2 : Rat}
    (h1 : 1 ≤ t1) (h12 : t1 < t2) (h2 : t2 ≤ 2) :
    bctMinNormCube t1 < bctMinNormCube t2 ∧ bctDualMinNormCube t2 < bctDualMinNormCube t1 := by
  exact ⟨bct_minNormCube_strictMono_on_bain h1 h12,
         bct_dualMinNormCube_strictAnti_on_bain (by grind) h12 h2⟩

/-- Strict max-min frustration dominance: at the rational `m.c.c.` approximant
    `τ₀ = 141421/100000` (`≈ √2`), `min(N(τ₀)³, N*(τ₀)³)` strictly exceeds the BCC and FCC
    min-norm cube `27/16`. -/
theorem bct_mcc_strictly_dominates_bcc_fcc :
    (27 / 16 : Rat) < min (bctMinNormCube (141421 / 100000)) (bctDualMinNormCube (141421 / 100000)) := by
  unfold bctMinNormCube bctDualMinNormCube
  grind

/-! ### Compiled Negative & Sharpness Controls -/

/-- Negative control N1: neither BCC (`τ = 1`) nor FCC (`τ = 2`) is isodual. -/
theorem ctl_bcc_fcc_not_isodual :
    bctMinNormCube 1 ≠ bctDualMinNormCube 1 ∧ bctMinNormCube 2 ≠ bctDualMinNormCube 2 := by
  unfold bctMinNormCube bctDualMinNormCube
  grind

/-- Sharpness control N2: below the BCC endpoint (`t₁ = 1/2 < 1`), `bctMinNormCube` is NO LONGER
    increasing (`125/64 > 27/16`), proving the hypothesis `1 ≤ t₁` is sharp. -/
theorem ctl_below_bcc_fails_mono :
    bctMinNormCube 1 < bctMinNormCube (1 / 2) := by
  unfold bctMinNormCube
  grind

end SocrateAI.PaperVerifications.P0_3

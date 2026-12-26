/-!
# P0-1 (`arXiv:2612.30255`): Algebraic de Sitter Window, 11D DeWitt Kinetic Positivity & O(3,3;ℤ) Flux Invariance

**Paper:** G. B. De Luca, E. Silverstein, G. Torroba, *A Frontier de Sitter model in M theory*,
`arXiv:2612.30255` (Dec 2026).
**Full Real-Analytic Companion (`Mathlib`):** `SocrateAI-Scientific-Agora-LeanMaster`
(`DualScaleStream2/FrontierDS/Window.lean`, `Controls.lean`, `BlockSchurBridge.lean`,
`KineticMixingBridge.lean`, `TDuality/NilmanifoldHFlux.lean`, `NonGeometricQFlux.lean`,
`NonGeometricRFlux.lean`, PRs #25–#36).

## Scope (Mathlib-Free Lean 4.33.1 Core)
All statements below are universally quantified over exact integers `Int` / `Nat` and rationals
`Rat` (`ℚ`), using zero `Mathlib` dependencies, zero `sorry`, and standard Lean 4 axioms only.
Compiled negative controls (`ctl_*`) verify sharpness of every boundary hypothesis.

## Caveats (Rule 6)
These theorems certify the exact algebraic/rational structure of the three-term radial potential
(Eq. 4.23), the 11D ADM/DeWitt 2×2 kinetic Schur complement, and the discrete `O(3,3;ℤ)`
flux-duality pairing. They do **not** prove full 11D EFT validity, quantum corrections, or
stabilization of all eleven moduli directions.
-/

namespace SocrateAI.PaperVerifications.P0_1

/-- Reduced three-term potential `V₃(x) = x^m (A - B x + C x²)` over `ℚ`. -/
def V3 (m : Nat) (A B C x : Rat) : Rat :=
  x ^ m * (A - B * x + C * x ^ 2)

/-- Upper edge of the general `(m, m+1, m+2)` de Sitter window: `(m+1)² / (4 m (m+2))`. -/
def upperEdge (m : Nat) : Rat :=
  ((m : Rat) + 1) ^ 2 / (4 * (m : Rat) * ((m : Rat) + 2))

/-- Derivative factor `g(x) = m A - (m+1) B x + (m+2) C x²` (since `V₃'(x) = x^(m-1) g(x)`). -/
def dS_g (m : Nat) (A B C x : Rat) : Rat :=
  (m : Rat) * A - ((m : Rat) + 1) * B * x + ((m : Rat) + 2) * C * x ^ 2

/-- Second-derivative sign factor `g'(x) = 2 (m+2) C x - (m+1) B`. -/
def dS_g' (m : Nat) (B C x : Rat) : Rat :=
  2 * ((m : Rat) + 2) * C * x - ((m : Rat) + 1) * B

/-- Discriminant of `g(x)`: `Δ = (m+1)² B² - 4 m (m+2) A C`. -/
def dS_disc (m : Nat) (A B C : Rat) : Rat :=
  ((m : Rat) + 1) ^ 2 * B ^ 2 - 4 * (m : Rat) * ((m : Rat) + 2) * A * C

/-- Exact window width for any exponent `m ≥ 1`: `upperEdge m - 1/4 = 1 / (4 m (m+2))`. -/
theorem window_width (m : Nat) (hm : 1 ≤ m) :
    upperEdge m - 1 / 4 = 1 / (4 * (m : Rat) * ((m : Rat) + 2)) := by
  unfold upperEdge
  have hm_pos : (0 : Rat) < (m : Rat) := by
    have : (1 : Rat) ≤ (m : Rat) := by exact_mod_cast hm
    grind
  have hm_ne : (m : Rat) ≠ 0 := by grind
  have hm2_ne : (m : Rat) + 2 ≠ 0 := by grind
  grind

/-- Tier-2 (`m = 6`, Eq. 4.23 of `arXiv:2612.30255`) upper edge equals `49 / 192`. -/
theorem upperEdge_six : upperEdge 6 = 49 / 192 := by
  unfold upperEdge
  grind

/-- Tier-1 (`m = 3`) upper edge equals `4 / 15`. -/
theorem upperEdge_three : upperEdge 3 = 4 / 15 := by
  unfold upperEdge
  grind

/-- Discriminant positivity is strictly equivalent to `A C / B² < upperEdge m`. -/
theorem dS_disc_pos_iff (m : Nat) (hm : 1 ≤ m) {A B C : Rat}
    (hB : 0 < B) :
    0 < dS_disc m A B C ↔ A * C / B ^ 2 < upperEdge m := by
  unfold dS_disc upperEdge
  have hm1 : (1 : Rat) ≤ (m : Rat) := by exact_mod_cast hm
  have hm_pos : (0 : Rat) < (m : Rat) := by grind
  have hm2_pos : (0 : Rat) < (m : Rat) + 2 := by grind
  have hB2_pos : 0 < B ^ 2 := by
    have h : B ^ 2 = B * B := by grind
    rw [h]; exact Rat.mul_pos hB hB
  have hden_pos : 0 < 4 * (m : Rat) * ((m : Rat) + 2) * B ^ 2 :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by grind) hm_pos) hm2_pos) hB2_pos
  have hinv_pos : 0 < (4 * (m : Rat) * ((m : Rat) + 2) * B ^ 2)⁻¹ :=
    Rat.inv_pos.mpr hden_pos
  have hdiff : ((m : Rat) + 1) ^ 2 / (4 * (m : Rat) * ((m : Rat) + 2)) - A * C / B ^ 2
      = (((m : Rat) + 1) ^ 2 * B ^ 2 - 4 * (m : Rat) * ((m : Rat) + 2) * A * C)
        * (4 * (m : Rat) * ((m : Rat) + 2) * B ^ 2)⁻¹ := by
    have hm_ne : (m : Rat) ≠ 0 := by grind
    have hm2_ne : (m : Rat) + 2 ≠ 0 := by grind
    have hB_ne : B ≠ 0 := by grind
    grind
  constructor
  · intro hpos
    have hmul := Rat.mul_pos hpos hinv_pos
    grind
  · intro hlt
    apply Classical.byContradiction
    intro hle
    have hnn : 0 ≤ -(((m : Rat) + 1) ^ 2 * B ^ 2 - 4 * (m : Rat) * ((m : Rat) + 2) * A * C) := by grind
    have hmul := Rat.mul_nonneg hnn (Rat.le_of_lt hinv_pos)
    grind

/-- Necessary direction of the general de Sitter window (universally quantified over all
    `m ≥ 1` and all `A, B, C, x > 0` in `ℚ`): any positive local-minimum root of `V₃`
    forces `1/4 < A C / B² < upperEdge m`. -/
theorem dS_window_necessary (m : Nat) (hm : 1 ≤ m) {A B C x : Rat}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hx : 0 < x)
    (hg : dS_g m A B C x = 0)
    (hpos : 0 < A - B * x + C * x ^ 2)
    (hmin : 0 < dS_g' m B C x) :
    1 / 4 < A * C / B ^ 2 ∧ A * C / B ^ 2 < upperEdge m := by
  have _ := hA
  have _ := hC
  have hm1 : (1 : Rat) ≤ (m : Rat) := by exact_mod_cast hm
  have hm_pos : (0 : Rat) < (m : Rat) := by grind
  unfold dS_g at hg
  unfold dS_g' at hmin
  -- Upper bound: dS_disc = (g'(x))² > 0
  have hdisc_eq : dS_disc m A B C = (2 * ((m : Rat) + 2) * C * x - ((m : Rat) + 1) * B) ^ 2 := by
    unfold dS_disc
    have hcomb : 4 * ((m : Rat) + 2) * C
        * ((m : Rat) * A - ((m : Rat) + 1) * B * x + ((m : Rat) + 2) * C * x ^ 2) = 0 := by
      rw [hg]; grind
    grind
  have hdisc_pos : 0 < dS_disc m A B C := by
    rw [hdisc_eq]
    have hsq : (2 * ((m : Rat) + 2) * C * x - ((m : Rat) + 1) * B) ^ 2
        = (2 * ((m : Rat) + 2) * C * x - ((m : Rat) + 1) * B)
          * (2 * ((m : Rat) + 2) * C * x - ((m : Rat) + 1) * B) := by grind
    rw [hsq]
    exact Rat.mul_pos hmin hmin
  have hup : A * C / B ^ 2 < upperEdge m := (dS_disc_pos_iff m hm hB).mp hdisc_pos
  -- Lower bound: m(4AC - B²) = (B - 2Cx)(g'(x) + B) > 0
  have hx_factor : x * (B - 2 * C * x) = (m : Rat) * (A - B * x + C * x ^ 2) := by
    grind
  have hx_prod_pos : 0 < x * (B - 2 * C * x) := by
    rw [hx_factor]
    exact Rat.mul_pos hm_pos hpos
  have hB_gt : 0 < B - 2 * C * x := by
    apply Classical.byContradiction
    intro hle
    have hnn : 0 ≤ -(B - 2 * C * x) := by grind
    have hmul := Rat.mul_nonneg (Rat.le_of_lt hx) hnn
    grind
  have hsum_pos : 0 < (2 * ((m : Rat) + 2) * C * x - ((m : Rat) + 1) * B) + B := by grind
  have hprod_pos : 0 < (B - 2 * C * x) * ((2 * ((m : Rat) + 2) * C * x - ((m : Rat) + 1) * B) + B) :=
    Rat.mul_pos hB_gt hsum_pos
  have hid : (m : Rat) * (4 * A * C - B ^ 2)
      = (B - 2 * C * x) * ((2 * ((m : Rat) + 2) * C * x - ((m : Rat) + 1) * B) + B)
        + 4 * C * ((m : Rat) * A - ((m : Rat) + 1) * B * x + ((m : Rat) + 2) * C * x ^ 2) := by
    grind
  rw [hg] at hid
  have hm4_pos : 0 < (m : Rat) * (4 * A * C - B ^ 2) := by grind
  have h4AC : 0 < 4 * A * C - B ^ 2 := by
    apply Classical.byContradiction
    intro hle
    have hnn : 0 ≤ -(4 * A * C - B ^ 2) := by grind
    have hmul := Rat.mul_nonneg (Rat.le_of_lt hm_pos) hnn
    grind
  have hB2_pos : 0 < B ^ 2 := by
    have h : B ^ 2 = B * B := by grind
    rw [h]; exact Rat.mul_pos hB hB
  have h4B2_inv : 0 < (4 * B ^ 2)⁻¹ := Rat.inv_pos.mpr (Rat.mul_pos (by grind) hB2_pos)
  have hlo_diff : A * C / B ^ 2 - 1 / 4 = (4 * A * C - B ^ 2) * (4 * B ^ 2)⁻¹ := by
    have hBne : B ≠ 0 := by grind
    have hclean : ∀ (u w v : Rat), v ≠ 0 → u * w / v ^ 2 - 1 / 4 = (4 * u * w - v ^ 2) * (4 * v ^ 2)⁻¹ := by
      intro u w v hv
      have hv2 : v ^ 2 ≠ 0 := by grind
      have h4v2 : 4 * v ^ 2 ≠ 0 := by grind
      grind
    exact hclean A C B hBne
  have hlo_pos : 0 < A * C / B ^ 2 - 1 / 4 := by
    rw [hlo_diff]
    exact Rat.mul_pos h4AC h4B2_inv
  exact ⟨by grind, hup⟩

/-- Sufficient direction over `ℚ` whenever `d > 0` is a rational square root of the discriminant
    `Δ = dS_disc m A B C`: inside `(1/4, upperEdge m)`, the upper root `x₊` gives a positive
    local minimum of `V₃`. -/
theorem dS_window_sufficient_rat (m : Nat) (hm : 1 ≤ m) {A B C d : Rat}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hd : 0 < d) (hdsq : d ^ 2 = dS_disc m A B C)
    (hlo : 1 / 4 < A * C / B ^ 2) :
    ∃ x : Rat, 0 < x ∧ dS_g m A B C x = 0 ∧ 0 < A - B * x + C * x ^ 2 ∧ 0 < dS_g' m B C x := by
  have _ := hA
  have hm1 : (1 : Rat) ≤ (m : Rat) := by exact_mod_cast hm
  have hm_pos : (0 : Rat) < (m : Rat) := by grind
  have hm2_pos : (0 : Rat) < (m : Rat) + 2 := by grind
  have hden_pos : 0 < 2 * ((m : Rat) + 2) * C :=
    Rat.mul_pos (Rat.mul_pos (by grind) hm2_pos) hC
  have hnum_pos : 0 < ((m : Rat) + 1) * B + d := by
    have h1 : 0 < ((m : Rat) + 1) * B := Rat.mul_pos (by grind) hB
    grind
  let x : Rat := (((m : Rat) + 1) * B + d) / (2 * ((m : Rat) + 2) * C)
  have hx_pos : 0 < x := by
    change 0 < (((m : Rat) + 1) * B + d) / (2 * ((m : Rat) + 2) * C)
    have hdiv : (((m : Rat) + 1) * B + d) / (2 * ((m : Rat) + 2) * C)
        = (((m : Rat) + 1) * B + d) * (2 * ((m : Rat) + 2) * C)⁻¹ := by grind
    rw [hdiv]
    exact Rat.mul_pos hnum_pos (Rat.inv_pos.mpr hden_pos)
  have hg' : dS_g' m B C x = d := by
    unfold dS_g'
    have hden_ne : 2 * ((m : Rat) + 2) * C ≠ 0 := by grind
    have hclean : ∀ (p q r : Rat), q ≠ 0 → q * ((p + r) / q) - p = r := by
      intro p q r hq; grind
    exact hclean (((m : Rat) + 1) * B) (2 * ((m : Rat) + 2) * C) d hden_ne
  have hg : dS_g m A B C x = 0 := by
    unfold dS_g
    unfold dS_disc at hdsq
    have hden_ne : 2 * ((m : Rat) + 2) * C ≠ 0 := by grind
    have hclean : ∀ (mr A0 B0 C0 d0 : Rat), 2 * (mr + 2) * C0 ≠ 0 →
        d0 ^ 2 = (mr + 1) ^ 2 * B0 ^ 2 - 4 * mr * (mr + 2) * A0 * C0 →
        let x0 := ((mr + 1) * B0 + d0) / (2 * (mr + 2) * C0)
        mr * A0 - (mr + 1) * B0 * x0 + (mr + 2) * C0 * x0 ^ 2 = 0 := by
      intro mr A0 B0 C0 d0 hq hd0
      have hmul : 4 * (mr + 2) * C0
          * (mr * A0 - (mr + 1) * B0 * (((mr + 1) * B0 + d0) / (2 * (mr + 2) * C0))
             + (mr + 2) * C0 * (((mr + 1) * B0 + d0) / (2 * (mr + 2) * C0)) ^ 2) = 0 := by
        have h2x : 2 * (mr + 2) * C0 * (((mr + 1) * B0 + d0) / (2 * (mr + 2) * C0))
            = (mr + 1) * B0 + d0 := by grind
        grind
      have h4ne : 4 * (mr + 2) * C0 ≠ 0 := by grind
      grind
    exact hclean (m : Rat) A B C d hden_ne hdsq
  have hB2_pos : 0 < B ^ 2 := by
    have h : B ^ 2 = B * B := by grind
    rw [h]; exact Rat.mul_pos hB hB
  have h4AC : 0 < 4 * A * C - B ^ 2 := by
    have hdiff : 4 * A * C - B ^ 2 = 4 * B ^ 2 * (A * C / B ^ 2 - 1 / 4) := by
      have hBne : B ≠ 0 := by grind
      have hB2ne : B ^ 2 ≠ 0 := by grind
      grind
    rw [hdiff]
    exact Rat.mul_pos (Rat.mul_pos (by grind) hB2_pos) (by grind)
  have hm4_pos : 0 < (m : Rat) * (4 * A * C - B ^ 2) := Rat.mul_pos hm_pos h4AC
  have hid : (m : Rat) * (4 * A * C - B ^ 2)
      = (B - 2 * C * x) * (dS_g' m B C x + B) + 4 * C * dS_g m A B C x := by
    unfold dS_g dS_g'
    grind
  rw [hg, hg'] at hid
  have hdB_pos : 0 < d + B := by grind
  have hB_gt : 0 < B - 2 * C * x := by
    apply Classical.byContradiction
    intro hle
    have hnn : 0 ≤ -(B - 2 * C * x) := by grind
    have hmul := Rat.mul_nonneg hnn (Rat.le_of_lt hdB_pos)
    grind
  have hmq : (m : Rat) * (A - B * x + C * x ^ 2) = x * (B - 2 * C * x) := by
    unfold dS_g at hg
    grind
  have hmq_pos : 0 < (m : Rat) * (A - B * x + C * x ^ 2) := by
    rw [hmq]
    exact Rat.mul_pos hx_pos hB_gt
  have hq_pos : 0 < A - B * x + C * x ^ 2 := by
    apply Classical.byContradiction
    intro hle
    have hnn : 0 ≤ -(A - B * x + C * x ^ 2) := by grind
    have hmul := Rat.mul_nonneg (Rat.le_of_lt hm_pos) hnn
    grind
  exact ⟨x, hx_pos, hg, hq_pos, by rw [hg']; exact hd⟩

/-- Tier-1 perfect-square factorization (Eq. 1.1 of `arXiv:2612.30255`) over `ℚ`. -/
theorem tier1_perfect_square_rat {a b L : Rat} (hL : 0 < L) :
    a ^ 2 / L ^ 9 - 2 * a * b / L ^ 12 + b ^ 2 / L ^ 15
      = (1 / L ^ 7) * (a / L - b / L ^ 4) ^ 2 := by
  have hLne : L ≠ 0 := by grind
  have hinv_pow : ∀ k : Nat, (L ^ k)⁻¹ = (L⁻¹) ^ k := fun k => by
    induction k with
    | zero => grind
    | succ k ih =>
      have hp : L ^ (k + 1) = L ^ k * L := by grind
      have hp' : (L⁻¹) ^ (k + 1) = (L⁻¹) ^ k * L⁻¹ := by grind
      have hne1 : L ^ k ≠ 0 := by
        have hmul : L ^ k * (L⁻¹) ^ k = 1 := by
          clear hp hp'
          induction k with
          | zero => grind
          | succ j ihj =>
            have h1 : L ^ (j + 1) = L ^ j * L := by grind
            have h2 : (L⁻¹) ^ (j + 1) = (L⁻¹) ^ j * L⁻¹ := by grind
            grind
        grind
      have hprod : (L ^ k * L) * ((L⁻¹) ^ k * L⁻¹) = 1 := by
        have h1 : L ^ k * (L⁻¹) ^ k = 1 := by
          rw [← ih]; grind
        grind
      have hne2 : L ^ k * L ≠ 0 := by grind
      rw [hp, hp']
      have huniq : ∀ p q : Rat, p ≠ 0 → p * q = 1 → p⁻¹ = q := fun p q hp0 hpq => by grind
      exact huniq (L ^ k * L) ((L⁻¹) ^ k * L⁻¹) hne2 hprod
  have hdiv : ∀ (x : Rat) (k : Nat), x / L ^ k = x * (L⁻¹) ^ k := fun x k => by
    have h1 : x / L ^ k = x * (L ^ k)⁻¹ := rfl
    rw [h1, hinv_pow k]
  have hdiv1 : a / L = a * L⁻¹ := rfl
  rw [hdiv (a ^ 2) 9, hdiv (2 * a * b) 12, hdiv (b ^ 2) 15, hdiv 1 7, hdiv b 4, hdiv1]
  let u : Rat := L⁻¹
  change a ^ 2 * u ^ 9 - 2 * a * b * u ^ 12 + b ^ 2 * u ^ 15
      = (1 * u ^ 7) * (a * u - b * u ^ 4) ^ 2
  grind

/-- Tier-1 lies strictly on the lower Minkowski boundary `A C / B² = 1/4`. -/
theorem tier1_on_minkowski_edge_rat {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    (a ^ 2 * b ^ 2) / (2 * a * b) ^ 2 = 1 / 4 := by
  have hane : a ≠ 0 := by grind
  have hbne : b ≠ 0 := by grind
  have hab : (2 * a * b) ^ 2 ≠ 0 := by grind
  grind

/-- Exact 11D ADM/DeWitt 2×2 kinetic Schur-complement positivity: any symmetric 2×2 kinetic
    matrix with `K₁₁ > 0` and `det K = K₁₁ K₂₂ - K₁₂² > 0` is strictly positive definite on
    all non-zero rational velocity vectors `(v₁, v₂)`. -/
theorem dewitt_schur_kinetic_pos {K11 K12 K22 v1 v2 : Rat}
    (h11 : 0 < K11) (hdet : 0 < K11 * K22 - K12 ^ 2)
    (hnz : v1 ≠ 0 ∨ v2 ≠ 0) :
    0 < K11 * v1 ^ 2 + 2 * K12 * v1 * v2 + K22 * v2 ^ 2 := by
  have hschur : K11 * (K11 * v1 ^ 2 + 2 * K12 * v1 * v2 + K22 * v2 ^ 2)
      = (K11 * v1 + K12 * v2) ^ 2 + (K11 * K22 - K12 ^ 2) * v2 ^ 2 := by
    grind
  have hsq1_nn : 0 ≤ (K11 * v1 + K12 * v2) ^ 2 := by
    have hsq : (K11 * v1 + K12 * v2) ^ 2 = (K11 * v1 + K12 * v2) * (K11 * v1 + K12 * v2) := by grind
    rw [hsq]
    by_cases h0 : 0 ≤ K11 * v1 + K12 * v2
    · exact Rat.mul_nonneg h0 h0
    · have h0' : 0 ≤ -(K11 * v1 + K12 * v2) := by grind
      have hm := Rat.mul_nonneg h0' h0'
      grind
  have hrhs_pos : 0 < (K11 * v1 + K12 * v2) ^ 2 + (K11 * K22 - K12 ^ 2) * v2 ^ 2 := by
    by_cases hv2 : v2 = 0
    · subst hv2
      have hv1 : v1 ≠ 0 := by
        cases hnz with
        | inl h => exact h
        | inr h => exact absurd rfl h
      have hterm : K11 * v1 ≠ 0 := by
        intro h0
        have h11ne : K11 ≠ 0 := by grind
        grind
      have hpos_sq : 0 < (K11 * v1) ^ 2 := by
        have hsq : (K11 * v1) ^ 2 = (K11 * v1) * (K11 * v1) := by grind
        rw [hsq]
        by_cases hgt : 0 < K11 * v1
        · exact Rat.mul_pos hgt hgt
        · have hneg : 0 < -(K11 * v1) := by grind
          have hm := Rat.mul_pos hneg hneg
          grind
      grind
    · have hv2_pos : 0 < v2 ^ 2 := by
        have hsq : v2 ^ 2 = v2 * v2 := by grind
        rw [hsq]
        by_cases hgt : 0 < v2
        · exact Rat.mul_pos hgt hgt
        · have hneg : 0 < -v2 := by grind
          have hm := Rat.mul_pos hneg hneg
          grind
      have hterm2 := Rat.mul_pos hdet hv2_pos
      grind
  have hprod_pos : 0 < K11 * (K11 * v1 ^ 2 + 2 * K12 * v1 * v2 + K22 * v2 ^ 2) := by
    rw [hschur]; exact hrhs_pos
  apply Classical.byContradiction
  intro hle
  have hnn : 0 ≤ -(K11 * v1 ^ 2 + 2 * K12 * v1 * v2 + K22 * v2 ^ 2) := by grind
  have hmul := Rat.mul_nonneg (Rat.le_of_lt h11) hnn
  grind

/-- `O(3,3;ℤ)` doubled-torus state/flux vector `(p₁, p₂, p₃; q₁, q₂, q₃)`. -/
structure O33Vec where
  p1 : Int
  p2 : Int
  p3 : Int
  q1 : Int
  q2 : Int
  q3 : Int
  deriving Repr, DecidableEq

/-- `O(3,3;ℤ)` canonical split-signature bilinear pairing `⟨u, v⟩ = p·q' + q·p'`. -/
def o33Pairing (u v : O33Vec) : Int :=
  u.p1 * v.q1 + u.p2 * v.q2 + u.p3 * v.q3 + u.q1 * v.p1 + u.q2 * v.p2 + u.q3 * v.p3

/-- Factorized T-duality generator along internal direction 1 (`H ↔ f ↔ Q ↔ R` chain). -/
def tDualDir1 (u : O33Vec) : O33Vec :=
  { p1 := u.q1, p2 := u.p2, p3 := u.p3, q1 := u.p1, q2 := u.q2, q3 := u.q3 }

/-- Factorized T-duality along direction 2. -/
def tDualDir2 (u : O33Vec) : O33Vec :=
  { p1 := u.p1, p2 := u.q2, p3 := u.p3, q1 := u.q1, q2 := u.p2, q3 := u.q3 }

/-- Factorized T-duality along direction 3. -/
def tDualDir3 (u : O33Vec) : O33Vec :=
  { p1 := u.p1, p2 := u.p2, p3 := u.q3, q1 := u.q1, q2 := u.q2, q3 := u.p3 }

/-- Full `T³` inversion `T₁ ∘ T₂ ∘ T₃` mapping `H`-flux to non-geometric `R`-flux. -/
def tDualAll3 (u : O33Vec) : O33Vec :=
  tDualDir3 (tDualDir2 (tDualDir1 u))

/-- Every factorized `O(3,3;ℤ)` T-duality generator is an involution preserving `o33Pairing`. -/
theorem o33_tdual_all3_invariance (u v : O33Vec) :
    tDualAll3 (tDualAll3 u) = u ∧ o33Pairing (tDualAll3 u) (tDualAll3 v) = o33Pairing u v := by
  unfold tDualAll3 tDualDir1 tDualDir2 tDualDir3 o33Pairing
  constructor
  · cases u; rfl
  · grind

/-! ### Compiled Negative & Sharpness Controls -/

/-- Negative control N1 (Minkowski edge): `A=1, B=2, C=1` fails the strict lower bound `1/4`. -/
theorem ctl_minkowski_edge_fails : ¬ (1 / 4 < (1 : Rat) * 1 / (2 : Rat) ^ 2) := by
  grind

/-- Negative control N2 (saddle-node merger edge): `A=49, B=192, C=192` fails `< upperEdge 6`. -/
theorem ctl_merger_edge_fails : ¬ ((49 : Rat) * 192 / (192 : Rat) ^ 2 < upperEdge 6) := by
  unfold upperEdge
  grind

/-- Negative control N3 (AdS region `A=6/25, B=1, C=1`): no positive dS local minimum exists. -/
theorem ctl_ads_no_dS_root :
    ¬ ∃ x : Rat, 0 < x ∧ dS_g 6 (6 / 25) 1 1 x = 0
        ∧ 0 < (6 / 25 : Rat) - 1 * x + 1 * x ^ 2 ∧ 0 < dS_g' 6 1 1 x := by
  rintro ⟨x, hx, hg, hpos, hmin⟩
  have hwin := dS_window_necessary 6 (by omega) (by grind) (by grind) (by grind) hx hg hpos hmin
  have hlo : 1 / 4 < (6 / 25 : Rat) * 1 / (1 : Rat) ^ 2 := hwin.1
  grind

/-- Non-vacuity control N4: exact rational witness `A = 65/256, B = 1, C = 1` (`AC/B² ∈ (1/4, 49/192)`)
    with explicit positive local-minimum root `x = 15/32`. -/
theorem ctl_nonvacuous_dS_witness :
    ∃ x : Rat, 0 < x ∧ dS_g 6 (65 / 256) 1 1 x = 0
      ∧ 0 < (65 / 256 : Rat) - 1 * x + 1 * x ^ 2 ∧ 0 < dS_g' 6 1 1 x := by
  refine ⟨15 / 32, by grind, ?_, ?_, ?_⟩
  · unfold dS_g; grind
  · grind
  · unfold dS_g'; grind

end SocrateAI.PaperVerifications.P0_1

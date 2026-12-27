import StringTheoryFoundation.Duality.DualScale
import StringTheoryFoundation.Duality.T_Duality
import StringTheoryFoundation.StringTheory.K3xT2
import DualScaleM24Formalization.DualScale.EffectiveMetric
import PaperVerifications.P0_1_DeSitterWindow
import PaperVerifications.P0_3_FrustratedLatticeCasimir

/-!
# Frustrated Optimization × Baby-World `K3 × T²`: Exact Dual-Scale Algebraic Bridge

**Unified Sources:**
- `StringTheoryFoundation.Duality.DualScale`, `T_Duality`, `StringTheoryFoundation.StringTheory.K3xT2`
- `DualScaleM24Formalization.DualScale.EffectiveMetric`
- `SocrateAI-Scientific-FrustratedMatter` (`FOUNDATIONS.md`: self-dual two-scale Gaussian
  `f_a`, 3D Bain arc `BCT(τ)* ≅ BCT(2/τ)`, isodual `m.c.c.` fixed point `τ² = 2`)
- `PaperVerifications.P0_1_DeSitterWindow` & `PaperVerifications.P0_3_FrustratedLatticeCasimir`

## Mathematical Core
Unifies two dual-scale frustrated systems under a single exact rational algebraic framework:
- **System 1 (`FrustratedMatter`, `λ = 2`):** 3D BCT Bain-path parameter `τ = (c/a)² > 0`,
  dual involution `σ₂(τ) = 2 / τ`, direct vs dual lattice minimal norms competing along
  `τ ∈ [1, 2]`, unique self-dual fixed point `τ² = 2` (`m.c.c.`, `c/a = 2^{1/4}`).
- **System 2 (`Baby-World K3 × T²`, `λ = 1`):** Closed-string `T²` compactification modulus
  `u = R² / α' > 0`, Buscher T-duality involution `σ₁(u) = 1 / u`, Kaluza–Klein momentum
  `M²_KK = n² / u` competing against string winding `M²_wind = w² u`, unique self-dual
  fixed point `u = 1` (`R = √α'`) maximizing the lightest-state gap `min(u, 1/u)` and
  minimizing the dual-scale effective energy `E_1(u) = u + 1/u ≥ 2`.
- **Three-Term de Sitter Uplift (`P0-1`):** Coupling a frustrated self-dual compromise
  with a higher-order flux/Casimir stabilization term yields a positive local minimum iff
  `1/4 < A C / B² < upperEdge m`.

## Honest Epistemic Caveat (Rule 6)
This module proves an **exact structural and algebraic correspondence** between the
duality involution `u ↦ λ/u`, AM-GM frustration energy `u + λ/u`, and conical max-min
extremum in 3D Bain-path lattices (`λ = 2`) and `T² ⊂ K3 × T²` closed-string spectra (`λ = 1`).
It does **not** claim a physical equivalence between condensed-matter lattice thermodynamics
and 10D/11D quantum gravity; dynamical relaxation and full EFT stability are tested
separately via executed numerical experiments (`rusty-SUNDIALS` + 200-bit Arb).
-/

namespace SocrateAI.PaperVerifications.FrustratedK3T2Bridge

open StringTheory.Foundation.Duality.T_Duality
open StringTheory.Foundation.StringTheory.K3xT2
open SocrateAI.PaperVerifications.P0_1
open SocrateAI.PaperVerifications.P0_3

/-- Universal dual-scale involution `σ_λ(u) = λ / u` (`λ = 1` for `T²` T-duality; `λ = 2` for 3D Bain path). -/
def dualScaleInv (lam u : Rat) : Rat :=
  lam / u

/-- Two-scale frustrated energy envelope `E_λ(u) = u + λ / u` (competing direct/dual or winding/momentum scales). -/
def frustratedEnergy (lam u : Rat) : Rat :=
  u + lam / u

/-- Lightest-mode / dual-norm conical max-min objective `G_λ(u) = min(u, λ / u)`. -/
def maxMinGap (lam u : Rat) : Rat :=
  min u (lam / u)

/-- Closed-string squared mass on a `T²` cycle of squared radius `u = R²/α' > 0`
    for KK momentum `n` and winding `w`: `M²(n, w; u) = n² / u + w² u`. -/
def closedStringMassSq (s : CircleState) (u : Rat) : Rat :=
  ((s.n : Rat) ^ 2) / u + ((s.w : Rat) ^ 2) * u

/-- Universal duality involution: `σ_λ(σ_λ(u)) = u` for all `λ > 0` and `u > 0`. -/
theorem dualScaleInv_involutive {lam u : Rat} (hlam : 0 < lam) (hu : 0 < u) :
    dualScaleInv lam (dualScaleInv lam u) = u := by
  unfold dualScaleInv
  have h1 : lam ≠ 0 := by grind
  have h2 : u ≠ 0 := by grind
  grind

/-- Exact frustrated-energy square completion:
    `(u + λ / u)² - 4 λ = (u - λ / u)² ≥ 0` for all `λ > 0, u > 0`. -/
theorem frustratedEnergy_sq_excess {lam u : Rat} (hlam : 0 < lam) (hu : 0 < u) :
    (frustratedEnergy lam u) ^ 2 - 4 * lam = (u - lam / u) ^ 2
    ∧ 4 * lam ≤ (frustratedEnergy lam u) ^ 2 := by
  have _ := hlam
  unfold frustratedEnergy
  have hune : u ≠ 0 := by grind
  have hid : (u + lam / u) ^ 2 - 4 * lam = (u - lam / u) ^ 2 := by grind
  have hsq : 0 ≤ (u - lam / u) ^ 2 := by
    have heq : (u - lam / u) ^ 2 = (u - lam / u) * (u - lam / u) := by grind
    rw [heq]
    by_cases h0 : 0 ≤ u - lam / u
    · exact Rat.mul_nonneg h0 h0
    · have h0' : 0 ≤ -(u - lam / u) := by grind
      have hm := Rat.mul_nonneg h0' h0'
      grind
  have hge : 0 ≤ (u + lam / u) ^ 2 - 4 * lam := by
    rw [hid]; exact hsq
  exact ⟨hid, by grind⟩

/-- Exact unique minimum at any rational fixed point `u₀ > 0` with `u₀² = λ`:
    `E_λ(u) ≥ E_λ(u₀)` for all `u > 0`, with strict inequality for all `u ≠ u₀`. -/
theorem frustratedEnergy_unique_min {lam u u0 : Rat}
    (hlam : 0 < lam) (hu : 0 < u) (hu0 : 0 < u0) (hfix : u0 ^ 2 = lam) :
    frustratedEnergy lam u0 ≤ frustratedEnergy lam u
    ∧ (frustratedEnergy lam u = frustratedEnergy lam u0 ↔ u = u0) := by
  have _ := hlam
  unfold frustratedEnergy
  have hune : u ≠ 0 := by grind
  have hu0ne : u0 ≠ 0 := by grind
  have hdiff : (u + lam / u) - (u0 + lam / u0) = (u - u0) ^ 2 * u⁻¹ := by
    rw [← hfix]
    grind
  have hsq_nn : 0 ≤ (u - u0) ^ 2 := by
    have heq : (u - u0) ^ 2 = (u - u0) * (u - u0) := by grind
    rw [heq]
    by_cases h0 : 0 ≤ u - u0
    · exact Rat.mul_nonneg h0 h0
    · have h0' : 0 ≤ -(u - u0) := by grind
      have hm := Rat.mul_nonneg h0' h0'
      grind
  have huinv : 0 < u⁻¹ := Rat.inv_pos.mpr hu
  have hge : 0 ≤ (u - u0) ^ 2 * u⁻¹ := Rat.mul_nonneg hsq_nn (Rat.le_of_lt huinv)
  refine ⟨by grind, ?_⟩
  constructor
  · intro heq
    have hmul0 : (u - u0) ^ 2 * u⁻¹ = 0 := by grind
    have hsq0 : (u - u0) ^ 2 = 0 := by
      have hinv_ne : u⁻¹ ≠ 0 := by grind
      grind
    apply Classical.byContradiction
    intro hne
    have hpos : 0 < (u - u0) ^ 2 := by
      have heq2 : (u - u0) ^ 2 = (u - u0) * (u - u0) := by grind
      rw [heq2]
      by_cases hgt : 0 < u - u0
      · exact Rat.mul_pos hgt hgt
      · have hneg : 0 < -(u - u0) := by grind
        have hm := Rat.mul_pos hneg hneg
        grind
    grind
  · intro heq
    subst heq; rfl

/-- Conical max-min gap bound: for ALL `λ > 0` and ALL `u > 0`,
    `(min(u, λ/u))² ≤ λ`, with equality iff `u² = λ`. -/
theorem maxMinGap_sq_le_lam {lam u : Rat} (hlam : 0 < lam) (hu : 0 < u) :
    (maxMinGap lam u) ^ 2 ≤ lam
    ∧ ((maxMinGap lam u) ^ 2 = lam ↔ u ^ 2 = lam) := by
  unfold maxMinGap
  have hune : u ≠ 0 := by grind
  have hlu_pos : 0 < lam / u := by
    have h : lam / u = lam * u⁻¹ := by grind
    rw [h]; exact Rat.mul_pos hlam (Rat.inv_pos.mpr hu)
  have hle_iff : u ≤ lam / u ↔ u ^ 2 ≤ lam := by
    have hdiff : lam / u - u = (lam - u ^ 2) * u⁻¹ := by grind
    have huinv : 0 < u⁻¹ := Rat.inv_pos.mpr hu
    constructor
    · intro hle
      apply Classical.byContradiction
      intro hgt
      have hpos := Rat.mul_pos (by grind : 0 < u ^ 2 - lam) huinv
      grind
    · intro hle
      have hnn := Rat.mul_nonneg (by grind : 0 ≤ lam - u ^ 2) (Rat.le_of_lt huinv)
      grind
  by_cases hcase : u ≤ lam / u
  · have hmin : min u (lam / u) = u := by grind
    rw [hmin]
    have hu2le : u ^ 2 ≤ lam := hle_iff.mp hcase
    exact ⟨hu2le, Iff.rfl⟩
  · have hmin : min u (lam / u) = lam / u := by grind
    rw [hmin]
    have hu2gt : lam < u ^ 2 := by
      apply Classical.byContradiction
      intro hle
      exact hcase (hle_iff.mpr (by grind))
    have hu2pos : 0 < u ^ 2 := by
      have h : u ^ 2 = u * u := by grind
      rw [h]; exact Rat.mul_pos hu hu
    have hlt : (lam / u) ^ 2 < lam := by
      have hdiff : lam - (lam / u) ^ 2 = lam * (u ^ 2 - lam) * (u ^ 2)⁻¹ := by grind
      have hpos := Rat.mul_pos (Rat.mul_pos hlam (by grind : 0 < u ^ 2 - lam)) (Rat.inv_pos.mpr hu2pos)
      grind
    refine ⟨Rat.le_of_lt hlt, ?_⟩
    constructor
    · intro heq; grind
    · intro heq; grind

/-- Exact T-duality invariance of the full closed-string spectrum on `T² ⊂ K3 × T²`:
    exchanging `(n, w) ↦ (w, n)` while inverting `u ↦ 1 / u` leaves `M²` strictly invariant. -/
theorem k3t2_closed_string_tduality_exact (s : CircleState) {u : Rat} (hu : 0 < u) :
    closedStringMassSq (tDualState s) (dualScaleInv 1 u) = closedStringMassSq s u := by
  unfold closedStringMassSq tDualState dualScaleInv
  have hune : u ≠ 0 := by grind
  grind

/-- Baby-World `K3 × T²` self-dual gap maximization (`λ = 1`):
    the lightest-state gap `min(M²(0,1;u), M²(1,0;u))` is bounded above by `1` for ALL `u > 0`,
    attaining `1` uniquely at the Buscher self-dual point `u = 1` (`R = √α'`), and every
    doubly-excited state (`n ≠ 0, w ≠ 0`) has mass squared at least `2` (equality at `n = w = 1`, `u = 1`). -/
theorem k3t2_self_dual_frustration_bound {u : Rat} (hu : 0 < u) :
    maxMinGap 1 u ≤ 1
    ∧ (maxMinGap 1 u = 1 ↔ u = 1)
    ∧ ∀ (n w : Int), n ≠ 0 → w ≠ 0 → 2 ≤ closedStringMassSq ⟨n, w⟩ u := by
  have hgap := maxMinGap_sq_le_lam (lam := 1) (u := u) (by grind) hu
  have h1u_pos : 0 < 1 / u := by
    have h : (1 : Rat) / u = 1 * u⁻¹ := by grind
    rw [h]; exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr hu)
  have hmg_pos : 0 < maxMinGap 1 u := by
    unfold maxMinGap; grind
  have hle1 : maxMinGap 1 u ≤ 1 := by
    apply Classical.byContradiction
    intro hgt
    have hsq : 1 < (maxMinGap 1 u) ^ 2 := by
      have hdiff : (maxMinGap 1 u) ^ 2 - 1 = (maxMinGap 1 u - 1) * (maxMinGap 1 u + 1) := by grind
      have hpos := Rat.mul_pos (by grind : 0 < maxMinGap 1 u - 1) (by grind : 0 < maxMinGap 1 u + 1)
      grind
    have hbound := hgap.1
    grind
  refine ⟨hle1, ?_, ?_⟩
  · constructor
    · intro heq
      have hsq1 : (maxMinGap 1 u) ^ 2 = 1 := by rw [heq]; grind
      have hu2 : u ^ 2 = 1 := hgap.2.mp hsq1
      have hfac : (u - 1) * (u + 1) = 0 := by grind
      have hu1pos : u + 1 ≠ 0 := by grind
      grind
    · intro hu1
      subst hu1
      unfold maxMinGap
      grind
  · intro n w hn hw
    unfold closedStringMassSq
    have hint_sq_ge1 : ∀ k : Int, k ≠ 0 → (1 : Rat) ≤ (k : Rat) ^ 2 := fun k hk => by
      by_cases hpos : 0 < k
      · have h1 : (1 : Int) ≤ k := by omega
        have hr : (1 : Rat) ≤ (k : Rat) := by exact_mod_cast h1
        have hmul := Rat.mul_nonneg (by grind : 0 ≤ (k : Rat) - 1) (by grind : 0 ≤ (k : Rat) + 1)
        grind
      · have h1 : k ≤ (-1 : Int) := by omega
        have hr : (k : Rat) ≤ ((-1 : Int) : Rat) := by exact_mod_cast h1
        have hmul := Rat.mul_nonneg (by grind : 0 ≤ -(k : Rat) - 1) (by grind : 0 ≤ -(k : Rat) + 1)
        grind
    have hn1 : (1 : Rat) ≤ (n : Rat) ^ 2 := hint_sq_ge1 n hn
    have hw1 : (1 : Rat) ≤ (w : Rat) ^ 2 := hint_sq_ge1 w hw
    have hterm1 : 1 / u ≤ (n : Rat) ^ 2 / u := by
      have hdiff : (n : Rat) ^ 2 / u - 1 / u = ((n : Rat) ^ 2 - 1) * u⁻¹ := by grind
      have hnn := Rat.mul_nonneg (by grind : 0 ≤ (n : Rat) ^ 2 - 1) (Rat.le_of_lt (Rat.inv_pos.mpr hu))
      grind
    have hterm2 : u ≤ (w : Rat) ^ 2 * u := by
      have hdiff : (w : Rat) ^ 2 * u - u = ((w : Rat) ^ 2 - 1) * u := by grind
      have hnn := Rat.mul_nonneg (by grind : 0 ≤ (w : Rat) ^ 2 - 1) (Rat.le_of_lt hu)
      grind
    have hmin2 := (frustratedEnergy_unique_min (lam := 1) (u := u) (u0 := 1)
                    (by grind) hu (by grind) (by grind)).1
    unfold frustratedEnergy at hmin2
    grind

/-- Unified structural correspondence theorem bridging:
    (1) `K3 × T²` compactification invariants (`dim = 6`, `χ(K3 × T²) = 0`, `λ = 1` T-duality),
    (2) 3D Bain-path `FrustratedMatter` (`λ = 2` unimodular dual isometry `BCT(τ)* ≅ BCT(2/τ)`),
    (3) the three-term de Sitter window (`P0-1`, `upperEdge 6 = 49/192`, width `1/192`). -/
theorem frustrated_k3t2_unified_bridge {u tau : Rat} (hu : 0 < u) (htau : 0 < tau) :
    dimRealK3xT2 = 6
    ∧ (maxMinGap 1 u) ^ 2 ≤ 1
    ∧ (maxMinGap 2 tau) ^ 2 ≤ 2
    ∧ mul3 (mul3 bainDualU (bctGramInv tau)) (transpose3 bainDualU) = scale3 2 (bctGram (2 / tau))
    ∧ upperEdge 6 - 1 / 4 = 1 / 192 := by
  refine ⟨dim_real_k3xt2_is_6,
          (maxMinGap_sq_le_lam (by grind) hu).1,
          (maxMinGap_sq_le_lam (by grind) htau).1,
          bct_exact_dual_isometry tau (by grind),
          ?_⟩
  rw [upperEdge_six]
  grind

/-! ### Compiled Negative & Sharpness Controls -/

/-- Negative control N1: away from the self-dual point (`u = 2 ≠ 1`), the `K3 × T²` spectral
    gap strictly drops below `1` and the frustrated energy strictly exceeds `2`. -/
theorem ctl_k3t2_away_from_selfdual_suboptimal :
    maxMinGap 1 2 < 1 ∧ 2 < frustratedEnergy 1 2 := by
  unfold maxMinGap frustratedEnergy
  have hmin : min (2 : Rat) (1 / 2) = 1 / 2 := by
    rw [Rat.min_def]; rw [if_neg (by grind)]
  rw [hmin]
  grind

/-- Negative control N2: at both BCC (`τ = 1`) and FCC (`τ = 2`), the Bain duality gap squared
    is strictly below the `m.c.c.` ceiling `2`. -/
theorem ctl_bain_bcc_fcc_below_mcc_ceiling :
    (maxMinGap 2 1) ^ 2 < 2 ∧ (maxMinGap 2 2) ^ 2 < 2 := by
  unfold maxMinGap
  have h1 : min (1 : Rat) (2 / 1) = 1 := by
    rw [Rat.min_def]; rw [if_pos (by grind)]
  have h2 : min (2 : Rat) (2 / 2) = 1 := by
    rw [Rat.min_def]; rw [if_neg (by grind)]; grind
  rw [h1, h2]
  grind

/-- Negative control N3 (necessity of two-scale frustration): if the dual scale is switched off
    (`λ = 0`), `frustratedEnergy 0 u = u` has NO positive lower bound (runaway collapse to `0`). -/
theorem ctl_unfrustrated_single_scale_collapses :
    ∀ eps : Rat, 0 < eps → ∃ u : Rat, 0 < u ∧ frustratedEnergy 0 u < eps := by
  intro eps heps
  refine ⟨eps / 2, ?_, ?_⟩
  · have h : eps / 2 = eps * (2 : Rat)⁻¹ := by grind
    rw [h]; exact Rat.mul_pos heps (by grind)
  · unfold frustratedEnergy
    grind

end SocrateAI.PaperVerifications.FrustratedK3T2Bridge

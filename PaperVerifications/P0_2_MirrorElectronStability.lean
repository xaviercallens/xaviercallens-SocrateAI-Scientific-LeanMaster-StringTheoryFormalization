/-!
# P0-2 (`arXiv:2502.14981`): Mirror-Electron Stability, Charge-2 Protection & Gravity-Induced ΔL'=2 Oscillation

**Paper:** R. N. Mohapatra, N. Okada, *Mirror Dark Matter with Massive Mirror Photon*,
`arXiv:2502.14981` (Feb 2025); independent V2 verification reports `V2_REPORT_SYM1.md`,
`V2_REPORT_NOTE1.md`, and `NOTE_AUTEURS_v2_2026-12-22.md`.

## Scope (Mathlib-Free Lean 4.33.1 Core)
Exact integer `U(1)'` electric-charge and `ℤ₄` lepton-number bookkeeping in units of
`3 × Q'` (`e' = -3`, `ν' = 0`, `u' = +2`, `d' = -1`). A mirror Higgs scalar `S` of charge `N`
(`3 N` in these units) acquires a VEV breaking `U(1)'` and giving the mirror photon a mass.
Operators contain `a ≥ 0` copies of `S` and `b ≥ 0` copies of `S*`.

## Caveats (Rule 6)
This module formalizes exact gauge-charge and discrete lepton-number selection rules only.
It does **not** formalize RG dynamics, chirality/Lorentz contractions, cosmological relic
abundances, or direct-detection limits (which are audited separately in `V2_REPORT_MIR4b_PHM1.md`
and `V2_REPORT_NOTE1.md`).
-/

namespace SocrateAI.PaperVerifications.P0_2

/-- After a mirror scalar `S` of charge `N` (`3 N` in units of `1/3`) gets a VEV,
    an effective operator whose remaining fields carry total charge `q` is gauge-allowed
    iff `q + 3 N (a - b) = 0` for some `a, b ≥ 0`. -/
def Allowed (N q : Int) : Prop :=
  ∃ a b : Int, 0 ≤ a ∧ 0 ≤ b ∧ q + (3 * N) * (a - b) = 0

/-- Lepton number modulo 4 (`Φ` carries `-2`, `S` carries `0`).
    `l` is the net lepton number of the non-`Φ` fields; `c, d` count copies of `Φ, Φ*`. -/
def LeptonOK (l c d : Int) : Prop :=
  (l - 2 * (c - d)) % 4 = 0

/-- `N = 1` (the charge-1 scalar `η'` of `arXiv:2502.14981`): single mirror-electron decay
    `e' → ν' + A'_L` (neutral final state) is permitted by `U(1)'` charge conservation. -/
theorem charge1_opens_decay : Allowed 1 (-3) := by
  exact ⟨1, 0, by omega, by omega, by omega⟩

/-- `N = 2` (charge-2 scalar `k'` remedy): for ANY final state of total charge `S` with
    `S % 6 = 0` (including all neutral mirror-photon / neutrino / visible states),
    single `e'` decay is strictly forbidden at ALL operator dimensions. -/
theorem charge2_closes_decay (S : Int) (hS : S % 6 = 0) : ¬ Allowed 2 (-3 - S) := by
  rintro ⟨a, b, _, _, h⟩
  omega

/-- Generalization of charge-2 protection: ANY odd number `2k + 1` of mirror electrons
    cannot decay to any state of total charge `S` with `S % 6 = 0`. -/
theorem charge2_closes_odd_electron_decay (k S : Int) (hS : S % 6 = 0) :
    ¬ Allowed 2 (-(6 * k + 3) - S) := by
  rintro ⟨a, b, _, _, h⟩
  omega

/-- Charge-2 `k'` STILL permits `ΔQ' = 0` pair disappearance / `e' e' ↔ vac` (`ΔL' = 2`
    Planck-suppressed Majorana oscillation `(k'* / M_Pl) e'_R e'_R`) by gauge charge alone. -/
theorem charge2_allows_pair_oscillation : Allowed 2 (-6) := by
  exact ⟨1, 0, by omega, by omega, by omega⟩

/-- Universally quantified `U(1)'` residual `ℤ₂` parity theorem for `N = 2`:
    a charge `q` is compensable by `k'` iff `6 ∣ q`. -/
theorem charge2_allowed_iff_dvd6 (q : Int) : Allowed 2 q ↔ q % 6 = 0 := by
  constructor
  · rintro ⟨a, b, _, _, h⟩
    omega
  · intro hq
    by_cases h0 : 0 ≤ q
    · exact ⟨0, q / 6, by omega, by omega, by omega⟩
    · exact ⟨(-q) / 6, 0, by omega, by omega, by omega⟩

/-- Without `Φ` insertions (`c = d = 0`), the `ΔL' = 2` Majorana operator `e' e'` is forbidden
    by residual `ℤ₄` lepton parity. -/
theorem no_majorana_without_Phi : ¬ LeptonOK 2 0 0 := by
  unfold LeptonOK
  omega

/-- A single `Φ` insertion (`c = 1, d = 0`) opens the `ΔL' = 2` operator. -/
theorem majorana_with_one_Phi : LeptonOK 2 1 0 := by
  unfold LeptonOK
  omega

/-- Exact universal characterization: `e' e'` with `(c, d)` insertions of `(Φ, Φ*)`
    is lepton-parity allowed iff `c - d` is odd. -/
theorem majorana_iff_odd_Phi (c d : Int) : LeptonOK 2 c d ↔ (c - d) % 2 = 1 := by
  unfold LeptonOK
  omega

/-! ### Compiled Negative & Sharpness Controls -/

/-- Sharpness control N1: if the final state carries odd charge `S = -3` (e.g. another
    charged mirror fermion lighter than `e'`), `N = 2` DOES allow the transition — proving
    the spectrum hypothesis `S % 6 = 0` is non-vacuous and physically required. -/
theorem ctl_odd_final_state_allowed : Allowed 2 (-3 - (-3)) := by
  exact ⟨0, 0, by omega, by omega, by omega⟩

/-- Control N2: `N = 3` also blocks single `e' → neutral` decay (`-3` not divisible by `9`),
    while allowing three-electron transitions `3 e' → neutral` (`q = -9`). -/
theorem ctl_charge3_blocks_single_allows_triple :
    ¬ Allowed 3 (-3) ∧ Allowed 3 (-9) := by
  refine ⟨?_, ⟨1, 0, by omega, by omega, by omega⟩⟩
  rintro ⟨a, b, _, _, h⟩
  omega

end SocrateAI.PaperVerifications.P0_2

import Mathlib

open Matrix
open scoped ComplexOrder

/-- A POVM on `ℂ^d` with outcome set `ι`: positive semidefinite effects summing to `I`. -/
def IsPOVM {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
    (M : ι → Matrix d d ℂ) : Prop :=
  (∀ o, (M o).PosSemidef) ∧ ∑ o, M o = 1

/-- `⟨v| A |v⟩` (real part; real anyway for positive semidefinite `A`). -/
noncomputable def expect {d : Type} [Fintype d] (v : d → ℂ) (A : Matrix d d ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

/-- Success probability `∑_i η_i ⟨φ_i|M_i|φ_i⟩`. -/
noncomputable def succProb {m : ℕ} {d : Type} [Fintype d] (η : Fin m → ℝ)
    (φ : Fin m → d → ℂ) (M : Fin m → Matrix d d ℂ) : ℝ :=
  ∑ i, η i * expect (φ i) (M i)

/-- Optimal minimum-error success: the maximum over all POVMs. -/
noncomputable def optSucc {m : ℕ} {d : Type} [Fintype d] [DecidableEq d] (η : Fin m → ℝ)
    (φ : Fin m → d → ℂ) : ℝ :=
  sSup {s | ∃ M : Fin m → Matrix d d ℂ, IsPOVM M ∧ s = succProb η φ M}

/-- `F_n(c) = (√(1+(n-1)c) + (n-1)√(1-c))² / n²` (eq. (f) of the note). -/
noncomputable def Fn (n : ℕ) (c : ℝ) : ℝ :=
  (Real.sqrt (1 + ((n : ℝ) - 1) * c) + ((n : ℝ) - 1) * Real.sqrt (1 - c)) ^ 2 / (n : ℝ) ^ 2

/-- Lemma (symmetric): `n` equiprobable normalized pure states with Gram matrix
`(1-c)I + cJ` have optimal success `F_n(c)`; `F_n` is nonincreasing on `[0,1]`. -/
def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, ∀ (d : Type) [Fintype d] [DecidableEq d] (φ : Fin n → d → ℂ),
    (∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else (c : ℂ)) →
    optSucc (fun _ => (1 : ℝ) / n) φ = Fn n c) ∧
  (∀ n : ℕ, 1 ≤ n → AntitoneOn (Fn n) (Set.Icc 0 1))

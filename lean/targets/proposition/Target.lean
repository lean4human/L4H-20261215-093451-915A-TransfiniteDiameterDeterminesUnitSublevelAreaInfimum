import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Definitions adapted from FormalConjectures/ErdosProblems/1040.lean at
67366c3b4d36ce9b35749d86705b98773aead324. This file renames the definitions
and supplies a standalone Mathlib target.
-/

open Filter MeasureTheory
open scoped BigOperators ENNReal

/-- Each pair of distinct indices is counted once. -/
def EHP1040.indexPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun ij => ij.1 < ij.2

/-- The geometric mean of pairwise distances. Only orders at least two affect the limit. -/
noncomputable def EHP1040.vandermondeRoot (n : ℕ) (z : Fin n → ℂ) : ENNReal :=
  ENNReal.rpow
    (∏ ij ∈ EHP1040.indexPairs n, ENNReal.ofReal (dist (z ij.1) (z ij.2)))
    ((n.choose 2 : ℝ)⁻¹)

/-- The extended supremum over all configurations of n points in F. -/
noncomputable def EHP1040.diameterAt (n : ℕ) (F : Set ℂ) : ENNReal :=
  ⨆ z : Fin n → ℂ, ⨆ (_ : ∀ i, z i ∈ F), EHP1040.vandermondeRoot n z

/-- The finite diameters decrease from order two, so their limsup is their limit. -/
noncomputable def EHP1040.transfiniteDiameter (F : Set ℂ) : ENNReal :=
  limsup (fun n => EHP1040.diameterAt n F) atTop

/-- A list records roots with multiplicity. -/
def EHP1040.rootProduct (roots : List ℂ) (z : ℂ) : ℂ :=
  (roots.map fun r => z - r).prod

/-- The infimum of planar areas of strict unit sublevel sets for positive degrees. -/
noncomputable def EHP1040.polynomialSublevelInfimum (F : Set ℂ) : ENNReal :=
  ⨅ roots : {l : List ℂ // l ≠ [] ∧ ∀ z ∈ l, z ∈ F},
    volume {z : ℂ | ‖EHP1040.rootProduct roots.1 z‖ < 1}

/-- Problem 4, first question. -/
def wishpool_target_prop : Prop :=
  ∀ F G : Set ℂ, IsClosed F → F.Infinite → IsClosed G → G.Infinite →
    EHP1040.transfiniteDiameter F = EHP1040.transfiniteDiameter G →
      EHP1040.polynomialSublevelInfimum F = EHP1040.polynomialSublevelInfimum G

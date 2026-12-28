#!/usr/bin/env bash
# The four reference definitions and statement are from
# https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/96.lean
# Copyright 2026 The Formal Conjectures Authors. Apache-2.0, see ../Sidon/LICENSE.
# Complete original file SHA-256 be2634faaa2ac7f6b5a012a69ed3a583f893ab2a09d0be14b1fa258864b89fe1
# Adaptation: import the proved theorem, use a fresh namespace,
# omit catalogue metadata, and apply the proof directly to the reference type.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH LEAN_SRC_PATH
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Audit

open MeasureTheory
namespace ReferenceGreen96

-- The reference uses the old unqualified name for AddCircle.fourierCoeff.
set_option linter.deprecated false in
def fourierAlgebra (Λ : Set ℤ) : Set (Λ → ℂ) :=
  {g | ∃ f : AddCircle (1 : ℝ) → ℂ, Integrable f AddCircle.haarAddCircle ∧
    ∀ l : Λ, g l = fourierCoeff f (l : ℤ)}

def IsSidon (Λ : Set ℤ) : Prop :=
  fourierAlgebra Λ = {g : Λ → ℂ | Filter.Tendsto g Filter.cofinite (nhds 0)}

def Operates (Λ : Set ℤ) (F : ℝ → ℂ) : Prop :=
  ∀ φ ∈ fourierAlgebra Λ, (∀ l, (φ l).im = 0) →
    (fun l => F (φ l).re) ∈ fourierAlgebra Λ

def IsSetOfAnalyticity (Λ : Set ℤ) : Prop :=
  ∀ F : ℝ → ℂ, Operates Λ F → AnalyticAt ℝ F 0

theorem green_96 : ∀ Λ : Set ℤ, IsSidon Λ ∨ IsSetOfAnalyticity Λ :=
  Green96.green_96

#print axioms ReferenceGreen96.green_96
end ReferenceGreen96
LEAN
echo "The formal-conjectures reference statement accepts Green96.green_96 directly."

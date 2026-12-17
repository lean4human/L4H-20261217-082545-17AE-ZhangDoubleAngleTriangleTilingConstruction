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

The tiling predicate adapts Erdos634.Triangle.IsCongruentTriangleTileable
from Formal Conjectures (commit 9bc65daced6ad17f08f3fada894af359ce75c38b),
via the frozen equilateral side-120 target. This adaptation specifies the
ordered sides of the outer triangle and the side lengths of the common tile.
This file reuses those geometry predicates from the frozen Conjecture 4 target.
-/

private abbrev E634Triangle := Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))

private def E634SideLengths (triangle : E634Triangle) : Multiset ℝ :=
  {dist (triangle.points 0) (triangle.points 1),
   dist (triangle.points 1) (triangle.points 2),
   dist (triangle.points 2) (triangle.points 0)}

/-- Vertices 0, 1, and 2 carry the angles twice alpha, twice beta, and alpha plus beta. -/
private def E634HasDoubleAngleSides (outer : E634Triangle) (a b c : ℕ) : Prop :=
  ∃ scale : ℝ, 0 < scale ∧
    dist (outer.points 1) (outer.points 2) = scale * (a : ℝ) * ((a : ℝ) + 2 * (b : ℝ)) ∧
    dist (outer.points 2) (outer.points 0) = scale * (b : ℝ) * ((b : ℝ) + 2 * (a : ℝ)) ∧
    dist (outer.points 0) (outer.points 1) = scale * (c : ℝ) ^ 2

private def E634IsTilingBy (outer : E634Triangle) (tiles : Finset E634Triangle)
    (a b c : ℕ) : Prop :=
  (∀ tile ∈ tiles, E634SideLengths tile = ({(a : ℝ), (b : ℝ), (c : ℝ)} : Multiset ℝ)) ∧
  (∀ first ∈ tiles, ∀ second ∈ tiles,
    first ≠ second → first.interior ∩ second.interior = ∅) ∧
  (⋃ tile ∈ tiles, tile.closedInterior) = outer.closedInterior

/-- Yan X Zhang's Theorem 7, arXiv:2512.22696v4, Section 4, page 9. -/
def wishpool_target_prop : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
    c ^ 2 = a ^ 2 + b ^ 2 + a * b →
    ∀ m : ℤ, (b : ℤ) * (c : ℤ) - (c : ℤ) - (b : ℤ) < m →
      ∃ (outer : E634Triangle) (tiles : Finset E634Triangle),
        E634HasDoubleAngleSides outer a b c ∧
        (tiles.card : ℤ) = ((b : ℤ) + 2 * (a : ℤ)) * ((a : ℤ) + 2 * (b : ℤ)) * m ^ 2 ∧
        E634IsTilingBy outer tiles a b c

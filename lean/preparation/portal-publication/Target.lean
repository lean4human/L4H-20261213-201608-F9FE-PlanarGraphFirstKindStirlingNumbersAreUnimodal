import Mathlib

open scoped Classical

/-- A plane drawing assigns distinct vertex positions and disjoint edge interiors. -/
def graphicalStirlingPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ pos : Fin n → ℝ × ℝ,
    ∃ arc : Fin n → Fin n → ℝ → ℝ × ℝ,
      Function.Injective pos ∧
      (∀ u v, u < v → G.Adj u v →
        ContinuousOn (arc u v) (Set.Icc 0 1) ∧
        Set.InjOn (arc u v) (Set.Icc 0 1) ∧
        arc u v 0 = pos u ∧ arc u v 1 = pos v ∧
        (∀ w t, t ∈ Set.Ioo (0 : ℝ) 1 → arc u v t ≠ pos w)) ∧
      (∀ u v x y, u < v → x < y → G.Adj u v → G.Adj x y →
        (u ≠ x ∨ v ≠ y) →
        Disjoint (arc u v '' Set.Ioo 0 1) (arc x y '' Set.Ioo 0 1))

def graphicalStirlingSupported {n : ℕ} (G : SimpleGraph (Fin n))
    (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ v, p v ≠ v → G.Adj v (p v)

noncomputable def graphicalStirlingPermutations {n : ℕ} (G : SimpleGraph (Fin n))
    (k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p => graphicalStirlingSupported G p ∧ p.partition.parts.card = k

noncomputable def graphicalStirlingOrdinaryCount {n : ℕ} (G : SimpleGraph (Fin n))
    (k : ℕ) : ℕ :=
  (graphicalStirlingPermutations G k).card

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n → graphicalStirlingPlanar G →
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ ≤ n ∧
      (∀ k : ℕ, 1 ≤ k → k < k₀ →
        graphicalStirlingOrdinaryCount G k ≤ graphicalStirlingOrdinaryCount G (k + 1)) ∧
      (∀ k : ℕ, k₀ ≤ k → k < n →
        graphicalStirlingOrdinaryCount G (k + 1) ≤ graphicalStirlingOrdinaryCount G k)

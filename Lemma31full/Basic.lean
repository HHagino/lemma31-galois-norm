/-
Copyright (c) 2026 Hiromasa Hagino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hiromasa Hagino
-/
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Averaging = projection onto invariants — the algebraic core of Lemma 3.1

Formalization of the algebraic heart of Lemma 3.1 of *"When is a Conditional Expectation a
Galois Norm?"* (H. Hagino, 2026; Zenodo DOI `10.5281/zenodo.21231240`).

Lemma 3.1 (paper): if a finite group `G` acts on `(B, τ)` by trace-preserving `*`-automorphisms,
the averaging operator `P_G = (1/|G|) ∑_g α_g` equals the `τ`-preserving conditional expectation
onto the fixed-point algebra `B^G`.

Here we formalize its algebraic core over a `k`-module `V` on which a finite group `G` acts
`k`-linearly, with `|G|` invertible in `k`: the averaging (Reynolds) operator is the projection
onto the `G`-invariants — the defining skeleton of a conditional expectation.

## Main results

* `Lemma31.avg_isInvariant`    — `avg v` is `G`-invariant (`avg` lands in the fixed points).
* `Lemma31.avg_of_isInvariant` — `avg` fixes every `G`-invariant vector.
* `Lemma31.avg_idempotent`     — `avg` is idempotent: a projection onto the invariants.
-/

open scoped BigOperators

namespace Lemma31

variable {k : Type*} [Field k]
variable {V : Type*} [AddCommGroup V] [Module k V]
variable {G : Type*} [Group G] [Fintype G]
variable [DistribMulAction G V] [SMulCommClass G k V]

/-- The averaging / Reynolds operator `avg v = |G|⁻¹ • ∑_{g} g • v`. -/
noncomputable def avg (v : V) : V := (Fintype.card G : k)⁻¹ • ∑ g : G, g • v

/-- The average of `v` is `G`-invariant: the Reynolds operator lands in the fixed points. -/
theorem avg_isInvariant (v : V) (h : G) : h • avg (k := k) (G := G) v = avg (k := k) (G := G) v := by
  have hsum : h • (∑ g : G, g • v) = ∑ g : G, g • v := by
    calc h • (∑ g : G, g • v)
        = ∑ g : G, h • (g • v) := by rw [Finset.smul_sum]
      _ = ∑ g : G, (h * g) • v := by simp_rw [smul_smul]
      _ = ∑ g : G, g • v := Equiv.sum_comp (Equiv.mulLeft h) (fun g => g • v)
  unfold avg
  rw [smul_comm, hsum]

/-- The Reynolds operator fixes every `G`-invariant vector (needs `|G|` invertible in `k`). -/
theorem avg_of_isInvariant (hG : (Fintype.card G : k) ≠ 0) (v : V)
    (hv : ∀ g : G, g • v = v) : avg (k := k) (G := G) v = v := by
  have hsum : (∑ g : G, g • v) = (Fintype.card G : k) • v := by
    rw [Finset.sum_congr rfl (fun g _ => hv g), Finset.sum_const, Finset.card_univ]
    exact (Nat.cast_smul_eq_nsmul k (Fintype.card G) v).symm
  unfold avg
  rw [hsum, smul_smul, inv_mul_cancel₀ hG, one_smul]

/-- The Reynolds operator is idempotent: it is a projection onto the fixed points. -/
theorem avg_idempotent (hG : (Fintype.card G : k) ≠ 0) (v : V) :
    avg (k := k) (G := G) (avg (k := k) (G := G) v) = avg (k := k) (G := G) v :=
  avg_of_isInvariant hG _ (fun g => avg_isInvariant v g)

end Lemma31

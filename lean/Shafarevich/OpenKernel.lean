/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Shafarevich.Reduction
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Openness of the intrinsic congruence kernel -/

@[expose] public section
noncomputable section
namespace Shafarevich
open Module
variable {G A ι : Type*} [Group G] [Ring A] [Algebra ℤ_[2] A] [Fintype ι]
  [TopologicalSpace G] [TopologicalSpace A] [T2Space A] [ContinuousAdd A] [ContinuousSMul ℤ_[2] A]

/-- Although the subalgebra can have smaller rank than the ambient lattice,
reducing in its own integral basis has open kernel. Compactness of the
coordinate box makes the inverse coordinate map continuous. -/
theorem residual_kernel_open (ρ : G →* A) (B : Basis ι ℤ_[2] A) (regular : Continuous ρ) :
    IsOpen ((residualCongruence ρ B).mk'.ker : Set G) := by
  classical
  let e := B.equivFun.symm.toEquiv
  have forward : Continuous e := by
    change Continuous (fun t : ι → ℤ_[2] => B.equivFun.symm t)
    simp_rw [B.equivFun_symm_apply]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have reverse : Continuous B.equivFun := forward.continuous_symm_of_equiv_compact_to_t2
  let c := residualCongruence ρ B
  have eq : (c.mk'.ker : Set G) = ⋂ i : ι, {g | ‖B.repr (ρ g) i-B.repr (ρ 1) i‖ < 1} := by
    ext g
    change c.mk' g=1 ↔ _
    rw [← map_one c.mk',Set.mem_iInter]
    change (c.mk' g=c.mk' 1) ↔ _
    rw [show (c.mk' g=c.mk' 1) ↔ residueCoordinates B (ρ g)=residueCoordinates B (ρ 1) from
      ⟨fun h => Quotient.exact h,fun h => @Quotient.sound G c.toSetoid g 1 h⟩,funext_iff]
    apply forall_congr'; intro i
    change PadicInt.toZMod (B.repr (ρ g) i)=PadicInt.toZMod (B.repr (ρ 1) i) ↔ _
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
    exact (PadicInt.norm_lt_one_iff_dvd _).symm
  rw [eq]
  apply isOpen_iInter_of_finite; intro i
  exact isOpen_lt (((continuous_apply i).comp (reverse.comp regular)).sub continuous_const).norm continuous_const

end Shafarevich

/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Counting nonabelian cocycles by the kernel of the restricted homomorphism -/

@[expose] public section
noncomputable section
namespace Shafarevich
variable {G T : Type*} [Group G] [Group T]

/-- Homomorphisms into a finite group with a given kernel: no finiteness or
normality assumption is needed on the candidate kernel. -/
theorem hom_count_fixed_kernel [Finite T] (K : Subgroup G) :
    Finite {f : G →* T // f.ker=K} ∧ Nat.card {f : G →* T // f.ker=K} ≤ Nat.card T ^ Nat.card T := by
  classical
  let U := {f : G →* T // f.ker=K}
  by_cases h : Nonempty U
  · obtain ⟨⟨f,rfl⟩⟩ := h
    let e := QuotientGroup.quotientKerEquivRange f
    letI : Finite (G ⧸ f.ker) := Finite.of_equiv _ e.toEquiv.symm
    have qcard : Nat.card (G ⧸ f.ker) ≤ Nat.card T :=
      Nat.card_le_card_of_injective (fun q => (e q).val) (Subtype.val_injective.comp e.injective)
    let code (u : {u : G →* T // u.ker=f.ker}) (q : G ⧸ f.ker) := u.val q.out
    have eq (u : {u : G →* T // u.ker=f.ker}) (g : G) : code u (QuotientGroup.mk g) = u.val g := by
      obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul (s := f.ker) g
      dsimp only [code]; rw [hk,map_mul,show u.val k.val=1 from (show k.val ∈ u.val.ker by rw [u.property]; exact k.property),mul_one]
    have inj : Function.Injective code := by
      intro u v h
      exact Subtype.ext (MonoidHom.ext fun g => (eq u g).symm.trans ((congrFun h _).trans (eq v g)))
    refine ⟨Finite.of_injective code inj,?_⟩
    exact (Nat.card_le_card_of_injective code inj).trans (by
      rw [Nat.card_fun]; exact Nat.pow_le_pow_right Nat.card_pos qcard)
  · letI : IsEmpty U := not_nonempty_iff.mp h
    exact ⟨inferInstanceAs (Finite U),by change Nat.card U ≤ _; simp⟩

/-- Inhomogeneous multiplicative cocycles for an actual action by automorphisms. -/
def Cocycles (act : G →* MulAut T) :=
  {f : G → T // ∀ x y, f (x*y)=f x * act x (f y)}

/-- On a subgroup acting trivially the restriction is an ordinary homomorphism. -/
def restrictCocycle {act : G →* MulAut T} (N : Subgroup G)
    (trivial : ∀ n : N, act n=1) (c : Cocycles act) : N →* T where
  toFun n := c.val n
  map_one' := by
    change c.val 1=1
    apply mul_left_cancel (a := c.val 1)
    simpa only [mul_one,map_one,MulAut.one_apply] using (c.property 1 1).symm
  map_mul' u v := by simpa [trivial u] using c.property u.val v.val

/-- All cocycles whose restricted kernel lies in an allowed finite set. The
number of actual cocycles bounds the number of their cohomology classes. -/
theorem cocycle_descent_count [Finite T] (act : G →* MulAut T) (N : Subgroup G) [Finite (G ⧸ N)]
    (trivial : ∀ n : N, act n=1) (allowed : Finset (Subgroup N)) :
    let U := {c : Cocycles act // (restrictCocycle N trivial c).ker ∈ allowed}
    Finite U ∧ Nat.card U ≤ allowed.card * Nat.card T ^ (Nat.card (G ⧸ N)+Nat.card T) := by
  classical
  dsimp only
  let U := {c : Cocycles act // (restrictCocycle N trivial c).ker ∈ allowed}
  let F (K : allowed) := {f : N →* T // f.ker=K.val}
  letI : ∀ K : allowed, Finite (F K) := fun K => (hom_count_fixed_kernel (T := T) K.val).1
  let enc (c : U) : (Σ K : allowed, F K) × ((G ⧸ N) → T) :=
    let ψ := restrictCocycle N trivial c.val
    (⟨⟨ψ.ker,c.property⟩,⟨ψ,rfl⟩⟩,fun q => c.val.val q.out)
  have inj : Function.Injective enc := by
    intro c d eq
    have res := congrArg (fun a : (Σ K : allowed, F K) × ((G ⧸ N) → T) => a.1.2.val) eq
    have reps := congrArg Prod.snd eq
    apply Subtype.ext; apply Subtype.ext; funext x
    let q : G ⧸ N := QuotientGroup.mk x
    obtain ⟨u,hu⟩ := QuotientGroup.mk_out_eq_mul (s := N) x
    have e : x=q.out*(u⁻¹:N).val := by dsimp [q]; rw [hu]; simp
    have hp : c.val.val q.out=d.val.val q.out := congrFun reps q
    have hr : c.val.val (u⁻¹:N).val = d.val.val (u⁻¹:N).val := DFunLike.congr_fun res u⁻¹
    calc
      c.val.val x = c.val.val q.out * act q.out (c.val.val (u⁻¹:N).val) := e ▸ c.val.property _ _
      _ = d.val.val q.out * act q.out (d.val.val (u⁻¹:N).val) := by rw [hp,hr]
      _ = d.val.val x := (d.val.property _ _).symm.trans (congrArg d.val.val e.symm)
  refine ⟨Finite.of_injective enc inj,?_⟩
  apply (Nat.card_le_card_of_injective enc inj).trans
  rw [Nat.card_prod,Nat.card_fun,Nat.card_sigma]
  have bound : ∑ K : allowed, Nat.card (F K) ≤ allowed.card * Nat.card T^Nat.card T :=
    (Finset.sum_le_sum fun K _ => (hom_count_fixed_kernel (T := T) K.val).2).trans_eq (by simp)
  rw [pow_add]; nlinarith [Nat.mul_le_mul_right (Nat.card T^Nat.card (G ⧸ N)) bound]

end Shafarevich

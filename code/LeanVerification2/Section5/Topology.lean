import Trefoil.Section2Topology
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Section 5: crossing changes in the two knot bars

The manifold construction, crossing-circle surgery, skein evaluations and
handle theorems enter through explicit interfaces. The path, its length,
the separate-summand minimum and the smooth-type deductions are proved here.
-/

set_option autoImplicit false

namespace Trefoil.Section5

open Section2Topology

/-- The construction \(X(A,B)\) and the operations used in Section 5.
The sphere type is understood to model smooth homotopy four-spheres. -/
structure BarGeometry (K : KnotGeometry) where
  Sphere : Type
  isHomotopySphere : Sphere → Prop
  pattern : K.Knot → K.Knot
  knotBars : K.Knot → K.Knot → Sphere
  /-- The odd-framed product surgeries used to lift crossing changes. -/
  oddProductSurgery : Sphere → Sphere → Prop
  diffeomorphic : Sphere → Sphere → Prop
  admitsNoOneHandles : Sphere → Prop
  standard : Sphere
  /-- Connected sum with \(\mathbb{CP}^{2}\#\overline{\mathbb{CP}}{}^{2}\). -/
  stabilizeOdd : Sphere → Sphere

variable {K : KnotGeometry}

/-- Put the companion in each satellite pattern before forming the bars. -/
def withCompanions (B : BarGeometry K) (a b : K.Knot) : B.Sphere :=
  B.knotBars (B.pattern a) (B.pattern b)

def companion (K : KnotGeometry) : K.Knot :=
  K.connectedSum K.trefoil (partner K 2)

def start (B : BarGeometry K) : B.Sphere :=
  withCompanions B (companion K) (companion K)

def finish (B : BarGeometry K) : B.Sphere :=
  B.knotBars K.unknot K.unknot

/-- Crossing-circle interpretation and the handle results used in the proof.
The stabilization premise concerns the specified odd moves, with one common
stabilizing manifold. It makes no assertion about arbitrary torus surgeries. -/
structure BarReferences (B : BarGeometry K) where
  pattern_unknot : B.pattern K.unknot = K.unknot
  bars_homotopy : ∀ a b, B.isHomotopySphere (B.knotBars a b)
  lift_left : ∀ {a a'} b, K.switch a a' →
    B.oddProductSurgery (withCompanions B a b) (withCompanions B a' b)
  lift_right : ∀ a {b b'}, K.switch b b' →
    B.oddProductSurgery (withCompanions B a b) (withCompanions B a b')
  diffeomorphic_equiv : Equivalence B.diffeomorphic
  transport_no_one_handles : ∀ {x y}, B.diffeomorphic x y →
    B.admitsNoOneHandles x → B.admitsNoOneHandles y
  straight_no_one_handles : B.admitsNoOneHandles (finish B)
  standard_no_one_handles : B.admitsNoOneHandles B.standard
  odd_round_handle : ∀ {x y}, B.oddProductSurgery x y →
    B.diffeomorphic (B.stabilizeOdd x) (B.stabilizeOdd y)

/-- The skein result on the chosen branch supplies an independent family in
the closed sphere. The fill map and the no-one-handle consequence are separate
inputs, so the puncture argument is an actual Lean deduction. -/
structure SkeinReferences {B : BarGeometry K} (x : B.Sphere)
    (Closed Punctured : Type) [AddCommGroup Closed] [Module ℚ Closed]
    [AddCommGroup Punctured] [Module ℚ Punctured] where
  closedPairs : ℕ → Closed
  puncturePairs : ℕ → Punctured
  fill : Punctured →ₗ[ℚ] Closed
  fill_pair : ∀ n, fill (puncturePairs n) = closedPairs n
  closed_independent : LinearIndependent ℚ closedPairs
  finite_if_no_one_handles : B.admitsNoOneHandles x → Module.Finite ℚ Punctured

variable {B : BarGeometry K}

private theorem map_changes {A C : Type*} {r : A → A → Prop} {s : C → C → Prop}
    {n a b} (f : A → C) (maps : ∀ {x y}, r x y → s (f x) (f y))
    (p : Changes r n a b) : Changes s n (f a) (f b) := by
  induction p with
  | done a => exact .done (f a)
  | step h _ ih => exact .step (maps h) ih

private theorem append_changes {A : Type*} {r : A → A → Prop}
    {n m a b c} (p : Changes r n a b) (q : Changes r m b c) :
    Changes r (n + m) a c := by
  induction p with
  | done _ => simpa using q
  | step h _ ih => simpa [Nat.succ_add] using Changes.step h (ih q)

/-- Lift the three-switch movie first in the left bar and then in the right. -/
theorem six_surgeries (R : BarReferences B)
    (movie : Changes K.switch 3 (companion K) K.unknot) :
    Changes B.oddProductSurgery 6 (start B) (finish B) := by
  have left := map_changes (fun a => withCompanions B a (companion K))
    (fun h => R.lift_left (companion K) h) movie
  have right := map_changes (fun b => withCompanions B K.unknot b)
    (fun h => R.lift_right K.unknot h) movie
  simpa [start, finish, withCompanions, R.pattern_unknot] using append_changes left right

/-- Four separate movies, keeping the trefoil and its partner apart in each
bar. The total is the sum of the four lengths. -/
def FactorwiseMovie (K : KnotGeometry) (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, n = a + b + c + d ∧
    Changes K.switch a K.trefoil K.unknot ∧
    Changes K.switch b (partner K 2) K.unknot ∧
    Changes K.switch c K.trefoil K.unknot ∧
    Changes K.switch d (partner K 2) K.unknot

/-- Eight is the minimum for the four separate movies. The witness premise
says an unknotting number is realized by a crossing-change movie. -/
theorem factorwise_minimum (RK : KnotReferences K)
    (trefoil_one : K.unknotting K.trefoil = 1)
    (partner_lower : 3 ≤ K.unknotting (partner K 2))
    (realized : ∀ j, Changes K.switch (K.unknotting j) j K.unknot) :
    FactorwiseMovie K 8 ∧ ∀ n, FactorwiseMovie K n → 8 ≤ n := by
  have upper := partner_upper_bound RK 2
  have partner_three : K.unknotting (partner K 2) = 3 := by omega
  have ht := realized K.trefoil
  have hp := realized (partner K 2)
  rw [trefoil_one] at ht
  rw [partner_three] at hp
  refine ⟨⟨1, 3, 1, 3, rfl, ht, hp, ht, hp⟩, ?_⟩
  rintro n ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩
  have h₁ := RK.path_bound ha
  have h₂ := RK.path_bound hb
  have h₃ := RK.path_bound hc
  have h₄ := RK.path_bound hd
  omega

theorem infinite_puncture {x : B.Sphere} {Closed Punctured : Type}
    [AddCommGroup Closed] [Module ℚ Closed] [AddCommGroup Punctured] [Module ℚ Punctured]
    (S : SkeinReferences x Closed Punctured) : ¬ Module.Finite ℚ Punctured := by
  intro finite
  letI : Module.Finite ℚ Punctured := finite
  have hfill : S.fill ∘ S.puncturePairs = S.closedPairs := funext S.fill_pair
  have himage : LinearIndependent ℚ (S.fill ∘ S.puncturePairs) := by
    rw [hfill]
    exact S.closed_independent
  exact Module.Finite.not_linearIndependent_of_infinite _ (LinearIndependent.of_comp S.fill himage)

/-- By the one-handle obstruction, the detected sphere has no handle
decomposition avoiding one-handles. -/
theorem needs_one_handle {x : B.Sphere} {Closed Punctured : Type}
    [AddCommGroup Closed] [Module ℚ Closed] [AddCommGroup Punctured] [Module ℚ Punctured]
    (S : SkeinReferences x Closed Punctured) : ¬ B.admitsNoOneHandles x :=
  fun h => infinite_puncture S (S.finite_if_no_one_handles h)

private theorem different_from_no_one_handles (R : BarReferences B)
    {x y} (hx : ¬ B.admitsNoOneHandles x) (hy : B.admitsNoOneHandles y) :
    ¬ B.diffeomorphic x y :=
  fun h => hx (R.transport_no_one_handles (R.diffeomorphic_equiv.symm h) hy)

/-- A changing edge, together with its prefix and suffix in the counted movie. -/
def HasChangingEdge (B : BarGeometry K) (n : ℕ) (a b : B.Sphere) : Prop :=
  ∃ i j x y, n = i + 1 + j ∧
    Changes B.oddProductSurgery i a x ∧ B.oddProductSurgery x y ∧
    ¬ B.diffeomorphic x y ∧ Changes B.oddProductSurgery j y b

theorem changing_edge (R : BarReferences B) {n a b}
    (path : Changes B.oddProductSurgery n a b) (different : ¬ B.diffeomorphic a b) :
    HasChangingEdge B n a b := by
  induction path with
  | done a => exact (different (R.diffeomorphic_equiv.refl a)).elim
  | @step n a b c move tail ih =>
    by_cases same : B.diffeomorphic a b
    · obtain ⟨i, j, x, y, count, front, edge, diff, back⟩ :=
        ih (fun h => different (R.diffeomorphic_equiv.trans same h))
      exact ⟨i + 1, j, x, y, by omega, .step move front, edge, diff, back⟩
    · exact ⟨0, n, a, b, by omega, .done a, move, same, tail⟩

theorem common_odd_stabilization (R : BarReferences B) {n a b}
    (path : Changes B.oddProductSurgery n a b) :
    B.diffeomorphic (B.stabilizeOdd a) (B.stabilizeOdd b) := by
  induction path with
  | done a => exact R.diffeomorphic_equiv.refl _
  | step move _ ih => exact R.diffeomorphic_equiv.trans (R.odd_round_handle move) ih

structure Conclusion (B : BarGeometry K) : Prop where
  start_homotopy : B.isHomotopySphere (start B)
  finish_homotopy : B.isHomotopySphere (finish B)
  surgery_movie : Changes B.oddProductSurgery 6 (start B) (finish B)
  separate_movie : FactorwiseMovie K 8
  separate_minimum : ∀ n, FactorwiseMovie K n → 8 ≤ n
  exotic : ¬ B.diffeomorphic (start B) B.standard
  different_endpoints : ¬ B.diffeomorphic (start B) (finish B)
  changes_smooth_type : HasChangingEdge B 6 (start B) (finish B)
  common_stabilization : B.diffeomorphic (B.stabilizeOdd (start B)) (B.stabilizeOdd (finish B))

/-- The relative assembly, with the movie specialised to the paper in
\(\texttt{Section5.Certificate}\). -/
theorem from_movie (RK : KnotReferences K) (R : BarReferences B)
    {Closed Punctured : Type} [AddCommGroup Closed] [Module ℚ Closed]
    [AddCommGroup Punctured] [Module ℚ Punctured]
    (S : SkeinReferences (start B) Closed Punctured)
    (movie : Changes K.switch 3 (companion K) K.unknot)
    (trefoil_one : K.unknotting K.trefoil = 1)
    (partner_lower : 3 ≤ K.unknotting (partner K 2))
    (realized : ∀ j, Changes K.switch (K.unknotting j) j K.unknot) :
    Conclusion B := by
  have path := six_surgeries R movie
  have needs := needs_one_handle S
  have diff := different_from_no_one_handles R needs R.straight_no_one_handles
  obtain ⟨separate, minimum⟩ := factorwise_minimum RK trefoil_one partner_lower realized
  exact ⟨R.bars_homotopy _ _, R.bars_homotopy _ _, path, separate, minimum,
    different_from_no_one_handles R needs R.standard_no_one_handles, diff,
    changing_edge R path diff, common_odd_stabilization R path⟩

end Trefoil.Section5

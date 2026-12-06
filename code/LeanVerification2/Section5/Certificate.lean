import Section5.Topology
import Trefoil.Section2Certificate
import Trefoil.Section3LowerBound

/-!
# Lean verification 2

Use the marked diagram certificate from Section 2 for the actual seed.
The optional Section 3 bridge states explicitly the equality needed to
compare the two knot interfaces at \(P_2\).
-/

set_option autoImplicit false

namespace Trefoil.Section5

open Section2Topology Section2Certificate

variable {K : KnotGeometry} {A : AugmentedGeometry K} {I : DiagramGeometry A}
  {B : BarGeometry K}

/-- Identifies the Section 5 companion with the source of the checked movie. -/
theorem checked_companion_movie (RK : KnotReferences K) (R : DiagramReferences I)
    (E : SeedExteriorBridges I) (ht : I.knot Section2DiagramData.trefoilModel = K.trefoil) :
    Changes K.switch 3 (companion K) K.unknot := by
  simpa only [companion, seed_partner_is_table RK R E] using seed_movie RK R E ht

/-- The Section 5 result, using the Section 2 seed and explicit geometric and
skein inputs. The \(P_2\) lower bound can come from Section 3 via
\(\texttt{partner\_lower\_from\_section3}\). -/
theorem section5 (RK : KnotReferences K) (R : DiagramReferences I)
    (E : SeedExteriorBridges I) (ht : I.knot Section2DiagramData.trefoilModel = K.trefoil)
    (RB : BarReferences B) {Closed Punctured : Type}
    [AddCommGroup Closed] [Module ℚ Closed] [AddCommGroup Punctured] [Module ℚ Punctured]
    (S : SkeinReferences (start B) Closed Punctured)
    (trefoil_one : K.unknotting K.trefoil = 1)
    (partner_lower : 3 ≤ K.unknotting (partner K 2))
    (realized : ∀ j, Changes K.switch (K.unknotting j) j K.unknot) :
    Conclusion B :=
  from_movie RK RB S (checked_companion_movie RK R E ht) trefoil_one partner_lower realized

/-- Sections 2 and 3 use different abstract knot models. With this explicit
identification of their unknotting numbers for \(P_2\), reuse the checked
Section 3 lower bound. -/
theorem partner_lower_from_section3 {T : Section3ATopology.Geometry}
    (R : Section3ATopology.References T) (F : Section3BTopology.FloerReferences T)
    (same_number : K.unknotting (partner K 2) =
      T.unknotting (Section3ATopology.partner T 2)) :
    3 ≤ K.unknotting (partner K 2) := by
  rw [same_number]
  exact Section3LowerBound.section3_lower_bound R F (Or.inl rfl)

end Trefoil.Section5

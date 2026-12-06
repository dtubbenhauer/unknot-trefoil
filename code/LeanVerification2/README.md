# Lean verification 2

This check accompanies Section 5, *An unknotting shortcut for four-spheres*, in the revised manuscript. This Lake project uses the [original Lean project](../Lean/README.md) as a local dependency. It takes the Section 2 certificate for the three crossing changes on $T\#P_2$, together with explicit inputs for the four-dimensional argument.

Install [elan](https://github.com/leanprover/elan), Git and Python 3.11 or later. On a fresh checkout run the following from `code/LeanVerification2`. The toolchain and dependencies are pinned in `lean-toolchain` and `lake-manifest.json`.

```sh
elan toolchain install leanprover/lean4:v4.22.0-rc2
lake exe cache get
python3 verify_section5.py
```

The script builds the larger Section 2 certificates one at a time, then builds the Lake target `Section5Reference` and audits the axioms of the Section 5 theorem and the matching checks. [Build and axiom audit](section5-reference-audit.txt)

## The counted paths and the smooth-type conclusions

| Statement | Lean declaration |
| --- | --- |
| The companion $T\#P_2$ has the three-switch movie checked in Section 2 | `Trefoil.Section5.checked_companion_movie` |
| The movie lifts to six odd product torus surgeries in the two bars | `Trefoil.Section5.six_surgeries` |
| Eight is the minimum for separately unknotting the four summands | `Trefoil.Section5.factorwise_minimum` |
| The independent closed skein classes imply an infinite-dimensional puncture module | `Trefoil.Section5.infinite_puncture` |
| Some surgery in the six-step movie changes smooth type | `Trefoil.Section5.changing_edge` |
| The endpoints become diffeomorphic after a common odd stabilization | `Trefoil.Section5.common_odd_stabilization` |
| All of these conclusions, including exoticity and the distinct endpoints | `Trefoil.Section5.section5` |

The eight-move minimum is taken over four separate crossing-change paths, with cost equal to the sum of their lengths. The witness for a smooth-type change specifies a prefix and suffix in the given six-step path.

## Relative inputs

- **Knots.** The diagram and exterior interpretations are the same `DiagramReferences` and `SeedExteriorBridges` used in Section 2. The proof uses the trefoil's unknotting number, a lower bound for $P_2$, and the fact that a minimizing crossing-change sequence exists. Its upper bound for $P_2$ comes from Section 2. The lower bound can be imported via `partner_lower_from_section3`, with an explicit equality connecting the unknotting numbers of $P_2$ in the Section 2 and Section 3 interfaces.
- **Bars and handles.** `BarReferences` states that $P(U)=U$, that the two-bar construction gives homotopy spheres, and that changing a companion crossing lifts to an odd product torus surgery with the other bar fixed. It also gives the handle facts for the straight-bar and standard spheres. The round-handle input is specific to the odd framing of these crossing surgeries and gives the same stabilizer $\mathbb{CP}^2\#\overline{\mathbb{CP}}{}^2$ for every step.
- **Skein theory.** `SkeinReferences` receives the independence of the closed polygon-$0$ classes from the one-color argument applied to these companions. It receives the filling map on skein cohomology, its action on the chosen classes, and finite dimensionality under a handle decomposition without one-handles. Lean deduces independence before filling, rules out finite dimensionality, and derives the smooth-type conclusions from the handle facts.

## Finite matching check

`Section5/Matching.lean` checks the calculation over $\mathbb F_{101}$ independently of the geometric inputs. For the positive convention it uses $(q,z,h)=(4,23,22)$ and checks the Riley root, derivative $16$, peripheral coefficient, normalized quartic invariant degrees $12$ and $18$, and a Bézout identity for coprimality. The negative convention has a separate check.

The finite calculation leaves the lift to generic characters, the peripheral identification, rigidity and the adapted one-color gluing theorem as relative inputs. The Lean proof of exoticity uses the resulting independence of the closed skein classes.

# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has two parts. One part compares a configuration in equilibrium with the configuration $X$ of
the theorem and shows that it has larger energy, if it is not congruent to $X$ and its inner products are
close to those of one of nine explicit configurations. The other part shows that every minimizer has this
property, after a relabelling of its points. It studies the triangulation of the sphere that the convex
hull of a minimizer defines. Both parts rest on certificates and on analytic arguments.

* Section 1 states the theorem, which is the statement of [Showcase.lean](../Showcase.lean). Section 2
  describes the steps of the proof, lists the main statements with their Lean theorems (Table 4),
  deduces the theorem from them, and explains what a certificate is.
* Section 3 shows that a minimizer exists and is in equilibrium. Section 4 treats the configuration of
  the theorem: the equations of equilibrium have exactly one solution in the stated box. The section
  proves the decimals of the fourteen numbers and of the energy, the symmetry group and the polyhedron.
* Section 5 is the comparison with $X$. Besides $X$ it uses eight explicit configurations with slightly
  larger energy, and a neighbourhood of each of the nine. The equations of equilibrium turn the
  difference of the energies into a sum over the pairs of points, which is bounded from below by a
  polynomial. A positive definite matrix bounds this polynomial except in two directions. In these
  directions the planes that bisect the segments to neighbouring copies give the bound.
* Section 6 contains lower bounds for the energy from Legendre polynomials, with marked points and with
  the equations of equilibrium as additional identities. They show that all distances of a minimizer
  exceed $0.53$, that the convex hull contains the ball of radius $0.837$ about the origin, and that
  every pair at a distance of at most $0.869$ is an edge of the hull.
* Section 7 describes the convex hull of a minimizer as a triangulation with 30 vertices, 84 edges and
  56 faces. Every vertex has at least four neighbours, every cycle of three edges is a face, and an edge
  and its opposite pair satisfy simple inequalities.
* Section 8 bounds the energy from below by a sum over the faces of the triangulation. The function of a
  face depends on its three sides only and is bounded on a grid.
* Section 9 applies this bound to all triangulations with given numbers of vertices of each degree. No
  vertex has degree nine or more, and at most two have degree eight. There are 359 such classes of
  triangulations.
* Section 10 describes the search that builds the triangulations of the 359 classes face by face. It
  leaves 38,244 triangulations, up to reflection.
* Section 11 excludes all but 795 of these triangulations by bounds for single triangulations. Section
  12 divides the ranges of the edges of the last 795 into boxes, for which there are 6,523
  certificates. In each box a minimizer lies in one of the neighbourhoods of Section 5.
* Section 13 joins the statements and completes the proof that every minimizer is congruent to $X$.
* Section 14 describes the Lean files and lists the statements and the certificates with their theorems
  (Tables 9 and 10).

The numbers of classes, triangulations and boxes come from the record of the build. The theorem does not
depend on them.

The note states the finite parts of the proof as certificates: for each it says what is asserted, and
Table 10 names the Lean theorems and the data. To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```

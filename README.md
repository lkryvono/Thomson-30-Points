# The Thomson problem for 30 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=30$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, that
it consists of two opposite points and of seven sets of four points, that its symmetry group is the
group $D_2$ of order four, that its convex hull is a polyhedron with 84 edges and 56 triangular
faces, and where it lies: the minimizer is determined by fourteen numbers, which are given up to
$10^{-100}$, and the minimal energy is given up to $10^{-100}$.

Two parts of the theorem describe the shape of the minimizer. The first is its symmetry group $D_2$,
which consists of the identity and of the half-turns about three perpendicular axes. These four map
the minimizer onto itself, and no other orthogonal transformation does. One of the axes passes
through two of the points. The other twenty-eight points form seven sets of four points, and the
half-turns exchange the four points of each set. As the group contains no reflection, the minimizer
is chiral: its mirror image, which has the same energy, does not arise from it by a rotation. The
second part is the polyhedron: the points are the vertices of a convex polyhedron with 84 edges and 56
faces, all of them triangles, and the theorem lists the edges and the faces. Each of the two axes
without points passes through the midpoints of two edges. Twelve of the points have five neighbours,
the other eighteen have six.

The picture shows this polyhedron.

![The minimizer for 30 points on the unit sphere, rotating about the axis that contains two of the points.](Visualization/thomson-30-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_0,\ldots,y_{29})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{0\le i\lt j\le 29}\frac{1}{\lVert y_i-y_j\rVert}.
```

For fourteen real numbers $t=(t_0,\ldots,t_{13})$ let $X(t)=(x_0,\ldots,x_{29})$ be the following
thirty points of $S^2$. Each point is given by its direction: the point is the vector of the table
divided by its length.

| Points | Directions |
| --- | --- |
| $x_0,x_1$ | $(1,0,0)$, $(-1,0,0)$ |
| $x_2,x_3,x_4,x_5$ | $(t_0,1,t_1)$, $(t_0,-1,-t_1)$, $(-t_0,1,-t_1)$, $(-t_0,-1,t_1)$ |
| $x_6,x_7,x_8,x_9$ | $(1,t_2,t_3)$, $(1,-t_2,-t_3)$, $(-1,t_2,-t_3)$, $(-1,-t_2,t_3)$ |
| $x_{10},x_{11},x_{12},x_{13}$ | $(1,t_4,t_5)$, $(1,-t_4,-t_5)$, $(-1,t_4,-t_5)$, $(-1,-t_4,t_5)$ |
| $x_{14},x_{15},x_{16},x_{17}$ | $(t_6,t_7,1)$, $(t_6,-t_7,-1)$, $(-t_6,t_7,-1)$, $(-t_6,-t_7,1)$ |
| $x_{18},x_{19},x_{20},x_{21}$ | $(t_8,1,t_9)$, $(t_8,-1,-t_9)$, $(-t_8,1,-t_9)$, $(-t_8,-1,t_9)$ |
| $x_{22},x_{23},x_{24},x_{25}$ | $(-1,t_{10},t_{11})$, $(-1,-t_{10},-t_{11})$, $(1,t_{10},-t_{11})$, $(1,-t_{10},t_{11})$ |
| $x_{26},x_{27},x_{28},x_{29}$ | $(t_{12},t_{13},1)$, $(t_{12},-t_{13},-1)$, $(-t_{12},t_{13},-1)$, $(-t_{12},-t_{13},1)$ |

The four directions of a set are $(x,y,z)$, $(x,-y,-z)$, $(-x,y,-z)$ and $(-x,-y,z)$. Let $H_0$, $H_1$
and $H_2$ be the half-turns, the rotations by $\pi$, about the three coordinate axes:

```math
H_0(x,y,z)=(x,-y,-z),\qquad H_1(x,y,z)=(-x,y,-z),\qquad H_2(x,y,z)=(-x,-y,z).
```

They exchange the four points of each set, $H_0$ fixes $x_0$ and $x_1$, and $H_1$ and $H_2$ exchange
these two points. So each of them maps the set $\lbrace x_0,\ldots,x_{29}\rbrace$ onto itself. In each
direction one coordinate is $1$ or $-1$, because only the direction matters.

A configuration $Y$ is *in equilibrium* if at every point the component of the Coulomb force in the
tangent plane of the sphere vanishes:

```math
\sum_{j\ne i}\frac{y_j-\langle y_i,y_j\rangle\,y_i}{\lVert y_i-y_j\rVert^3}=0
\qquad(0\le i\le 29).
```

These are the equations for the critical points of the energy. Let

```math
\begin{aligned}
d_0&=-0.32711112088970449425488288392923636157525630463917\\
&\qquad\,\,\,\,\,51636059114039470284395994853407765699990876691094,\\
d_1&=0.12675351250625148521254277439820236869342246141428\\
&\qquad\,\,15983146176308794690076181811018561459601031602886,\\
d_2&=-0.82501220375650249088641754104873681392662563132543\\
&\qquad\,\,\,\,\,50296539064054213974765800246074869196090474583558,\\
d_3&=-0.49962999292784144150287207302969542440153997120250\\
&\qquad\,\,\,\,\,85100110719663503619618475682140350837539091506828,\\
d_4&=0.03629682393327477749553354936797196232576741819409\\
&\qquad\,\,59413640535005548295768843768067505315654692813563,\\
d_5&=0.83475274155118313161315814462275148040164370188930\\
&\qquad\,\,14707044504833916242952562652803961741620217484568,\\
d_6&=0.44005831370413100329702900576720433094679902354599\\
&\qquad\,\,14373192353957029201465971651170977918637432790537,\\
d_7&=-0.60347390177891134766638713634113090134135680798941\\
&\qquad\,\,\,\,\,60179527774404813310987136980508645203996099309743,\\
d_8&=0.19614149138007221059018260043900132872744854893664\\
&\qquad\,\,33139021740036072238507672714986258577196708436015,\\
d_9&=0.69895107616202051655336647384882072170542267134938\\
&\qquad\,\,24576986143220227730431267394374152779074977345625,\\
d_{10}&=0.71186518550605312484691071138310725500189941610552\\
&\qquad\,\,34426159483772121255019010697229637932678525225877,\\
d_{11}&=0.38703435640850731514687304781299763044413098889355\\
&\qquad\,\,21469487296283113022474741491648037226500700163503,\\
d_{12}&=0.26198867245636018356527428814506208823945721447968\\
&\qquad\,\,05639437009360537747494043131631947859755225482786,\\
d_{13}&=0.25157568212321445996707023741958543497270117972644\\
&\qquad\,\,34475814830189307451228135876037393936252907871602,\\
E_0&=359.60394590376345897943104710864556263064691417228567\\
&\qquad\,\,\,\,\,28574955515505779926364446942607167810748090493035.
\end{aligned}
```

The two lines of digits of each number are one number with 100 decimal places. The first property of
the theorem uses the following numbers with eight decimal places:

```math
\begin{aligned}
(c_{0},\ldots,c_{4})&=(-0.32711113,\,0.12675351,\,-0.82501221,\,-0.49963000,\,0.03629682),\\
(c_{5},\ldots,c_{9})&=(0.83475274,\,0.44005831,\,-0.60347391,\,0.19614149,\,0.69895107),\\
(c_{10},\ldots,c_{13})&=(0.71186518,\,0.38703435,\,0.26198867,\,0.25157568).
\end{aligned}
```

## Formalized theorem

**Theorem.** There exist fourteen real numbers $t=(t_0,\ldots,t_{13})$ with

```math
d_k\lt t_k\lt d_k+10^{-100}\qquad(k=0,\ldots,13)
```

such that the configuration $X=X(t)$ has the following properties:

1. The point $t$ is the only point of the box

   ```math
   c_k\le s_k\le c_k+10^{-8}\qquad(k=0,\ldots,13)
   ```

   for which the thirty points $X(s)$ are in equilibrium.
2. $X$ consists of 30 distinct points of $S^2$. Every configuration $Y$ of 30 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.
3. The symmetry group of $X$ is the group $D_2$ of order four: the half-turns $H_0,H_1,H_2$ map the set
   $\lbrace x_0,\ldots,x_{29}\rbrace$ onto itself, and they and the identity are the only orthogonal
   transformations of $\mathbb{R}^3$ with this property.
4. The convex hull of $X$ is a polyhedron with 30 vertices, 84 edges and 56 faces, all of them
   triangles. The triangles have the corners $x_i,x_j,x_k$ for the 56 triples $(i,j,k)$ below, and the
   edges are the 84 sides of these triangles. Precisely: if a plane has all points of $X$ on one side
   and contains at least one of them, then the points of $X$ in the plane are a single point, or the two
   end points of an edge, or the corners of a face; and every point, every edge and every face arises
   from such a plane.
5. The minimal energy satisfies $E_0\lt E(X)\lt E_0+10^{-100}$.

The 56 triples of the triangles are

```math
\begin{gathered}
(0,6,11),\ (0,6,25),\ (0,7,10),\ (0,7,24),\ (0,10,25),\ (0,11,24),\ (1,8,13),\\
(1,8,23),\ (1,9,12),\ (1,9,22),\ (1,12,23),\ (1,13,22),\ (2,4,18),\ (2,4,20),\\
(2,9,20),\ (2,9,22),\ (2,17,18),\ (2,17,22),\ (3,5,19),\ (3,5,21),\ (3,8,21),\\
(3,8,23),\ (3,16,19),\ (3,16,23),\ (4,7,18),\ (4,7,24),\ (4,15,20),\ (4,15,24),\\
(5,6,19),\ (5,6,25),\ (5,14,21),\ (5,14,25),\ (6,11,27),\ (6,19,27),\ (7,10,26),\\
(7,18,26),\ (8,13,29),\ (8,21,29),\ (9,12,28),\ (9,20,28),\ (10,14,25),\ (10,14,26),\\
(11,15,24),\ (11,15,27),\ (12,16,23),\ (12,16,28),\ (13,17,22),\ (13,17,29),\ (14,21,29),\\
(14,26,29),\ (15,20,28),\ (15,27,28),\ (16,19,27),\ (16,27,28),\ (17,18,26),\ (17,26,29).
\end{gathered}
```

The first property determines $t$. For the positive numbers $t_k$ the digits of $d_k$ are the first
100 decimal places, and $d_0,d_2,d_3,d_7$ are the negative numbers $t_0,t_2,t_3,t_7$ rounded down to
100 decimal places. By the second property every minimizer arises from $X$ by an orthogonal
transformation $U$ and a relabelling. So its symmetry group consists of the four transformations
$USU^{-1}$, where $S$ runs through the symmetry group of $X$, and its convex hull is a polyhedron with
the same edges and faces after the relabelling. By the fifth property the digits of $E_0$ are the
first 100 decimal places of the minimal energy.

`thomson_30_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib. In it `t₀ k` is the number $d_k$, and in the definitions below `t₁ k` is the number $c_k$.

```lean
theorem thomson_30_points :
    ∃ t : Fin 14 → ℝ,
      (∀ k, t₀ k < t k ∧ t k < t₀ k + 1 / 10 ^ 100) ∧
      (∀ s, IsReferencePoint s ↔ s = t) ∧
      IsUniqueMinimizer (X t) ∧
      HasSymmetryGroupD2 (X t) ∧
      IsPolyhedron (X t) ∧
      E₀ < E (X t) ∧ E (X t) < E₀ + 1 / 10 ^ 100
```

The configuration `X t` is the table above, and `E` is the energy. The first two properties use the
following definitions of the same file. Here `inner ℝ u v` is the inner product, `•` is the
multiplication of a vector by a number, and `Congruent Y Z` says that `Y` arises from `Z` by an
orthogonal transformation and a relabelling. In the sum over `j` the term with `j = i` is zero. Lean
numbers the points from 0 to 29, as above.

```lean
def IsConfiguration (Y : Fin 30 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

def IsUniqueMinimizer (Z : Fin 30 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

def IsEquilibrium (Y : Fin 30 → Point) : Prop :=
  ∀ i, ∑ j, (1 / ‖Y i - Y j‖ ^ 3) • (Y j - inner ℝ (Y i) (Y j) • Y i) = 0

def IsReferencePoint (t : Fin 14 → ℝ) : Prop :=
  (∀ k, t₁ k ≤ t k ∧ t k ≤ t₁ k + 1 / 10 ^ 8) ∧ IsEquilibrium (X t)
```

The third and the fourth property are the following definitions. Here `halfTurn 0`, `halfTurn 1` and
`halfTurn 2` are the maps $H_0,H_1,H_2$, `!₂[x, y, z]` is the vector with the coordinates $(x,y,z)$, and
`IsSymmetry f Z` says that `f` maps the set of the points of `Z` onto itself. The lists `edges` and
`triangles` contain the 84 edges and the 56 triples. Lean numbers the coordinates from 0 to 2.

```lean
def halfTurn : Fin 3 → Point → Point :=
  ![fun v => !₂[v 0, -v 1, -v 2], fun v => !₂[-v 0, v 1, -v 2], fun v => !₂[-v 0, -v 1, v 2]]

def HasSymmetryGroupD2 (Z : Fin 30 → Point) : Prop :=
  (∀ k, IsSymmetry (halfTurn k) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ⇑U = id ∨ ∃ k, ⇑U = halfTurn k

def IsFace (Z : Fin 30 → Point) (S : Set (Fin 30)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

def IsPolyhedron (Z : Fin 30 → Point) : Prop :=
  ∀ S : Set (Fin 30), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})
```

<table><tr><td>

**Dependencies:** The proof of `thomson_30_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

[AnalyticArguments](AnalyticArguments) contains the mathematical proof.

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms. The lemmas before the
  theorem translate the definitions of the statement into those of the library `T30`.
- [LeanCode/T30/Join30/Final.lean](LeanCode/T30/Join30/Final.lean): the end of the proof.
  `T30.thomson30` says that the minimizer is unique and is the symmetric configuration $X$, in the
  notation of the library; its statement `Thomson30.Statement` is in
  [LeanCode/T30/Signed30/Showcase.lean](LeanCode/T30/Signed30/Showcase.lean).
- [LeanCode/T30/Join30/Close.lean](LeanCode/T30/Join30/Close.lean): the parts of the proof put together.
  `T30.Join30.close` derives `T30.thomson30` from the result of the search and the certificates for
  the boxes.
- [LeanCode/T30/Shape](LeanCode/T30/Shape): the polyhedron (`T30.Shape.polyhedron`), the symmetry group
  (`T30.Shape.symmetry_group`), and the 100 decimal places of the fourteen numbers and of the energy
  (`T30.Shape.Digit.numbers`, `T30.Shape.Digit.energy`).
- [LeanCode/T30/NetJoin.lean](LeanCode/T30/NetJoin.lean) and
  [LeanCode/T30/F30/Net.lean](LeanCode/T30/F30/Net.lean): the comparison with $X$. A critical point
  whose energy is at most $E(X)$, and which is close to one of nine explicit configurations, is
  congruent to $X$ (`T30.Ball.Cert.Packed.hasNet`, `F30.tube30`).
- [LeanCode/T30/Scan30/Live.lean](LeanCode/T30/Scan30/Live.lean): the search.
  `T30.Closing.hulls` says that the polyhedron of a minimizer is one of 38,244 triangulations or a mirror image of one of them.
- [LeanCode/T30/BoxWhole.lean](LeanCode/T30/BoxWhole.lean)
  and [LeanCode/T30/Maps30/Keys.lean](LeanCode/T30/Maps30/Keys.lean): the last 795 triangulations and
  the 6,523 certificates for their boxes of edge lengths.
- [LeanCode/T30/FacesPaid.lean](LeanCode/T30/FacesPaid.lean): the lower bounds for the faces that the
  search uses (`X3.facesPaid`).
- [LeanCode/T30/Geometry30.lean](LeanCode/T30/Geometry30.lean): the convex hull of a minimizer.
  `T30.Bounds30` collects the statements on the distances and on the triangulation that the rest of the
  proof uses.
- [LeanCode/T30/R6/Finish.lean](LeanCode/T30/R6/Finish.lean): a minimizer has no point with nine or more
  neighbours and at most two points with eight neighbours (`T30.degrees_of_min`).
- [LeanCode/T30/Minimizer.lean](LeanCode/T30/Minimizer.lean) and
  [LeanCode/T30/Stationary.lean](LeanCode/T30/Stationary.lean): existence of a minimizer
  (`T30.exists_minimizer`) and the equations of equilibrium at a minimizer
  (`T30.stationary_of_minimizes`).
- [LeanCode/T30/Signed30/OrbitRoot.lean](LeanCode/T30/Signed30/OrbitRoot.lean): there is exactly one
  equilibrium in the box of the first property (`Signed30.Orbit.exists_unique_reference`).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem, with the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: the library `T30` with the definitions, the soundness theorems of the checkers and the analytic arguments, and the reader of the stored numbers (`T30Reader`). |
| [Certificates](Certificates) | The description of the data of the certificates, the SHA-256 of all archives, and the program that unpacks the data. The data are 55,545 further modules of the library `T30` and their number files. They are stored in 26 compressed archives (17,165 MB), the files of the release `certificates` of this repository. |
| [Visualization](Visualization) | The animation above, an SVG file of 258 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.1 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.1. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To fetch and unpack the certificates and to compile both
showcase files with everything that they import, run

```sh
python3 Certificates/unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` needs Python 3 with
xz support and the archives of the release `certificates` (17,165 MB). It downloads them with
the GitHub command line program `gh` (sign in once with `gh auth login`). Without `gh`, download the
files of the release in a browser into the folder `Certificates/archives`, or into another folder
that is then named with `--from FOLDER`. The program compares every archive with its SHA-256 before
it unpacks anything. The unpacked data need 67,050 MB of disk space and the `.lake` directory,
without Mathlib, at least 100 GB.

`lake build` compiles 57,108 modules of this repository and the two showcase files on top of
Mathlib, in about 170 hours of CPU time. `LEAN_NUM_THREADS` is the number of threads of Lake,
so at most that many modules are compiled at a time. The CPU time is the sum of the times
that were measured for the single modules. The largest module, `T30.Scan30.Live`, needs 6.7 GB of
memory, most of the others need 2 to 4 GB.

State of the checks: Lean 4.33.1 accepted the theorem on 1 January 2027 at 06:18 US Eastern time. All
modules were compiled in the working tree of this project, on two machines with the same version of Lean,
and `Showcase_WithProofs.lean` was compiled against them. The files of this folder were made from that
tree by programs that revise the names of the modules and the comments. Two further checks are not
finished yet: a clean build of this folder with `lake build`, which repeats all checks on the files of
this folder, and a replay of all compiled modules with the kernel alone. Their dates and the CPU time of
the build will be given here.

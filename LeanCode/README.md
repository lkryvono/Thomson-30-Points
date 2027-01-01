# LeanCode

The Lean code of the verification: the checkers with their soundness theorems, the analytic part of the
proof, and the assembly. The folder is the source directory of two Lake libraries; the module
`T30.N30.Net` is the file `T30/N30/Net.lean`.

| Path | Contents |
| --- | --- |
| [T30](T30) | The proof of the theorem for 30 points: 1,562 modules with 138,305 lines, written to be read. 1,031 of them lie directly in this folder and the others in the subfolders `Ball`, `CAP`, `Core`, `F30`, `Join30`, `Maps30`, `N30`, `Net`, `NetF`, `Pilot`, `R5`, `R6`, `Scan30`, `Shape`, `Signed30` and `Twin`. The table below sorts them by topic. |
| `T30/Certificates` | The data modules of the certificates. They belong to the same library, but they are not stored in this folder: `Certificates/unpack.py` writes them there from the archives of the release. See [Certificates/README.md](../Certificates/README.md). |
| [T30Reader.lean](T30Reader.lean) | The reader of the number files of the certificates. It only produces definitions and theorems for the kernel, which checks each of them. Lake compiles this module to native code (`precompileModules`), because it reads large files; it is not a part of the argument. |

The proof ends in [Showcase_WithProofs.lean](../Showcase_WithProofs.lean), which derives the theorem
`Thomson30Points.thomson_30_points` from `T30.thomson30` in
[T30/Join30/Final.lean](T30/Join30/Final.lean).

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean kernel
proves by evaluating the checker; the soundness theorem of the checker turns this into a statement
on real numbers. No file uses `native_decide`, `sorry` or an additional axiom.

## The modules of T30

The sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf); its Table 9
gives the theorem and the file for each statement of the text. The names of the modules are not
systematic. The table therefore names for each topic the modules to begin with, and the list at the end
of this page contains all modules of each topic. Theorem names are given without the prefix `T30` of
their namespace, except for names in the namespaces `Cert`, `F30`, `G16`, `Maps30`, `N30`, `Net`,
`Signed30`, `Thomson30` and `X3`, which have no such prefix.

| Topic | Modules | Lines | Contents, and where to begin |
| --- | ---: | ---: | --- |
| 1. Model, statement, minimizers | 9 | 641 | Sections 1 to 3 and 13. Configurations and the energy ([Model](T30/Model.lean)), the statement of the theorem (`Thomson30.Statement`, [Signed30.Showcase](T30/Signed30/Showcase.lean)), existence of a minimizer (`exists_minimizer`, [Minimizer](T30/Minimizer.lean)), the equations of equilibrium (`stationary_of_minimizes`, [Stationary](T30/Stationary.lean)), and the end of the proof ([Conclusion](T30/Conclusion.lean); `Join30.close`, [Join30.Close](T30/Join30/Close.lean); `thomson30`, [Join30.Final](T30/Join30/Final.lean)). |
| 2. General arithmetic | 11 | 2,153 | Section 2.4. Packed natural numbers, interval arithmetic and positive semidefinite matrices ([CAP.Core.Packed](T30/CAP/Core/Packed.lean), [CAP.Interval.Kernel](T30/CAP/Interval/Kernel.lean), [Ball.MatrixSound](T30/Ball/MatrixSound.lean)). |
| 4. The configuration | 18 | 1,496 | Section 4. The fourteen numbers and the solution of the equations of equilibrium near them (`Signed30.Orbit.exists_unique_reference`, [Signed30.OrbitRoot](T30/Signed30/OrbitRoot.lean)), its energy and inner products (`Signed30.Orbit.energy_bounds`, `Signed30.Orbit.gram_close`, [Signed30.OrbitValues](T30/Signed30/OrbitValues.lean)). The rational data are in [Signed30.OrbitData](T30/Signed30/OrbitData.lean). |
| 4b. The shape and the decimal places | 6 | 1,206 | Section 4. The polyhedron (`Shape.polyhedron`, [Shape.Polyhedron](T30/Shape/Polyhedron.lean)), the symmetry group (`Shape.symmetry_group`, [Shape.Group](T30/Shape/Group.lean)), and the 100 decimal places of the fourteen numbers and of the energy (`Shape.Digit.numbers`, `Shape.Digit.energy`, [Shape.Digits](T30/Shape/Digits.lean)). |
| 5a. Comparison near the configuration | 33 | 6,189 | Sections 5.1 to 5.4. The nearest copy of the configuration (`Net.exists_nearest`, [Net.Nearest](T30/Net/Nearest.lean)), the identity for the energies (`Net.force_identity_dot`, [Net.Force](T30/Net/Force.lean)), the sum of the inequalities ([Net.Main](T30/Net/Main.lean)), the quadratic form and its comparison with the bisecting planes ([NetF.K](T30/NetF/K.lean), [NetF.C](T30/NetF/C.lean)), and the form for a box (`Ball.Cert.Packed.hasNet`, [NetJoin](T30/NetJoin.lean)). |
| 5b. Certificate of the comparison | 137 | 9,901 | Sections 5.4 and 5.5. The thirteen pieces for the nine centres (the modules `N30.…` with the matrices and the polynomials, the modules `F30.…` with the forms and the planes) and the comparison (`F30.tube30`, [F30.Net](T30/F30/Net.lean)). The modules `R5.…` contain the tables of the polynomials and the test for the inner products (`Ball.Cert.Packed.exterior`, [R5.Packed](T30/R5/Packed.lean)). |
| 6a. Harmonic bounds | 5 | 513 | Section 6.1. Legendre polynomials, the addition theorem for spherical harmonics, and lower bounds for sums over all pairs of points (`series_pairs`, `zonal_marks`, [Harmonic](T30/Harmonic.lean)). |
| 6b. Distances | 135 | 13,327 | Sections 6.2 to 6.4. Bounds with marked points: the least distance (`Two.separation30`, [Separation30](T30/Separation30.lean)), the ball in the convex hull (`Two.support30`, [Support30](T30/Support30.lean)), long edges (`Two.longest30`, [Longest30](T30/Longest30.lean); `Two.side16_30`, [Side30](T30/Side30.lean)), and short pairs (`Two.exposure30`, [Exposure30](T30/Exposure30.lean)). The data are in the modules of this topic. |
| 7. The triangulation of the convex hull | 84 | 7,604 | Section 7. The convex hull as a triangulation of the sphere (`CaseGeometry.boundary_facets`, [HullFacetSets](T30/HullFacetSets.lean)), no vertex of degree three (`noThree30`, [NoThree30](T30/NoThree30.lean)), three-cycles are faces (`CaseGeometry.Faceted.facial`, [Facial](T30/Facial.lean)), two adjacent faces (`turn_sign`, [FanEdge](T30/FanEdge.lean); `eligible_unique`, [Crossing](T30/Crossing.lean)), common neighbours (`common_of_min`, [R6.Pair30](T30/R6/Pair30.lean)), and the summary [Geometry30](T30/Geometry30.lean). |
| 8a. Energy bound for a fixed triangulation | 11 | 1,286 | Sections 8.1 and 8.2. The inequality (`Face.Price.hull_bound`, [HullEnergy](T30/HullEnergy.lean)) and the bound for the function of one face on a cell (`Face.Branch.cell_lower`, [CellLower](T30/CellLower.lean)). |
| 8b. Adjacent vertices of degree four | 43 | 2,732 | Section 8.3. The checker for the two adjacent stars and the bound (`Quad.sufficient`, [QuadConclude](T30/QuadConclude.lean); `test2_30`, [Test2](T30/Test2.lean)). |
| 9a. Large degrees | 98 | 4,507 | Section 9.2. Degrees at most eight (`degree30`, [R6.P11](T30/R6/P11.lean)) and at most two vertices of degree eight (`eights30`, [R6.P12](T30/R6/P12.lean)), together `degrees_of_min` ([R6.Finish](T30/R6/Finish.lean)). The certificates are described in [R6.Degrees](T30/R6/Degrees.lean); the modules with a final `N` or `T`, with or without a digit, contain the parts of the two certificates. |
| 9b. The classes | 4 | 135 | Section 9.3. The numbers of vertices of each degree (`Census.complete`, [Count15](T30/Count15.lean)), and what is known of the triangulation of a minimizer before the search ([R6.Actual](T30/R6/Actual.lean), [R6.Classes](T30/R6/Classes.lean)). |
| 10a. The checker for the function of a face | 120 | 10,155 | Sections 8.2, 9.1 and 10.2. Lower bounds for the function of a face for all lengths of its sides, with interval arithmetic for many cells at once ([Alg16](T30/Alg16.lean), [Interval16](T30/Interval16.lean), [Combine16](T30/Combine16.lean), [Trial16](T30/Trial16.lean)). The tables of the search and of the labels use it. |
| 10b. The tables of the faces | 41 | 2,988 | Sections 10.2 and 11. The values of the faces for the search (`X3.facesPaid`, [FacesPaid](T30/FacesPaid.lean)), what they say about the energy (`X3.fold`, [FoldBridge](T30/FoldBridge.lean)), and the table for the labels (`X3.labelB`, [Label30B](T30/Label30B.lean)). The modules with the final number 13 contain the sums over the corners at a vertex. |
| 10c. Partial triangulations and the steps of the search | 35 | 2,830 | Section 10. The state of the search as natural numbers, the reasons to stop, and the first soundness theorem ([Core.Model](T30/Core/Model.lean), [Discharge](T30/Discharge.lean)). |
| 10d. Many branches at once | 101 | 8,758 | Section 10.4. The program that treats many partial triangulations with one operation, with the tables of faces and stars, and the proof that it agrees with the steps of the search ([Candidates](T30/Candidates.lean), [CapacityAll](T30/CapacityAll.lean), [StarNet](T30/StarNet.lean), [Route](T30/Route.lean)). This copy of the program is for triangulations with at most one vertex of degree eight. |
| 10e. Holes, first star and mirror image | 26 | 2,934 | Sections 10.1 and 10.3. The third vertex at a hole (`Search.Surface.same_hole`, [GeoTopo](T30/GeoTopo.lean)), the choice of the first vertex (`Search.Surface.pickSeed`, [GeoSelect](T30/GeoSelect.lean)), and the starting words (`Search.Surface.rootCoverage`, [GeoRoot](T30/GeoRoot.lean)). |
| 10f. Search with values of the faces | 21 | 3,004 | Section 10.2. The program that adds the values of the faces during the search ([OptEnd](T30/OptEnd.lean)). It can also count prices of the stars; these are zero here. |
| 10g. The results of the search | 27 | 3,269 | Section 10.4. The pieces of the search are joined for each class ([Scan30.SingleLaw](T30/Scan30/SingleLaw.lean), [Scan30.DoubleLaw](T30/Scan30/DoubleLaw.lean), [Scan30.SingleWalk](T30/Scan30/SingleWalk.lean)), the step from a search to the triangulation of a minimizer ([Scan30.Closing](T30/Scan30/Closing.lean)), and the statement for all classes (`Closing.hulls`, [Scan30.Live](T30/Scan30/Live.lean); `Join30.within`, [Join30.Lists](T30/Join30/Lists.lean)). |
| 10h. The copy of the search for two vertices of degree eight | 166 | 16,267 | Section 10.4. The folder `Twin` contains a second copy of the program and of its soundness theorems. It allows two vertices of degree eight ([Twin.Entry](T30/Twin/Entry.lean), [Twin.Free](T30/Twin/Free.lean)). |
| 11. Single triangulations | 34 | 2,244 | Section 11. The bounds with one label and with mixtures of labels for each vertex (`Labels.Plain.quick_deletes`, [QuickProof](T30/QuickProof.lean); `Labels.Mix.deletes`, [MixedProof](T30/MixedProof.lean)), and the triangulations that remain (`Maps30.sound`, [Maps30.Core](T30/Maps30/Core.lean); `Maps30.keys`, [Maps30.Keys](T30/Maps30/Keys.lean)). |
| 12a. Boxes: the inequality and the arithmetic | 260 | 18,129 | Section 12. The data of a box (`Cert.Data`, [Check](T30/Check.lean)) and their connection with the chords ([BillFields](T30/BillFields.lean)), and the bounds at the edges and at the pairs that are not edges, for many of them at once ([ColumnEnd](T30/ColumnEnd.lean), [FixInvoice](T30/FixInvoice.lean)). |
| 12b. Boxes: the function of a face on a grid | 113 | 12,722 | Section 12.2. Lower bounds of the angles and of the function of a face at the nodes of a grid, the step from the nodes to all lengths in a box ([NodeLower9](T30/NodeLower9.lean), [Swift](T30/Swift.lean)), and the lower bound for the energy in the box (`Node.lowerSum9`, [FaceSum9](T30/FaceSum9.lean)). The modules [Lazy](T30/Lazy.lean) and [LazyEq](T30/LazyEq.lean) contain the same functions in a form that the kernel evaluates faster, with the proof that they are equal. |
| 12c. Assembly of the boxes and of the proof | 24 | 3,315 | Sections 12.2, 12.3 and 13. The bound for one box is turned into the statement on congruence (`Assembly.Production.pay9`, [BoxPay](T30/BoxPay.lean)), the list of the triangulations with their boxes ([BoxWhole](T30/BoxWhole.lean)), and the parts of the theorem as named statements ([R6.Assembly](T30/R6/Assembly.lean), [R6.Ledger](T30/R6/Ledger.lean)). |

## Parts of the certificates

The archives of the release have five parts. The modules that contain their checkers are in the
following topics.

| Part | Contents | Topics |
| --- | --- | --- |
| Faces | the two tables for the values of a face | 10a, 10b |
| Search | the searches through the partial triangulations | 10c to 10h |
| Triangulations | the bounds for the triangulations that the search leaves, and the lists of the last 795 | 11 |
| Boxes | the 6,523 certificates for boxes, and the tables of lower bounds for the function of a face that all boxes use | 12a, 12b, 12c |
| Other | the comparison near the configuration, the adjacent vertices of degree four, the vertices of large degree, and the remaining small certificates | 4, 5b, 8b, 9a |

## Names in the comments

| Name | Meaning |
| --- | --- |
| `P1` to `P30`, `A02`, `A04`, `A10`, `C01`, `C06` | Numbers of the statements and certificates in an earlier plan of the proof. They are not used in the text. |
| hull, `Faceted` | A triangulation of the sphere whose vertices are the points of a minimizer; the text calls it a hull triangulation (Section 7.1). |
| dart, tile, star, rim, spoke | A dart is an edge with a direction, a tile is a face, the star of a vertex consists of the faces at this vertex, the rim is the cycle of its neighbours, and the spokes are the edges from the vertex to them. |
| colour, hue, word | The colour of a vertex is a number that depends on its degree, and a word is the cyclic sequence of the colours of the neighbours (Section 9.1). |
| fee, price, bill, charge, debit, credit, toll | Amounts of energy that a face, a vertex or an edge contributes to a sum. Transfers have opposite signs at the two places that they connect. |
| lane | A part of a natural number with a fixed number of binary digits. One operation on the whole number acts on all lanes at once. |
| book, page, bank, tape, roster | Lists of stored data, usually packed in a few natural numbers. |
| guard | A bound that shows that the point under consideration is outside the region of the comparison in Section 5. |
| net, centre | The nine explicit configurations of Section 5, and the balls around their matrices of inner products. |
| `T28`, `Lean4CAP` | Two other projects from which some lemmas were adapted. |

## All modules by topic

<details>
<summary>1. Model, statement, minimizers (9 modules)</summary>

`Conclusion`, `Join30.Close`, `Join30.Final`, `Minimizer`, `Model`, `Reduce30`, `Showcase30`, `Signed30.Showcase`, `Stationary`

</details>

<details>
<summary>2. General arithmetic (11 modules)</summary>

`Ball.Dominant`, `Ball.Hex`, `Ball.Kernel`, `Ball.MatrixSound`, `Ball.Triangular`, `CAP.Core.Packed`, `CAP.Core.PackedLemmas`, `CAP.Interval.Ball`, `CAP.Interval.Kernel`, `R5.Force`, `SignedBase`

</details>

<details>
<summary>4. The configuration (18 modules)</summary>

`OrbitValues`, `Signed30.NetReady`, `Signed30.OrbitBounds`, `Signed30.OrbitBox`, `Signed30.OrbitCheck`, `Signed30.OrbitData`, `Signed30.OrbitDeriv`, `Signed30.OrbitEnclose`, `Signed30.OrbitExact`, `Signed30.OrbitFrame`, `Signed30.OrbitJoin`, `Signed30.OrbitKernel`, `Signed30.OrbitLip`, `Signed30.OrbitNet`, `Signed30.OrbitReal`, `Signed30.OrbitRoot`, `Signed30.OrbitSymmetry`, `Signed30.OrbitValues`

</details>

<details>
<summary>4b. The shape and the decimal places (6 modules)</summary>

`Shape.Defs`, `Shape.DigitBase`, `Shape.DigitKernel`, `Shape.Digits`, `Shape.Group`, `Shape.Polyhedron`

</details>

<details>
<summary>5a. Comparison near the configuration (33 modules)</summary>

`Ball.Align`, `Ball.Align0`, `Ball.Bern`, `Ball.Bits`, `Ball.Curve`, `Ball.Data`, `Ball.Duel`, `Ball.Endpoint`, `Ball.Force`, `Ball.Guard`, `Ball.Halves`, `Ball.Slot`, `Ball.Sound`, `Net.Basic`, `Net.Cut`, `Net.Force`, `Net.Geo`, `Net.Join`, `Net.K`, `Net.KC`, `Net.Main`, `Net.Nearest`, `Net.Pos`, `Net.Pull`, `Net.S`, `Net.Sum`, `Net.Table`, `NetF.A`, `NetF.B`, `NetF.C`, `NetF.K`, `NetGrams`, `NetJoin`

</details>

<details>
<summary>5b. Certificate of the comparison (137 modules)</summary>

`F30.Net`, `F30.RCell`, `F30.RCells`, `F30.RE0`, `F30.RForms`, `F30.RGeo`, `F30.RX2Cell`, `F30.RX2Cells`, `F30.RX2E0`, `F30.RX2Forms`, `F30.RX2Geo`, `F30.RX4Cell`, `F30.RX4Cells`, `F30.RX4E0`, `F30.RX4Forms`, `F30.RX4Geo`, `F30.RX4iCell`, `F30.RX4iCells`, `F30.RX4iE0`, `F30.RX4iForms`, `F30.RX4iGeo`, `F30.SCell`, `F30.SCells`, `F30.SE0`, `F30.SForms`, `F30.SGeo`, `F30.ST2Cell`, `F30.ST2Cells`, `F30.ST2E0`, `F30.ST2Forms`, `F30.ST2Geo`, `F30.ST2iCell`, `F30.ST2iCells`, `F30.ST2iE0`, `F30.ST2iForms`, `F30.ST2iGeo`, `F30.TCell`, `F30.TCells`, `F30.TE0`, `F30.TForms`, `F30.TGeo`, `F30.TR3Cell`, `F30.TR3Cells`, `F30.TR3E0`, `F30.TR3Forms`, `F30.TR3Geo`, `F30.XCell`, `F30.XCells`, `F30.XE0`, `F30.XForms`, `F30.XGeo`, `F30.XS2Cell`, `F30.XS2Cells`, `F30.XS2E0`, `F30.XS2Forms`, `F30.XS2Geo`, `F30.XS2iCell`, `F30.XS2iCells`, `F30.XS2iE0`, `F30.XS2iForms`, `F30.XS2iGeo`, `N30.Frame`, `N30.Gram`, `N30.Points`, `N30.R`, `N30.RAll`, `N30.RGeo`, `N30.RPsd`, `N30.RX2`, `N30.RX2All`, `N30.RX2Geo`, `N30.RX2Psd`, `N30.RX4`, `N30.RX4All`, `N30.RX4Geo`, `N30.RX4Psd`, `N30.RX4i`, `N30.RX4iAll`, `N30.RX4iGeo`, `N30.RX4iPsd`, `N30.S`, `N30.SAll`, `N30.SGeo`, `N30.SPsd`, `N30.ST2`, `N30.ST2All`, `N30.ST2Geo`, `N30.ST2Psd`, `N30.ST2i`, `N30.ST2iAll`, `N30.ST2iGeo`, `N30.ST2iPsd`, `N30.T`, `N30.TAll`, `N30.TGeo`, `N30.TPsd`, `N30.TR3`, `N30.TR3All`, `N30.TR3Geo`, `N30.TR3Psd`, `N30.X`, `N30.XAll`, `N30.XB`, `N30.XBAll`, `N30.XBEnd`, `N30.XBGeo`, `N30.XBPsd`, `N30.XC0`, `N30.XC83`, `N30.XGeo`, `N30.XPsd`, `N30.XS2`, `N30.XS2All`, `N30.XS2Geo`, `N30.XS2Psd`, `N30.XS2i`, `N30.XS2iAll`, `N30.XS2iGeo`, `N30.XS2iPsd`, `R5.B`, `R5.C`, `R5.D`, `R5.G`, `R5.K`, `R5.Meta`, `R5.P1`, `R5.P2`, `R5.P3`, `R5.P4`, `R5.Packed`, `R5.Poly`, `R5.R`, `R5.Range`, `R5.S`, `R5.Slot`, `R5.SlotK`, `R5.SlotS`

</details>

<details>
<summary>6a. Harmonic bounds (5 modules)</summary>

`Harmonic`, `ZonalAddition`, `ZonalFeatures`, `ZonalLegendre`, `ZonalRotation`

</details>

<details>
<summary>6b. Distances (135 modules)</summary>

`Bounds`, `CapBase`, `Exposure30`, `ExposureBasic`, `ExposureCase0`, `ExposureCase1`, `ExposureCase10`, `ExposureCase11`, `ExposureCase12`, `ExposureCase13`, `ExposureCase14`, `ExposureCase2`, `ExposureCase3`, `ExposureCase4`, `ExposureCase5`, `ExposureCase6`, `ExposureCase7`, `ExposureCase8`, `ExposureCase9`, `ExposureData`, `LeastSpread`, `LongNormal`, `LongPair`, `LongSide`, `LongSound`, `LongStep`, `Longest30`, `PlaneA0`, `PlaneA1`, `PlaneA10`, `PlaneA11`, `PlaneA12`, `PlaneA2`, `PlaneA3`, `PlaneA4`, `PlaneA5`, `PlaneA6`, `PlaneA7`, `PlaneA8`, `PlaneA9`, `PlaneC0`, `PlaneC1`, `PlaneC2`, `PlaneC3`, `PlaneC4`, `PlaneC5`, `PlaneC6`, `PlaneC7`, `PlaneL0`, `PlaneL1`, `PlaneL2`, `PlaneL3`, `PlaneL4`, `PlaneL5`, `R6.Dis`, `R6.Dis5340`, `R6.Dis5370`, `R6.Dis5380`, `R6.Dis5385`, `R6.Disjoint`, `R6.Gain`, `Sep485`, `Sep512`, `Sep525`, `Sep528`, `Sep529`, `Sep530`, `SepBase`, `SepStep`, `Separation30`, `SeriesA`, `SeriesC`, `SeriesL`, `Side30`, `SpreadPlane`, `StepsA`, `StepsC`, `StepsL`, `Support30`, `TriCert`, `TriData30`, `TwoBound`, `TwoBoxes`, `TwoCap`, `TwoCells`, `TwoChecks`, `TwoExpose`, `TwoExposure`, `TwoFeature`, `TwoFour`, `TwoFourBase`, `TwoFourCell`, `TwoFourEnergy`, `TwoFourFree`, `TwoFourPair`, `TwoGram`, `TwoGramTable`, `TwoHeight`, `TwoLane`, `TwoLegendre`, `TwoLegendreTable`, `TwoLift`, `TwoMarkShift`, `TwoMarks`, `TwoNode`, `TwoNormal`, `TwoPack`, `TwoPackSound`, `TwoPair`, `TwoPairMain`, `TwoPairReal`, `TwoPairRel`, `TwoPairScal`, `TwoPlane`, `TwoPoly`, `TwoPolySound`, `TwoRad4`, `TwoRadial`, `TwoRadialTable`, `TwoShift`, `TwoShiftPoly`, `TwoSide`, `TwoSideSound`, `TwoStep`, `TwoStrip`, `TwoStripSound`, `TwoSupport`, `TwoTab`, `TwoTabSound`, `TwoTable`, `TwoTableMain`, `TwoTableSound`, `TwoThree`, `TwoTri`, `TwoTriSound`

</details>

<details>
<summary>7. The triangulation of the convex hull (84 modules)</summary>

`Corners`, `Crossing`, `DiskCone`, `DiskCount`, `DiskFlow`, `DiskMetric`, `DiskPlane`, `Eligible`, `Facial`, `FanEdge`, `FanPlane`, `FanUnique`, `FourLink`, `FourPatch`, `FourRim`, `FourRing`, `Geometry30`, `GeometryHullInterior`, `GlobalAtlas`, `GlobalContract`, `GlobalDarts`, `GlobalHull`, `HullBoundarySimplex`, `HullBoundaryTiles`, `HullCircleCoordinates`, `HullCircularGaps`, `HullCircularOrder`, `HullCliqueBasis`, `HullCliqueTile`, `HullCounts`, `HullDartEncoding`, `HullDartMap`, `HullEdgeIncidence`, `HullEdgeNeighborhood`, `HullEdgesDisjoint`, `HullEulerColors`, `HullEulerInequality`, `HullEulerPhysical`, `HullEulerSectors`, `HullFaceSupport`, `HullFacetIntersections`, `HullFacetPivot`, `HullFacetSets`, `HullFanCoordinates`, `HullFanCover`, `HullFanOverlap`, `HullLinkCycle`, `HullLinkSuccessor`, `HullLowerDegree`, `HullMask`, `HullMeshConnected`, `HullNeighborAzimuth`, `HullNeighborhoodCycle`, `HullOrientedSides`, `HullPhysicalAngles`, `HullPlanarFan`, `HullPolygonTiles`, `HullRadialProjection`, `HullSecondTriangle`, `HullShortestSector`, `HullSignedAtlas`, `HullSupportingCells`, `HullTangentFrame`, `HullTangentSectors`, `HullTileCones`, `HullTileIntersections`, `HullTriangularShell`, `Mask`, `NoThree30`, `PhysicalFace`, `PhysicalOrientation`, `PhysicalPairedFace`, `R6.Angles`, `R6.Cap`, `R6.Expose`, `R6.Frame`, `R6.Pair30`, `Star`, `TileCount`, `TileSum`, `TriAngles`, `TriEnergy`, `TriJoin`, `TriStar`

</details>

<details>
<summary>8a. Energy bound for a fixed triangulation (11 modules)</summary>

`CellLower`, `Charge`, `ChargeSum`, `ChordCurvature`, `ChordJet`, `FaceAngle`, `FaceCell`, `FaceCos`, `HullEnergy`, `P16Real`, `PriceForm`

</details>

<details>
<summary>8b. Adjacent vertices of degree four (43 modules)</summary>

`ColourBound`, `QuadAngle`, `QuadAxes0`, `QuadAxes1`, `QuadAxes10`, `QuadAxes2`, `QuadAxes3`, `QuadAxes4`, `QuadAxes5`, `QuadAxes6`, `QuadAxes7`, `QuadAxes8`, `QuadAxes9`, `QuadBands`, `QuadBox`, `QuadBoxSound`, `QuadCalc`, `QuadCheck`, `QuadConclude`, `QuadCut`, `QuadData`, `QuadDone`, `QuadFamily0`, `QuadFamily1`, `QuadFamily2`, `QuadFamily3`, `QuadGeom`, `QuadGrad`, `QuadLocal`, `QuadMv`, `QuadOutside`, `QuadParts`, `QuadPatchCost`, `QuadPlane`, `QuadRadial`, `QuadRows`, `QuadTest`, `QuadTotal`, `QuadTree`, `Test2`, `TwoColour`, `WideData`, `WideRad`

</details>

<details>
<summary>9a. Large degrees (98 modules)</summary>

`R6.AnglesPack`, `R6.Blocks`, `R6.Checks`, `R6.Cost`, `R6.CoverN`, `R6.CoverN0`, `R6.CoverN1`, `R6.CoverT`, `R6.CoverT0`, `R6.CoverT1`, `R6.CoverT2`, `R6.Degrees`, `R6.Express`, `R6.FacesN`, `R6.FacesT`, `R6.Fan`, `R6.FastPoint`, `R6.Fence`, `R6.Fetch`, `R6.Finish`, `R6.Fit`, `R6.Fold`, `R6.Forest`, `R6.Fraction`, `R6.GateN4`, `R6.GateN5`, `R6.GateN6`, `R6.GateT4`, `R6.GateT5`, `R6.GateT6`, `R6.GateT7`, `R6.GateT8`, `R6.Grid`, `R6.HarmN`, `R6.HarmT`, `R6.KGate`, `R6.KeysN`, `R6.KeysN0`, `R6.KeysT`, `R6.KeysT0`, `R6.KeysT1`, `R6.Knots`, `R6.Kron`, `R6.Lanes`, `R6.Leg35`, `R6.LimitT`, `R6.Market`, `R6.Maximum`, `R6.Order`, `R6.Outer`, `R6.OuterBound`, `R6.OuterN`, `R6.OuterT`, `R6.P11`, `R6.P12`, `R6.PassedN`, `R6.PassedT`, `R6.Patch`, `R6.PayN`, `R6.PayN0`, `R6.PayN1`, `R6.PayT`, `R6.PayT0`, `R6.PayT1`, `R6.Pieces`, `R6.PlanN`, `R6.PlanT`, `R6.PlaneN`, `R6.PlaneT`, `R6.Point`, `R6.PointsN`, `R6.PointsN0`, `R6.PointsN1`, `R6.PointsN2`, `R6.PointsT`, `R6.PointsT0`, `R6.PointsT1`, `R6.PointsT2`, `R6.PointsT3`, `R6.PointsT4`, `R6.RadFee`, `R6.RailsN`, `R6.RailsN0`, `R6.RailsT`, `R6.RailsT0`, `R6.Range`, `R6.Ready`, `R6.RingSum`, `R6.Scatter`, `R6.Slices`, `R6.Spans`, `R6.Stars`, `R6.Surface`, `R6.TreesN`, `R6.Vector`, `R6.VerifiedN`, `R6.VerifiedT`, `R6.Wheel`

</details>

<details>
<summary>9b. The classes (4 modules)</summary>

`Count15`, `R6.Actual`, `R6.Classes`, `R6.Original`

</details>

<details>
<summary>10a. The checker for the function of a face (120 modules)</summary>

`Alg13`, `Alg16`, `Align16`, `Angular13`, `Arc4`, `ArcAngle`, `ArcBound`, `ArcSpeed`, `Area13`, `Axis16`, `Batch16`, `BookContract16`, `BookRaw16`, `Borrow16`, `BorrowGate16`, `Box16`, `BoxGate16`, `Bridge16`, `Cache16`, `Capacity16`, `Cash16`, `ChordQ`, `ChordSum`, `Combine16`, `Contract16`, `Core.Mixed`, `Corr16`, `Cuboid16`, `Dag16`, `DagRaw16`, `Deliver16`, `Div16`, `Edge`, `Entry34`, `Face13`, `FastBridge16`, `Faster`, `Full16`, `Gather16`, `Ge16`, `GenChunk`, `Geo`, `Gram16`, `Grid16`, `Header16`, `HitRails`, `Inherit16`, `Interval16`, `Key16`, `Knot13`, `Label`, `Lanes16`, `Linked16`, `Loss`, `Map16`, `Mask16`, `Memo16`, `Move16`, `Numbers`, `Ord16`, `Pages16`, `Parent16`, `Part16`, `Patch16`, `Pays16`, `Points16`, `Ports16`, `Projected`, `Pure16`, `Q13`, `QS16`, `R6.Jets`, `R6.Rail`, `Rat`, `RedArc`, `RedArcProof`, `RedGate`, `RedPage`, `RedPoint`, `Reuse16`, `Root4`, `Rounding4`, `Route16`, `RouteParent16`, `Same16`, `Scatter16`, `Share16`, `Signed16`, `Site13`, `Skip16`, `Slab16`, `Sort16`, `Speed`, `Strip`, `Tile16`, `TileSplit16`, `TiltBound`, `TiltBox`, `TiltCell`, `TiltClose`, `TiltCost`, `TiltFinish`, `TiltLink`, `TiltRoute`, `TiltSquare`, `TiltStock`, `Tips16`, `Tree16`, `Trial16`, `Vector16`, `Vertex13`, `Vtx16`, `WeightGate16`, `Wheels16`, `Width13`, `Width16`, `Windows16`, `Wire16`, `WireFees16`, `X2Fold`

</details>

<details>
<summary>10b. The tables of the faces (41 modules)</summary>

`Bill13`, `Blend13`, `Budget13`, `Cycle13`, `FaceBook30`, `FacesPaid`, `Fan17`, `Finish13`, `Fold17`, `FoldBridge`, `Gauge30`, `Gauge30Link`, `Hull13`, `Label30B`, `Layer13`, `Ledger30B`, `Matrix13`, `Mean13`, `Outer30Pedge`, `Outer30Pfoldf`, `Pack13`, `Paid13`, `Patches30B`, `PayRows30B`, `Plan13`, `Prices30B`, `Project13`, `Radial13`, `Rail30A`, `Rail30B`, `RailJoin30A`, `Rim13`, `Scheme30`, `Sector13`, `Share13`, `Short13`, `Slice`, `Spread13`, `Step13`, `Tariff30A`, `Tariff30B`

</details>

<details>
<summary>10c. Partial triangulations and the steps of the search (35 modules)</summary>

`Archive`, `Base`, `Bridge`, `Core.Model`, `Core.Plain`, `Defs`, `Discharge`, `End`, `Extract`, `ExtractBad`, `Fold`, `FoldBase`, `Forest`, `Inline`, `InlineCore`, `KernelRfl`, `Keys`, `Legal`, `Local`, `Match`, `Payments`, `Pins`, `Price30`, `Reach`, `Residual`, `ResidualBits`, `Restore`, `RestoreNat`, `Search`, `Signals`, `Spread`, `Stubs`, `Transport`, `TwoKernels`, `Wide`

</details>

<details>
<summary>10d. Many branches at once (101 modules)</summary>

`After`, `Aggregate`, `Atlas`, `Authentication`, `Before`, `Build`, `Candidates`, `Capacity`, `CapacityAll`, `Caps`, `Card`, `Chunks`, `Close`, `CloseLabel`, `Cover`, `Diagnose`, `EdgeRead`, `Edit`, `Exclusion`, `FitSweep`, `Flags`, `Forced`, `ForcedAll`, `GateGuard`, `Growth`, `Guarded`, `High`, `Hygiene`, `InitPass`, `Insert`, `Labels`, `Layout`, `Limb`, `Linear`, `Link`, `Lookup`, `Matrix`, `NextView`, `OneHot`, `Open`, `Options`, `Output`, `Pairs`, `Peel`, `Population`, `Post`, `Quota`, `RawGuards`, `Relay`, `RelayExit`, `RelayOne`, `RelayRun`, `RelayStamp`, `Room`, `RootWords`, `Route`, `RunProof`, `Safety`, `Sim`, `SimInsert`, `Slot`, `SlotAt`, `Split`, `Stage`, `StarArchive`, `StarBank`, `StarBytes`, `StarCenter`, `StarChecks`, `StarCycle`, `StarDigit`, `StarExclusion`, `StarGroup`, `StarLimb`, `StarLink`, `StarLookup`, `StarMask`, `StarMeaning`, `StarNet`, `StarPlace`, `StarRadius`, `StarRead`, `StarSettle`, `StarStrip`, `StarTrail`, `StarWalk`, `StarWord`, `Store`, `Stripe`, `Sums`, `Survive`, `Touch`, `Transpose`, `TreeCount`, `Trial`, `Upper`, `VBill`, `Verify`, `Visit`, `Widen`, `Width`

</details>

<details>
<summary>10e. Holes, first star and mirror image (26 modules)</summary>

`ClassEnd`, `GeoAtlas`, `GeoCanonical`, `GeoChart`, `GeoDead`, `GeoFan`, `GeoFormat`, `GeoFront`, `GeoInk`, `GeoLaw`, `GeoMatch`, `GeoNumber`, `GeoOrder`, `GeoPaint`, `GeoPatch`, `GeoPin`, `GeoReady`, `GeoRim`, `GeoRings`, `GeoRoot`, `GeoSeal`, `GeoSelect`, `GeoSite`, `GeoSlot`, `GeoTopo`, `GeoTrace`

</details>

<details>
<summary>10f. Search with values of the faces (21 modules)</summary>

`OptBill`, `OptBlend`, `OptCache`, `OptEdges`, `OptEnd`, `OptExit`, `OptFast`, `OptJoint`, `OptMarks`, `OptMemo`, `OptMixed`, `OptNibble`, `OptQ`, `OptRead`, `OptRise`, `OptSelect`, `OptSource`, `OptSwap`, `OptUnlock`, `YSparse`, `YSparseLaw`

</details>

<details>
<summary>10g. The results of the search (27 modules)</summary>

`Join30.Lists`, `Pilot.Initial`, `Pilot.Join`, `Pilot.Pay`, `Pilot.Wheel`, `Scan30.Closing`, `Scan30.DoubleCore`, `Scan30.DoubleEnd`, `Scan30.DoubleLaw`, `Scan30.DoublePick`, `Scan30.DoublePool`, `Scan30.DoublePrefix`, `Scan30.DoubleRoots`, `Scan30.DoubleWalk`, `Scan30.Empty`, `Scan30.EmptyTwin`, `Scan30.Lists`, `Scan30.Live`, `Scan30.SingleCore`, `Scan30.SingleEnd`, `Scan30.SingleLaw`, `Scan30.SinglePick`, `Scan30.SinglePool`, `Scan30.SinglePrefix`, `Scan30.SingleRoots`, `Scan30.SingleWalk`, `Scan30.Slices`

</details>

<details>
<summary>10h. The copy of the search for two vertices of degree eight (166 modules)</summary>

All modules of the folder [T30/Twin](T30/Twin). They have the names of the modules of the topics 10c to 10g of which they are copies, with the prefix `Twin.`. Without a counterpart are `Twin.Entry` and `Twin.Free`.

</details>

<details>
<summary>11. Single triangulations (34 modules)</summary>

`BindCode`, `BindWindow`, `LabelBridge`, `LabelClose`, `LabelCore`, `LabelDeletes`, `LabelLaw`, `LabelLedger`, `LabelMap`, `LabelSum`, `Maps30.All`, `Maps30.Check`, `Maps30.Core`, `Maps30.End`, `Maps30.Join`, `Maps30.Keys`, `Maps30.Link`, `MixNat`, `MixNatProof`, `Mixed`, `MixedProof`, `Plain`, `PlainClose`, `PlainDeletes`, `PlainProof`, `Plainedge1`, `QBit`, `QBlock`, `QCheck`, `QLegacy`, `QPublic`, `Quick`, `QuickProof`, `X3Route`

</details>

<details>
<summary>12a. Boxes: the inequality and the arithmetic (260 modules)</summary>

`Adjust`, `AggReady`, `AggStep`, `Angles4`, `AuxRad`, `Axes4`, `Axis4`, `AxisBlock`, `B4`, `Balance4`, `BankFast`, `Bill`, `BillFields`, `Binder4`, `Bit4`, `Block4`, `Blocks`, `BreakAt`, `BreakAway`, `BreakEnds`, `BreakPaid`, `BreakRat`, `BreakSum`, `Breaks4`, `Bridge4`, `Charges4`, `Check`, `Chunk4`, `Cleared4`, `Coeff4`, `Column4`, `ColumnAng`, `ColumnBill`, `ColumnCorner`, `ColumnCuts`, `ColumnDot`, `ColumnEnd`, `ColumnGrid`, `ColumnNode`, `ColumnPay`, `ColumnReal`, `ColumnSize`, `ColumnSum`, `ColumnTags`, `Common4`, `Compare4`, `Core.Charge`, `Coupled`, `CoupledVec`, `Dart4`, `Dchord`, `Dcompute`, `Ddecode`, `Debt`, `Deck4`, `DeckD`, `DeckI`, `DeckQ`, `DeckS`, `Dense32`, `DenseCheck`, `DenseDecode`, `DenseLower`, `DenseOuter`, `DensePack`, `DensePaid`, `DenseReal`, `DenseShared`, `Digits`, `Dmax`, `Dmix`, `Dshared`, `Dstep`, `Earned4`, `Edges`, `Endpoint4`, `Fast`, `Fee4`, `Fees4`, `Field4`, `FixAlpha`, `FixArcRange`, `FixArcSeries`, `FixBase`, `FixInverse`, `FixInvoice`, `FixJet`, `FixMul`, `FixReceipt`, `FixRoot`, `FixShape`, `FixSquare`, `FixedRadial`, `Frame`, `Gate4`, `GateJet`, `Grip4`, `GripA`, `GripBox`, `GripD`, `GripGate`, `GripJ`, `GripJoin`, `GripRow`, `Guard4`, `GuardAgg`, `GuardFix`, `GuardRow`, `GuardTicket`, `Harm`, `HarmData`, `Harmonic4`, `High4`, `Interval4`, `Inverses`, `IvCosts`, `JetAudit`, `JetComplete`, `JetCost`, `JetFixed`, `JetFlip`, `JetGuard`, `JetLayout`, `JetLift`, `JetMain`, `JetP`, `JetProj`, `JetRanges`, `JetRegion`, `JetRegular`, `JetShape`, `JetTabOK`, `JetTables`, `JetWeighted`, `JetWithin`, `JumpBlock`, `JumpBound`, `JumpCore`, `JumpLine`, `JumpMesh`, `JumpRamp`, `Key4`, `Knot23`, `KnotDelta`, `KnotDone`, `KnotRules`, `KnotTest`, `LaneAngles`, `LaneBill`, `LaneBranch`, `LaneCharge`, `LaneCurves`, `LaneNormalize`, `LanePenalty`, `LanePhysical`, `LaneSlack`, `LaneSlice`, `LaneSupport`, `LaneSurface`, `Lanes`, `Levels4`, `Lift5`, `Line4`, `LineEnc`, `LineJet`, `LinkBase4`, `Live4`, `Local4`, `LocalRows`, `Match4`, `Matrix4`, `Naturals`, `NetBox4`, `NetGeo4`, `NetStamp4`, `Normal4`, `Oct4`, `Offsets4`, `OuterRow`, `Overlay4`, `Own4`, `Pack4`, `PackedMax`, `PadCell4`, `PairMask`, `ParallelPay`, `PinMain`, `Pins4`, `Point`, `Poly`, `Pool5`, `PriceId4`, `Quad4`, `Rad32`, `RadLower`, `RadPack`, `RadReal`, `RawAngle`, `RawBill`, `RawBox`, `RawCost`, `RawEncl`, `RawGate`, `RawGeo`, `RawIV`, `RawJump`, `RawLine`, `RawOwn`, `RawPaid`, `RawSides`, `RealRoot`, `Receipt`, `Regroup4`, `Roles`, `Roll`, `RootSpot`, `RouteSound4`, `RowBill`, `Safe4`, `ScalarOct4`, `ScalarTerm4`, `Select4`, `Send4`, `Shift`, `Single4`, `Sizes128`, `SizesPages`, `Skip4`, `Slots4`, `Smooth23`, `Sp4`, `Sparse4`, `SpinSet`, `Spot4`, `SpotPrice`, `SpotRows`, `Strip4`, `Sum4`, `Ticket4`, `Tile4`, `TopN`, `Tree`, `TreeLink4`, `TreeNet4`, `TreeSound4`, `Trilinear`, `Turns4`, `UnitG`, `ValidBill`, `Validate4`, `Wave4`, `WaveBounds`, `WaveJoin`, `WaveMesh`, `WaveP`, `WaveParts`, `WaveRead`, `WaveSpan`, `WaveTest`, `Window`

</details>

<details>
<summary>12b. Boxes: the function of a face on a grid (113 modules)</summary>

`AllBeta11`, `Beta11`, `FaceSum9`, `GeoAngle10`, `GeoAxis10`, `GeoBlock10`, `GeoCheck10`, `GeoCos10`, `GeoCurve10`, `GeoFee10`, `GeoFinal10`, `GeoHeight10`, `GeoNodes10`, `GeoPack10`, `GeoTables10`, `GeoTile10`, `Hint10`, `Hint11`, `Knots11`, `Lazy`, `LazyEq`, `LoadL11`, `LoadR11`, `LoadU10`, `NodeAnalysis9`, `NodeApprox10`, `NodeBeta9`, `NodeBetaBlock10`, `NodeBlock9`, `NodeBoost10`, `NodeBound10`, `NodeBox10`, `NodeCaps10`, `NodeChild9`, `NodeCube10`, `NodeCurve9`, `NodeData10`, `NodeDead9`, `NodeDigits10`, `NodeEncode10`, `NodeError10`, `NodeExact10`, `NodeExpand10`, `NodeFan10`, `NodeFee10`, `NodeFeeCaps10`, `NodeFlagConst9`, `NodeFlags9`, `NodeFlat10`, `NodeGet10`, `NodeGram9`, `NodeGrid9`, `NodeHintProof10`, `NodeHop10`, `NodeInterp10`, `NodeJoint10`, `NodeK9`, `NodeLanes10`, `NodeLayout10`, `NodeLeg10`, `NodeLift10`, `NodeLift9`, `NodeLimits10`, `NodeLower9`, `NodeMask10`, `NodeNine9`, `NodePerm10`, `NodePitch9`, `NodePlaced10`, `NodePlan10`, `NodePlane10`, `NodePrice10`, `NodeRange9`, `NodeRaw10`, `NodeRead10`, `NodeReady10`, `NodeReal10`, `NodeRetry10`, `NodeRoot9`, `NodeRow10`, `NodeRule10`, `NodeScalar10`, `NodeScores10`, `NodeShape10`, `NodeSide10`, `NodeSlack10`, `NodeSorted10`, `NodeSpread10`, `NodeSum10`, `NodeTail10`, `NodeTensor10`, `NodeTest9`, `NodeToAxis10`, `NodeTuned10`, `NodeTwin10`, `NodeUnpack10`, `NodeValue9`, `NodeVisit10`, `NodeWalkProof10`, `NodeWidth10`, `NodeZ10`, `Quick11`, `Rail11`, `Rat11`, `Rated`, `Rec10`, `Sample11`, `Scalar11`, `Swift`, `SwiftEdge`, `SwiftOK`, `SwiftReal`, `Walk10`

</details>

<details>
<summary>12c. Assembly of the boxes and of the proof (24 modules)</summary>

`AllBills8`, `AllRoutes8`, `BoxCore`, `BoxFast`, `BoxImage`, `BoxJoin`, `BoxList`, `BoxPay`, `BoxRoutes`, `BoxShelf`, `BoxWhole`, `NetPaid8`, `PaidRoutes8`, `Payment8`, `R5.Mix`, `R6.ActualRun`, `R6.Assembly`, `R6.Common`, `R6.Dag`, `R6.Ledger`, `R6.Perm`, `R6.Reduce`, `Registry8`, `Wrap8`

</details>


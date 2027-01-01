module
public import T30.Rail30B
import T30.Certificates.Segment.Segment30BJ0
import T30.Certificates.Segment.Segment30BJ12
import T30.Certificates.Segment.Segment30BJ24
import T30.Certificates.Segment.Segment30BJ36
import T30.Certificates.Segment.Segment30BJ48
import T30.Certificates.Segment.Segment30BJ60
import T30.Certificates.Segment.Segment30BJ72
import T30.Certificates.Segment.Segment30BJ84
import T30.Certificates.Segment.Segment30BJ96
import T30.Certificates.Segment.Segment30BJ108
import T30.Certificates.Segment.Segment30BJ120
import T30.Certificates.Segment.Segment30BJ132
import T30.Certificates.Segment.Segment30BJ144
import T30.Certificates.Segment.Segment30BJ156
import T30.Certificates.Segment.Segment30BJ168
import T30.Certificates.Segment.Segment30BJ180
import T30.Certificates.Segment.Segment30BJ192
import T30.Certificates.Segment.Segment30BJ204
import T30.Certificates.Segment.Segment30BJ216
import T30.Certificates.Segment.Segment30BJ228
import T30.Certificates.Segment.Segment30BJ240
import T30.Certificates.Segment.Segment30BJ252
import T30.Certificates.Segment.Segment30BJ264
import T30.Certificates.Segment.Segment30BJ276
import T30.Certificates.Segment.Segment30BJ288
import T30.Certificates.Segment.Segment30BJ300
import T30.Certificates.Segment.Segment30BJ312
import T30.Certificates.Segment.Segment30BJ324
import T30.Certificates.Segment.Segment30BJ336
import T30.Certificates.Segment.Segment30BJ348
import T30.Certificates.Segment.Segment30BJ360
import T30.Certificates.Segment.Segment30BJ372
import T30.Certificates.Segment.Segment30BJ384
import T30.Certificates.Segment.Segment30BJ396
import T30.Certificates.Segment.Segment30BJ408
import T30.Certificates.Segment.Segment30BJ420
import T30.Certificates.Segment.Segment30BJ432
import T30.Certificates.Segment.Segment30BJ444
import T30.Certificates.Segment.Segment30BJ456
import T30.Certificates.Segment.Segment30BJ468
import T30.Certificates.Segment.Segment30BJ480
import T30.Certificates.Segment.Segment30BJ492
import T30.Certificates.Segment.Segment30BJ504
import T30.Certificates.Segment.Segment30BJ516
import T30.Certificates.Segment.Segment30BJ528
import T30.Certificates.Segment.Segment30BJ540
import T30.Certificates.Segment.Segment30BJ552
import T30.Certificates.Segment.Segment30BJ564
import T30.Certificates.Segment.Segment30BJ576
import T30.Certificates.Segment.Segment30BJ588
@[expose] public section
open T30 T30.Lanes
namespace X3.RailB
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16.ProdB
private def lookup (src : Axes.Source) (i : ℕ) :=
   let a := whole.pool i
   Axes.Segment.ok src whole.f ⟨whole.g.size,whole.g.ends⟩ whole.W
     ⟨a.k,⟨a.a.N,a.a.D,a.a.V,a.a.B⟩,a.b,a.j⟩
private theorem peg (g : Axes.Source) (p : ℕ → Bool) (start n : ℕ)
    (u : Segment30BJ0.src=g) (e : lookup g=p)
    (v : (List.range n).all (fun i => p (start+i))=true) : Trial.All item start n := by
  subst p
  subst g
  exact ofAll fun i hi => List.all_eq_true.mp v i (List.mem_range.mpr hi)
private theorem ticket0 : Trial.All item 0 12 := peg Segment30BJ0.src Segment30BJ0.ok 0 12 rfl rfl Segment30BJ0.accepted
private theorem ticket12 : Trial.All item 12 12 := peg Segment30BJ12.src Segment30BJ12.ok 12 12 rfl rfl Segment30BJ12.accepted
private theorem ticket24 : Trial.All item 24 12 := peg Segment30BJ24.src Segment30BJ24.ok 24 12 rfl rfl Segment30BJ24.accepted
private theorem ticket36 : Trial.All item 36 12 := peg Segment30BJ36.src Segment30BJ36.ok 36 12 rfl rfl Segment30BJ36.accepted
private theorem ticket48 : Trial.All item 48 12 := peg Segment30BJ48.src Segment30BJ48.ok 48 12 rfl rfl Segment30BJ48.accepted
private theorem ticket60 : Trial.All item 60 12 := peg Segment30BJ60.src Segment30BJ60.ok 60 12 rfl rfl Segment30BJ60.accepted
private theorem ticket72 : Trial.All item 72 12 := peg Segment30BJ72.src Segment30BJ72.ok 72 12 rfl rfl Segment30BJ72.accepted
private theorem ticket84 : Trial.All item 84 12 := peg Segment30BJ84.src Segment30BJ84.ok 84 12 rfl rfl Segment30BJ84.accepted
private theorem ticket96 : Trial.All item 96 12 := peg Segment30BJ96.src Segment30BJ96.ok 96 12 rfl rfl Segment30BJ96.accepted
private theorem ticket108 : Trial.All item 108 12 := peg Segment30BJ108.src Segment30BJ108.ok 108 12 rfl rfl Segment30BJ108.accepted
private theorem ticket120 : Trial.All item 120 12 := peg Segment30BJ120.src Segment30BJ120.ok 120 12 rfl rfl Segment30BJ120.accepted
private theorem ticket132 : Trial.All item 132 12 := peg Segment30BJ132.src Segment30BJ132.ok 132 12 rfl rfl Segment30BJ132.accepted
private theorem ticket144 : Trial.All item 144 12 := peg Segment30BJ144.src Segment30BJ144.ok 144 12 rfl rfl Segment30BJ144.accepted
private theorem ticket156 : Trial.All item 156 12 := peg Segment30BJ156.src Segment30BJ156.ok 156 12 rfl rfl Segment30BJ156.accepted
private theorem ticket168 : Trial.All item 168 12 := peg Segment30BJ168.src Segment30BJ168.ok 168 12 rfl rfl Segment30BJ168.accepted
private theorem ticket180 : Trial.All item 180 12 := peg Segment30BJ180.src Segment30BJ180.ok 180 12 rfl rfl Segment30BJ180.accepted
private theorem ticket192 : Trial.All item 192 12 := peg Segment30BJ192.src Segment30BJ192.ok 192 12 rfl rfl Segment30BJ192.accepted
private theorem ticket204 : Trial.All item 204 12 := peg Segment30BJ204.src Segment30BJ204.ok 204 12 rfl rfl Segment30BJ204.accepted
private theorem ticket216 : Trial.All item 216 12 := peg Segment30BJ216.src Segment30BJ216.ok 216 12 rfl rfl Segment30BJ216.accepted
private theorem ticket228 : Trial.All item 228 12 := peg Segment30BJ228.src Segment30BJ228.ok 228 12 rfl rfl Segment30BJ228.accepted
private theorem ticket240 : Trial.All item 240 12 := peg Segment30BJ240.src Segment30BJ240.ok 240 12 rfl rfl Segment30BJ240.accepted
private theorem ticket252 : Trial.All item 252 12 := peg Segment30BJ252.src Segment30BJ252.ok 252 12 rfl rfl Segment30BJ252.accepted
private theorem ticket264 : Trial.All item 264 12 := peg Segment30BJ264.src Segment30BJ264.ok 264 12 rfl rfl Segment30BJ264.accepted
private theorem ticket276 : Trial.All item 276 12 := peg Segment30BJ276.src Segment30BJ276.ok 276 12 rfl rfl Segment30BJ276.accepted
private theorem ticket288 : Trial.All item 288 12 := peg Segment30BJ288.src Segment30BJ288.ok 288 12 rfl rfl Segment30BJ288.accepted
private theorem ticket300 : Trial.All item 300 12 := peg Segment30BJ300.src Segment30BJ300.ok 300 12 rfl rfl Segment30BJ300.accepted
private theorem ticket312 : Trial.All item 312 12 := peg Segment30BJ312.src Segment30BJ312.ok 312 12 rfl rfl Segment30BJ312.accepted
private theorem ticket324 : Trial.All item 324 12 := peg Segment30BJ324.src Segment30BJ324.ok 324 12 rfl rfl Segment30BJ324.accepted
private theorem ticket336 : Trial.All item 336 12 := peg Segment30BJ336.src Segment30BJ336.ok 336 12 rfl rfl Segment30BJ336.accepted
private theorem ticket348 : Trial.All item 348 12 := peg Segment30BJ348.src Segment30BJ348.ok 348 12 rfl rfl Segment30BJ348.accepted
private theorem ticket360 : Trial.All item 360 12 := peg Segment30BJ360.src Segment30BJ360.ok 360 12 rfl rfl Segment30BJ360.accepted
private theorem ticket372 : Trial.All item 372 12 := peg Segment30BJ372.src Segment30BJ372.ok 372 12 rfl rfl Segment30BJ372.accepted
private theorem ticket384 : Trial.All item 384 12 := peg Segment30BJ384.src Segment30BJ384.ok 384 12 rfl rfl Segment30BJ384.accepted
private theorem ticket396 : Trial.All item 396 12 := peg Segment30BJ396.src Segment30BJ396.ok 396 12 rfl rfl Segment30BJ396.accepted
private theorem ticket408 : Trial.All item 408 12 := peg Segment30BJ408.src Segment30BJ408.ok 408 12 rfl rfl Segment30BJ408.accepted
private theorem ticket420 : Trial.All item 420 12 := peg Segment30BJ420.src Segment30BJ420.ok 420 12 rfl rfl Segment30BJ420.accepted
private theorem ticket432 : Trial.All item 432 12 := peg Segment30BJ432.src Segment30BJ432.ok 432 12 rfl rfl Segment30BJ432.accepted
private theorem ticket444 : Trial.All item 444 12 := peg Segment30BJ444.src Segment30BJ444.ok 444 12 rfl rfl Segment30BJ444.accepted
private theorem ticket456 : Trial.All item 456 12 := peg Segment30BJ456.src Segment30BJ456.ok 456 12 rfl rfl Segment30BJ456.accepted
private theorem ticket468 : Trial.All item 468 12 := peg Segment30BJ468.src Segment30BJ468.ok 468 12 rfl rfl Segment30BJ468.accepted
private theorem ticket480 : Trial.All item 480 12 := peg Segment30BJ480.src Segment30BJ480.ok 480 12 rfl rfl Segment30BJ480.accepted
private theorem ticket492 : Trial.All item 492 12 := peg Segment30BJ492.src Segment30BJ492.ok 492 12 rfl rfl Segment30BJ492.accepted
private theorem ticket504 : Trial.All item 504 12 := peg Segment30BJ504.src Segment30BJ504.ok 504 12 rfl rfl Segment30BJ504.accepted
private theorem ticket516 : Trial.All item 516 12 := peg Segment30BJ516.src Segment30BJ516.ok 516 12 rfl rfl Segment30BJ516.accepted
private theorem ticket528 : Trial.All item 528 12 := peg Segment30BJ528.src Segment30BJ528.ok 528 12 rfl rfl Segment30BJ528.accepted
private theorem ticket540 : Trial.All item 540 12 := peg Segment30BJ540.src Segment30BJ540.ok 540 12 rfl rfl Segment30BJ540.accepted
private theorem ticket552 : Trial.All item 552 12 := peg Segment30BJ552.src Segment30BJ552.ok 552 12 rfl rfl Segment30BJ552.accepted
private theorem ticket564 : Trial.All item 564 12 := peg Segment30BJ564.src Segment30BJ564.ok 564 12 rfl rfl Segment30BJ564.accepted
private theorem ticket576 : Trial.All item 576 12 := peg Segment30BJ576.src Segment30BJ576.ok 576 12 rfl rfl Segment30BJ576.accepted
private theorem ticket588 : Trial.All item 588 4 := peg Segment30BJ588.src Segment30BJ588.ok 588 4 rfl rfl Segment30BJ588.accepted
theorem checkedSegmentsB : Trial.All item 0 whole.dim := (@Trial.All.append item 0 300 292 (@Trial.All.append item 0 144 156 (@Trial.All.append item 0 72 72 (@Trial.All.append item 0 36 36 (@Trial.All.append item 0 12 24 ticket0 (@Trial.All.append item 12 12 12 ticket12 ticket24)) (@Trial.All.append item 36 12 24 ticket36 (@Trial.All.append item 48 12 12 ticket48 ticket60))) (@Trial.All.append item 72 36 36 (@Trial.All.append item 72 12 24 ticket72 (@Trial.All.append item 84 12 12 ticket84 ticket96)) (@Trial.All.append item 108 12 24 ticket108 (@Trial.All.append item 120 12 12 ticket120 ticket132)))) (@Trial.All.append item 144 72 84 (@Trial.All.append item 144 36 36 (@Trial.All.append item 144 12 24 ticket144 (@Trial.All.append item 156 12 12 ticket156 ticket168)) (@Trial.All.append item 180 12 24 ticket180 (@Trial.All.append item 192 12 12 ticket192 ticket204))) (@Trial.All.append item 216 36 48 (@Trial.All.append item 216 12 24 ticket216 (@Trial.All.append item 228 12 12 ticket228 ticket240)) (@Trial.All.append item 252 24 24 (@Trial.All.append item 252 12 12 ticket252 ticket264) (@Trial.All.append item 276 12 12 ticket276 ticket288))))) (@Trial.All.append item 300 144 148 (@Trial.All.append item 300 72 72 (@Trial.All.append item 300 36 36 (@Trial.All.append item 300 12 24 ticket300 (@Trial.All.append item 312 12 12 ticket312 ticket324)) (@Trial.All.append item 336 12 24 ticket336 (@Trial.All.append item 348 12 12 ticket348 ticket360))) (@Trial.All.append item 372 36 36 (@Trial.All.append item 372 12 24 ticket372 (@Trial.All.append item 384 12 12 ticket384 ticket396)) (@Trial.All.append item 408 12 24 ticket408 (@Trial.All.append item 420 12 12 ticket420 ticket432)))) (@Trial.All.append item 444 72 76 (@Trial.All.append item 444 36 36 (@Trial.All.append item 444 12 24 ticket444 (@Trial.All.append item 456 12 12 ticket456 ticket468)) (@Trial.All.append item 480 12 24 ticket480 (@Trial.All.append item 492 12 12 ticket492 ticket504))) (@Trial.All.append item 516 36 40 (@Trial.All.append item 516 12 24 ticket516 (@Trial.All.append item 528 12 12 ticket528 ticket540)) (@Trial.All.append item 552 24 16 (@Trial.All.append item 552 12 12 ticket552 ticket564) (@Trial.All.append item 576 12 4 ticket576 ticket588))))))

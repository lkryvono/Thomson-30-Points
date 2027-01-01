module
public import T30.R6.Disjoint
public import T30.R6.Dis5340
public import T30.R6.Dis5370
public import T30.R6.Dis5380
public import T30.R6.Dis5385

@[expose] public section

namespace T30.Two
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem disjoint30 {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U) (sep : Separated Y)
    {i j k l : Label} (ij : i ≠ j) (kl : k ≠ l) (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j) :
    1.077 < chord Y i j + chord Y k l := by
  by_contra! h
  unfold chord at h
  have test (a b c d : Label) (ab : a ≠ b) (cd : c ≠ d)
      (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b)
      (z : ‖Y a-Y b‖+‖Y c-Y d‖ ≤ 1.077) : 5385 < 10000*‖Y a-Y b‖ := by
    have hc : c ∈ ({a,b} : Finset Label)ᶜ := by simp [ca,cb]
    have hd : d ∈ ({a,b} : Finset Label)ᶜ := by simp [da,db]
    have h5300 : (5300:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      have u := sep a b ab
      unfold chord at u
      push_cast; linarith
    have h5340 : (5340:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=5300) (hi:=5340) (G:=d5340grid) d5340_res d5340_gain d5340_sc ?_ (by decide +kernel) ab cd hc hd z h5300
      intro m hm
      interval_cases m
      · exact d5340_m0
      · exact d5340_m1
      · exact d5340_m2
      · exact d5340_m3
      · exact d5340_m4
    have h5370 : (5370:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=5340) (hi:=5370) (G:=d5370grid) d5370_res d5370_gain d5370_sc ?_ (by decide +kernel) ab cd hc hd z h5340
      intro m hm
      interval_cases m
      · exact d5370_m0
      · exact d5370_m1
      · exact d5370_m2
      · exact d5370_m3
      · exact d5370_m4
    have h5380 : (5380:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=5370) (hi:=5380) (G:=d5380grid) d5380_res d5380_gain d5380_sc ?_ (by decide +kernel) ab cd hc hd z h5370
      intro m hm
      interval_cases m
      · exact d5380_m0
      · exact d5380_m1
      · exact d5380_m2
      · exact d5380_m3
      · exact d5380_m4
    have h5385 : (5385:ℤ) < (10000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=5380) (hi:=5385) (G:=d5385grid) d5385_res d5385_gain d5385_sc ?_ (by decide +kernel) ab cd hc hd z h5380
      intro m hm
      interval_cases m
      · exact d5385_m0
      · exact d5385_m1
      · exact d5385_m2
      · exact d5385_m3
      · exact d5385_m4
    push_cast at h5385
    exact h5385
  linarith [test i j k l ij kl ki kj li lj h, test k l i j kl ij ki.symm li.symm kj.symm lj.symm (by linarith)]
end T30.Two

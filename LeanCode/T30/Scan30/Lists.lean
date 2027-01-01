module
public import T30.Certificates.Scan30.C0_0_0.Codes
public import T30.Certificates.Scan30.C1_0_0.Codes
public import T30.Certificates.Scan30.C2_0_0.Codes
public import T30.Certificates.Scan30.C3_0_0.Codes
public import T30.Certificates.Scan30.C0_1_0.Codes
public import T30.Certificates.Scan30.C1_1_0.Codes
public import T30.Certificates.Scan30.C2_1_0.Codes
public import T30.Certificates.Scan30.C3_1_0.Codes
public import T30.Certificates.Scan30.C0_2_0.Codes
public import T30.Certificates.Scan30.C1_2_0.Codes
public import T30.Certificates.Scan30.C2_2_0.Codes
public import T30.Certificates.Scan30.C3_2_0.Codes
public import T30.Certificates.Scan30.C0_3_0.Codes
public import T30.Certificates.Scan30.C1_3_0.Codes
public import T30.Certificates.Scan30.C2_3_0.Codes
public import T30.Certificates.Scan30.C3_3_0.Codes
public import T30.Certificates.Scan30.C4_3_0.Codes
public import T30.Certificates.Scan30.C0_4_0.Codes
public import T30.Certificates.Scan30.C1_4_0.Codes
public import T30.Certificates.Scan30.C2_4_0.Codes
public import T30.Certificates.Scan30.C3_4_0.Codes
public import T30.Certificates.Scan30.C2_5_0.Codes
public import T30.Certificates.Scan30.C3_5_0.Codes
public import T30.Certificates.Scan30.C0_0_1.Codes
public import T30.Certificates.Scan30.C1_0_1.Codes
public import T30.Certificates.Scan30.C2_0_1.Codes
public import T30.Certificates.Scan30.C0_1_1.Codes
public import T30.Certificates.Scan30.C1_1_1.Codes
public import T30.Certificates.Scan30.C2_1_1.Codes
public import T30.Certificates.Scan30.C1_2_1.Codes
public import T30.Certificates.Scan30.C2_2_1.Codes
public import T30.Certificates.Scan30.C3_2_1.Codes

/-! The lists of triangulations that the searches leave, class by class. -/

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace T30.Closing
/-- The lists of the 32 classes whose search leaves a triangulation. -/
def lists : List (List Nat) := [T30.Search.Packed.Pilot.Batch.C0_0_0.maps,
  T30.Search.Packed.Pilot.Batch.C1_0_0.maps,
  T30.Search.Packed.Pilot.Batch.C2_0_0.maps,
  T30.Search.Packed.Pilot.Batch.C3_0_0.maps,
  T30.Search.Packed.Pilot.Batch.C0_1_0.maps,
  T30.Search.Packed.Pilot.Batch.C1_1_0.maps,
  T30.Search.Packed.Pilot.Batch.C2_1_0.maps,
  T30.Search.Packed.Pilot.Batch.C3_1_0.maps,
  T30.Search.Packed.Pilot.Batch.C0_2_0.maps,
  T30.Search.Packed.Pilot.Batch.C1_2_0.maps,
  T30.Search.Packed.Pilot.Batch.C2_2_0.maps,
  T30.Search.Packed.Pilot.Batch.C3_2_0.maps,
  T30.Search.Packed.Pilot.Batch.C0_3_0.maps,
  T30.Search.Packed.Pilot.Batch.C1_3_0.maps,
  T30.Search.Packed.Pilot.Batch.C2_3_0.maps,
  T30.Search.Packed.Pilot.Batch.C3_3_0.maps,
  T30.Search.Packed.Pilot.Batch.C4_3_0.maps,
  T30.Search.Packed.Pilot.Batch.C0_4_0.maps,
  T30.Search.Packed.Pilot.Batch.C1_4_0.maps,
  T30.Search.Packed.Pilot.Batch.C2_4_0.maps,
  T30.Search.Packed.Pilot.Batch.C3_4_0.maps,
  T30.Search.Packed.Pilot.Batch.C2_5_0.maps,
  T30.Search.Packed.Pilot.Batch.C3_5_0.maps,
  T30.Search.Packed.Pilot.Batch.C0_0_1.maps,
  T30.Search.Packed.Pilot.Batch.C1_0_1.maps,
  T30.Search.Packed.Pilot.Batch.C2_0_1.maps,
  T30.Search.Packed.Pilot.Batch.C0_1_1.maps,
  T30.Search.Packed.Pilot.Batch.C1_1_1.maps,
  T30.Search.Packed.Pilot.Batch.C2_1_1.maps,
  T30.Search.Packed.Pilot.Batch.C1_2_1.maps,
  T30.Search.Packed.Pilot.Batch.C2_2_1.maps,
  T30.Search.Packed.Pilot.Batch.C3_2_1.maps]
end T30.Closing
end

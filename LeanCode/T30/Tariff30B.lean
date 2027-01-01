module
public import T30.Batch16
meta import T30Reader
@[expose] public section
open G16 G16.Lanes G16.Speed
set_option maxRecDepth 8192
readBook16 "Tariff30B.bin"
namespace G16.ProdB
noncomputable def pick (a f w : Nat) := Speed.field (Nat.shiftRight a f) w 0
noncomputable def line (i : Nat) := Speed.field (bif Nat.blt i 288 then (bif Nat.blt i 144 then (bif Nat.blt i 64 then (bif Nat.blt i 32 then (bif Nat.blt i 16 then Common16Tariff30BLine0 else Common16Tariff30BLine16) else (bif Nat.blt i 48 then Common16Tariff30BLine32 else Common16Tariff30BLine48)) else (bif Nat.blt i 96 then (bif Nat.blt i 80 then Common16Tariff30BLine64 else Common16Tariff30BLine80) else (bif Nat.blt i 112 then Common16Tariff30BLine96 else (bif Nat.blt i 128 then Common16Tariff30BLine112 else Common16Tariff30BLine128)))) else (bif Nat.blt i 208 then (bif Nat.blt i 176 then (bif Nat.blt i 160 then Common16Tariff30BLine144 else Common16Tariff30BLine160) else (bif Nat.blt i 192 then Common16Tariff30BLine176 else Common16Tariff30BLine192)) else (bif Nat.blt i 240 then (bif Nat.blt i 224 then Common16Tariff30BLine208 else Common16Tariff30BLine224) else (bif Nat.blt i 256 then Common16Tariff30BLine240 else (bif Nat.blt i 272 then Common16Tariff30BLine256 else Common16Tariff30BLine272))))) else (bif Nat.blt i 432 then (bif Nat.blt i 352 then (bif Nat.blt i 320 then (bif Nat.blt i 304 then Common16Tariff30BLine288 else Common16Tariff30BLine304) else (bif Nat.blt i 336 then Common16Tariff30BLine320 else Common16Tariff30BLine336)) else (bif Nat.blt i 384 then (bif Nat.blt i 368 then Common16Tariff30BLine352 else Common16Tariff30BLine368) else (bif Nat.blt i 400 then Common16Tariff30BLine384 else (bif Nat.blt i 416 then Common16Tariff30BLine400 else Common16Tariff30BLine416)))) else (bif Nat.blt i 512 then (bif Nat.blt i 464 then (bif Nat.blt i 448 then Common16Tariff30BLine432 else Common16Tariff30BLine448) else (bif Nat.blt i 480 then Common16Tariff30BLine464 else (bif Nat.blt i 496 then Common16Tariff30BLine480 else Common16Tariff30BLine496))) else (bif Nat.blt i 544 then (bif Nat.blt i 528 then Common16Tariff30BLine512 else Common16Tariff30BLine528) else (bif Nat.blt i 560 then Common16Tariff30BLine544 else (bif Nat.blt i 576 then Common16Tariff30BLine560 else Common16Tariff30BLine576)))))) 4736 (Nat.mod i 16)
noncomputable def extended (i : Nat) : Axes.Segment :=
  let a := line i
  ⟨pick a 4608 64, ⟨pick a 0 3072,pick a 3072 1536,0,0⟩,0,0⟩
noncomputable def whole : Trial.Program := ⟨⟨14,152270537172799717208000090995882288197517258223107826877202306471197638940734603388915189973485156828438710604037278710297312980578737940156659972160630034890285153929808820189361140752030960376863961370798485938893195978750759262419296931122225032329805997628327578845262202745666376960⟩,Common16Tariff30BW,Common16Tariff30BT,false,extended,592⟩
end G16.ProdB

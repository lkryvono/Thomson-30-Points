module
public import T30.Plain
public import T30.Certificates.Labeledge.Labeledge1
import all T30.Certificates.Labeledge.Labeledge1
@[expose] public section
namespace T30.Labels
set_option maxHeartbeats 0
set_option maxRecDepth 22000
def edge1Plain : Plain.Table where
  base := -54602287155
  W i := (25298023166667473750681425295797370937301940441559067965169586301835352683426604208431317247132 >>> (40*i))%1099511627776
  B := ⟨1647058808,2849466184,3269715152,6112822104⟩
  price := Plain.read edge1Block
end T30.Labels

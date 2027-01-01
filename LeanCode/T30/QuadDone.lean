module
public import T30.QuadAxes0
public import T30.QuadAxes1
public import T30.QuadAxes2
public import T30.QuadAxes3
public import T30.QuadAxes4
public import T30.QuadAxes5
public import T30.QuadAxes6
public import T30.QuadAxes7
public import T30.QuadAxes8
public import T30.QuadAxes9
public import T30.QuadAxes10
public import T30.QuadFamily0
public import T30.QuadFamily1
public import T30.QuadFamily2
public import T30.QuadFamily3
public import T30.QuadConclude

@[expose] public section

namespace T30.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem proof30 : Proof := of_batches (on_bands AxisOK ax0 ax1 ax2 ax3 ax4 ax5 ax6 ax7 ax8 ax9 ax10) covered0 covered1 covered2 covered3
end T30.Quad

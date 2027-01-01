module
public import T30.Gauge30
public import T30.Tariff30A
@[expose] public section
set_option autoImplicit false
theorem gauge30Link : Common16Gauge30Raw = Common16Tariff30AT := by decide +kernel

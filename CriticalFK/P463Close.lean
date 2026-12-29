import CriticalFK.P463Readout

/-! The readout of the critical exploration is measurable (S44, Q17), after the change of `S05.radialExtension`. -/

theorem CriticalFK.P463.CriticalReadout_measurable_of (h1 : CriticalFK.S44.CritMap_exists) :
    CriticalFK.S44.CriticalReadout_measurable :=
  CriticalFK.P463.readout_outside (fun U z hz => by
    unfold CriticalFK.S05.componentChart; split_ifs
    · unfold CriticalFK.S05.radialExtension; rw [ite_eq_right (not_lt.2 hz.le), ite_eq_right hz.ne']
    · rfl) h1

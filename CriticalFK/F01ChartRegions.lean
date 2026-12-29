import CriticalFK.F01ChartConstruction

/-! Circular disks, collars, and their exteriors in an actual complex chart. -/

noncomputable section
open Set Metric Topology

namespace CriticalFK.F01
variable {X : Type*} [TopologicalSpace X]

def chartDisk (c : OpenPartialHomeomorph X ℂ) (r : ℝ) : Set X :=
  c.source ∩ c ⁻¹' ball 0 r

def chartClosedDisk (c : OpenPartialHomeomorph X ℂ) (r : ℝ) : Set X :=
  c.source ∩ c ⁻¹' closedBall 0 r

def chartExterior (c : OpenPartialHomeomorph X ℂ) (r : ℝ) : Set X :=
  (chartClosedDisk c r)ᶜ

def chartClosedExterior (c : OpenPartialHomeomorph X ℂ) (r : ℝ) : Set X :=
  (chartDisk c r)ᶜ

def chartCollar (c : OpenPartialHomeomorph X ℂ) (a b : ℝ) : Set X :=
  c.source ∩ {x | a < ‖c x‖ ∧ ‖c x‖ < b}

theorem chartDisk_open (c : OpenPartialHomeomorph X ℂ) (r : ℝ) :
    IsOpen (chartDisk c r) :=
  c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball

theorem chartCollar_open (c : OpenPartialHomeomorph X ℂ) (a b : ℝ) :
    IsOpen (chartCollar c a b) :=
  c.continuousOn.isOpen_inter_preimage c.open_source
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))

theorem chartDisk_eq_image (c : OpenPartialHomeomorph X ℂ) {r : ℝ}
    (hr : ball (0 : ℂ) r ⊆ c.target) : chartDisk c r = c.symm '' ball 0 r := by
  ext x
  constructor
  · rintro ⟨hx, hxr⟩
    exact ⟨c x, hxr, c.left_inv hx⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨c.map_target (hr hz), by simpa only [mem_preimage, c.right_inv (hr hz)] using hz⟩

theorem chartClosedDisk_eq_image (c : OpenPartialHomeomorph X ℂ) {r : ℝ}
    (hr : closedBall (0 : ℂ) r ⊆ c.target) :
    chartClosedDisk c r = c.symm '' closedBall 0 r := by
  ext x
  constructor
  · rintro ⟨hx, hxr⟩
    exact ⟨c x, hxr, c.left_inv hx⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨c.map_target (hr hz), by simpa only [mem_preimage, c.right_inv (hr hz)] using hz⟩

theorem chartClosedDisk_compact (c : OpenPartialHomeomorph X ℂ) {r : ℝ}
    (hr : closedBall (0 : ℂ) r ⊆ c.target) : IsCompact (chartClosedDisk c r) := by
  rw [chartClosedDisk_eq_image c hr]
  exact (isCompact_closedBall 0 r).image_of_continuousOn (c.continuousOn_symm.mono hr)

theorem chartExterior_open [T2Space X] (c : OpenPartialHomeomorph X ℂ) {r : ℝ}
    (hr : closedBall (0 : ℂ) r ⊆ c.target) : IsOpen (chartExterior c r) :=
  (chartClosedDisk_compact c hr).isClosed.isOpen_compl

theorem mem_chartExterior_of_source (c : OpenPartialHomeomorph X ℂ) {r : ℝ} {x : X}
    (hx : x ∈ c.source) : x ∈ chartExterior c r ↔ r < ‖c x‖ := by
  simp [chartExterior, chartClosedDisk, hx, mem_closedBall_zero_iff]

theorem mem_chartClosedExterior_of_source (c : OpenPartialHomeomorph X ℂ) {r : ℝ} {x : X}
    (hx : x ∈ c.source) : x ∈ chartClosedExterior c r ↔ r ≤ ‖c x‖ := by
  simp [chartClosedExterior, chartDisk, hx, mem_ball_zero_iff]

theorem chartExterior_subset_closedExterior (c : OpenPartialHomeomorph X ℂ) (r : ℝ) :
    chartExterior c r ⊆ chartClosedExterior c r := by
  intro x hx hxd
  exact hx ⟨hxd.1, ball_subset_closedBall hxd.2⟩

theorem chartExterior_antitone (c : OpenPartialHomeomorph X ℂ) : Antitone (chartExterior c) := by
  intro r s hrs x hx hxr
  exact hx ⟨hxr.1, closedBall_subset_closedBall hrs hxr.2⟩

theorem chartExterior_eq_union_collar (c : OpenPartialHomeomorph X ℂ) {r t : ℝ}
    (htr : t ≤ r) (hr : r < 1) :
    chartExterior c t = chartExterior c r ∪ chartCollar c t 1 := by
  ext x
  constructor
  · intro hx
    by_cases hxr : x ∈ chartExterior c r
    · exact Or.inl hxr
    · have hcd : x ∈ chartClosedDisk c r := not_not.mp hxr
      refine Or.inr ⟨hcd.1, (mem_chartExterior_of_source c hcd.1).mp hx, ?_⟩
      exact (mem_closedBall_zero_iff.mp hcd.2).trans_lt hr
  · rintro (hx | hx)
    · exact chartExterior_antitone c htr hx
    · exact (mem_chartExterior_of_source c hx.1).mpr hx.2.1

theorem chartExterior_contains_outside (c : OpenPartialHomeomorph X ℂ) (r : ℝ)
    {x : X} (hx : x ∉ c.source) : x ∈ chartExterior c r := fun he => hx he.1

theorem chartClosedExterior_subset_exterior (c : OpenPartialHomeomorph X ℂ) {r s : ℝ}
    (hrs : r < s) : chartClosedExterior c s ⊆ chartExterior c r := by
  intro x hx
  by_cases hxc : x ∈ c.source
  · exact (mem_chartExterior_of_source c hxc).mpr
      (hrs.trans_le ((mem_chartClosedExterior_of_source c hxc).mp hx))
  · exact chartExterior_contains_outside c r hxc

end CriticalFK.F01

import CriticalFK.F01ExhaustionLimits

/-! A nested exhaustion by conformal disks has a single univalent coordinate. -/

noncomputable section
open Set Metric Filter Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.SidePairing.DiskExhaustion
variable {n : ℕ} {P : SidePairing n} {q : P.Space} {U : Set P.Space}
  (E : P.DiskExhaustion q U)

include E

theorem exists_global_chart (S : P.Space ≃ₜ Sph) :
    ∃ c : OpenPartialHomeomorph P.Space ℂ, P.IsHolomorphicChart c ∧ c.source = U := by
  obtain ⟨t, f, ht, hf⟩ := E.exists_normalized_limits S
  let F : P.Space → ℂ := fun x => limUnder atTop (fun m => E.normalized (t m) x)
  have he (k : ℕ) {x : P.Space} (hx : x ∈ (E.chart k).source) :
      F x = f k (E.chart k x) :=
    (E.normalized_tendsto_on_source ht (hf k).2.2.2.2 hx).limUnder_eq
  have hlocal (k : ℕ) : P.IsHolomorphicOn F (E.chart k).source := by
    have hh := IsHolomorphicOn.comp P ((E.holomorphic k).isHolomorphicOn P S)
      isOpen_ball (hf k).1 (fun x hx => by simpa only [E.target] using (E.chart k).map_source hx)
    exact IsHolomorphicOn.congr P hh (E.chart k).open_source (fun x hx => he k hx)
  have hF : P.IsHolomorphicOn F U := by
    apply P.isHolomorphicOn_of_local
    intro x hx
    rw [← E.cover] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact ⟨(E.chart k).source, (E.chart k).open_source, hk, hlocal k⟩
  have hi : InjOn F U := by
    intro x hx y hy hxy
    rw [← E.cover] at hx hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨l, hl⟩ := mem_iUnion.mp hy
    have hxm := E.source_mono (Nat.le_max_left k l) hk
    have hym := E.source_mono (Nat.le_max_right k l) hl
    rw [he (max k l) hxm, he (max k l) hym] at hxy
    have hxz : E.chart (max k l) x ∈ ball (0 : ℂ) 1 := by
      simpa only [E.target] using (E.chart (max k l)).map_source hxm
    have hyz : E.chart (max k l) y ∈ ball (0 : ℂ) 1 := by
      simpa only [E.target] using (E.chart (max k l)).map_source hym
    exact (E.chart (max k l)).injOn hxm hym ((hf (max k l)).2.1 hxz hyz hxy)
  have hU : IsOpen U := E.cover ▸ isOpen_iUnion (fun k => (E.chart k).open_source)
  exact ⟨P.chartFromInjection S hU hF.1 hi,
    P.chartFromInjection_holomorphic S hU hF hi, rfl⟩

end CriticalFK.F01.SidePairing.DiskExhaustion

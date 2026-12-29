import CriticalFK.S11DefsProtection

/-! Basic checks on the protection test. None of these facts asserts that the
test supplies future accessibility or a stopping-time property. -/
noncomputable section
open Set Topology IGBlueprint
namespace CriticalFK.P225
open S11

theorem compatible_self (T : ProtectionCode) (p : DirectedPortion) (t : ℝ) :
    CompatibleAt T.domain T.chart T p 0 t := by
  exact ⟨univ, isOpen_univ, mem_univ _, rfl⟩

theorem protectionEnd_bounds (U : Window) (f : SphereMap) (T : ProtectionCode)
    (p : DirectedPortion) {σ θ : ℝ} (h : σ ≤ θ) :
    σ ≤ protectionEnd U f T p σ θ ∧ protectionEnd U f T p σ θ ≤ θ := by
  let A := insert θ {t | σ ≤ t ∧ t ≤ θ ∧
    (p.run t ∉ onSphere T.rangeWindow ∨
     p.run t ∈ closure (onSphere T.targetCutoff) ∨ ¬ CompatibleAt U f T p σ t)}
  have hlower : ∀ t ∈ A, σ ≤ t := by
    intro t ht
    rcases ht with rfl | ht
    · exact h
    · exact ht.1
  exact ⟨le_csInf ⟨θ, mem_insert _ _⟩ hlower,
    csInf_le ⟨σ, hlower⟩ (mem_insert _ _)⟩

theorem protectionEnd_eq_of_safe (U : Window) (f : SphereMap) (T : ProtectionCode)
    (p : DirectedPortion) {σ θ : ℝ} (h : σ ≤ θ)
    (hsafe : ∀ t ∈ Ico σ θ, p.run t ∈ onSphere T.rangeWindow ∧
      p.run t ∉ closure (onSphere T.targetCutoff) ∧ CompatibleAt U f T p σ t) :
    protectionEnd U f T p σ θ = θ := by
  refine le_antisymm (protectionEnd_bounds U f T p h).2 ?_
  apply le_csInf ⟨θ, mem_insert _ _⟩
  intro t ht
  rcases ht with rfl | ⟨htσ, _, hbad⟩
  · exact le_rfl
  · by_contra hlt
    obtain ⟨h1, h2, h3⟩ := hsafe t ⟨htσ, lt_of_not_ge hlt⟩
    rcases hbad with hbad | hbad | hbad
    · exact hbad h1
    · exact h2 hbad
    · exact hbad h3

theorem fits_readable {V U : Window} {f : SphereMap} {T : ProtectionCode}
    {p : DirectedPortion} {σ : ℝ} (h : T.Fits V U f p σ) : T.Readable V := by
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem protectionEnd_eq_start (U : Window) (f : SphereMap) (T : ProtectionCode)
    (p : DirectedPortion) {σ θ : ℝ} (h : σ ≤ θ)
    (hbad : p.run σ ∉ onSphere T.rangeWindow) :
    protectionEnd U f T p σ θ = σ := by
  refine le_antisymm ?_ (protectionEnd_bounds U f T p h).1
  apply csInf_le
  · refine ⟨σ, ?_⟩
    rintro t (rfl | ht)
    · exact h
    · exact ht.1
  · exact Or.inr ⟨le_rfl, h, Or.inl hbad⟩

#print axioms compatible_self
#print axioms protectionEnd_bounds
#print axioms protectionEnd_eq_of_safe
#print axioms fits_readable
#print axioms protectionEnd_eq_start
end CriticalFK.P225

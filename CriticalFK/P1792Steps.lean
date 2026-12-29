import CriticalFK.P873Schedule

/-! P1792: `P873.keyedSteps` for cuts between which large steps may stand. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1792
open I01 P873
open P872 (Cut InteriorSeeds StepChart)

/-- **The explicit schedule treats every step once**, for all mark keys, without a bound for the
steps between two cuts (proof of `P873.keyedSteps`). -/
theorem keyed_steps (x : PalmSample) (g : ℕ → ℕ → ℕ) (P : ℝ) (n a : S12.Address) (κ κ' : ℚ) (D : ℕ) (cuts : List Cut) (u : Seeds) c
    (hP : 1 < P) (hn : mosaicCaller x n = some c) (ha : finiteCaller x a = some c) (hκ : 0 < κ) (hκ' : 0 < κ') (hD : 0 < D)
    (hu : InteriorSeeds u) (ht : ∀ e ∈ cuts, ∀ lo hi, e = .time lo hi → 0 ≤ lo ∧ lo < hi) {b e : ℕ → ℕ}
    (h0 : e 0 = 0) (hend : e cuts.length < (requestTrace x a).length)
    (hg : ∀ m c, cuts[m]? = some c → c.steps x a P κ (pull (g 0) u) m = some (b (m + 1), e (m + 1)) ∧ e m < b (m + 1))
    (hsame : ∀ f, jumpIndices x a (palmBlue x) κ' f = jumpIndices x a P κ f)
    (hkids : ∀ (m : ℕ) (f : Bool) (r : ℕ), cuts[m]? = some (.jump f r) → ∃ (i : ℕ) (e : _), (jumpIndices x a P κ f)[r]? = some i ∧
      (requestTrace x a)[i]? = some e ∧ 0 < e.child.filling.1)
    (hbig : ∀ e ∈ requestTrace x a, ∀ side runs, e.step = .face side runs → κ * P < stepSize e.step → 8 * D ≤ runs.length) :
    ∃ pos T, StepChart x P u n (keyedBlock g n κ D cuts) (kidLabels κ' cuts) pos T := by
  have hP0 : 0 < P := by linarith
  have hs : mosaicTrace x n = requestTrace x a := trace_same (hn.trans ha.symm)
  have hc := fun m c hm => (hg m c hm).1
  have hlt : ∀ m, m < cuts.length → e m < b (m + 1) := fun m hm =>
    (hg m _ (List.getElem?_eq_getElem hm)).2
  have hjump : ∀ (m : ℕ) (f : Bool) (r : ℕ), cuts[m]? = some (.jump f r) →
      ∃ ev, (jumpIndices x a P κ f)[r]? = some (b (m + 1)) ∧
        (requestTrace x a)[b (m + 1)]? = some ev ∧ 0 < ev.child.filling.1 ∧
        e (m + 1) = b (m + 1) + 1 := by
    intro m f r hm
    obtain ⟨i, ev, h1, h2, h3⟩ := hkids m f r hm
    have h4 := hc m _ hm
    simp only [P872.Cut.steps, h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h4
    obtain ⟨h4, h5⟩ := h4
    exact ⟨ev, h4 ▸ h1, h4 ▸ h2, h3, by omega⟩
  have hbe : ∀ m, m < cuts.length → b (m + 1) ≤ e (m + 1) := by
    intro m hm
    have hm' := List.getElem?_eq_getElem hm
    have h4 := hc m _ hm'
    cases hcm : cuts[m] with
    | time lo hi =>
      simp only [hcm, P872.Cut.steps, Option.some.injEq, Prod.mk.injEq] at h4
      omega
    | jump f r =>
      obtain ⟨ev, -, -, -, h5⟩ := hjump m f r (hm'.trans (by rw [hcm]))
      omega
  have hmono : ∀ k l, k ≤ l → l ≤ cuts.length → e k ≤ e l := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ l _ ih =>
      intro hl
      have := hlt l (by omega)
      have := hbe l (by omega)
      have := ih (by omega)
      omega
  have hat : ∀ (i : ℕ) (r : MosaicRequest), (keyedBlock g n κ D cuts).q[i]? = some r →
      Slot g x P n a κ D cuts u b e i r := by
    intro i r hr
    rcases keyed_at hD hu hs ht h0 hc hr with
      ⟨m, h1, h2, t, v, rfl, h3, h4, h5, h6⟩ | ⟨m, f, ρ, j, h1, h2, h3, h4⟩ | ⟨t, h1, h2, rfl, h3, h4⟩
    · exact .sweep m t v h1 h2 rfl h3 h4 h5 h6
    · exact .jump m f ρ j h1 h2 h3 h4
    · exact .terminal t h1 h2 rfl h3 h4
  have R : Ready g x P n a κ κ' D cuts u b e c :=
    ⟨hP0, hn, hs, hκ, hκ', hD, hu, h0, hend, hlt, hbe, hmono, hc, hjump, hsame, hbig, hat⟩
  refine ⟨labelStep x P a κ, e cuts.length, keyed_named g n κ D cuts, R.valid,
    fun i r j t hr ht' hij => ?_, R.once, by rw [hs]; exact hend, R.stop, R.inj, R.kid, R.full⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact R.sep i j r t hr ht' h
  · exact separate_symm (R.sep j i t r ht' hr h)

end CriticalFK.P1792

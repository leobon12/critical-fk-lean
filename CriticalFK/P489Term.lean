import CriticalFK.P187Consistent

/-! P489: a label which has a position at every late state is the target. The proof is the last part of
`P187.Good.terminal`, stated for one limit branch without the finite side. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S08 S09 P187

theorem terminal {D : Type} {β : S07.Branch D} (hb : LabelInput β) {z : ℂ} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < (S07.branchPath β).1)
    (h1 : ∀ s : ℝ≥0, t < s → (s : ℝ≥0∞) < (S07.branchPath β).1 → ∃ a p h, 0 ≤ h ∧ (p = false → 0 < s) ∧
      h ≤ stateHeight (S07.branchPath β) (cs a) s p ∧ z = Bstate β (cs a) s p h) :
    z = β.parent.chart β.parent.target := by
  set v := S07.branchPath β
  set T := v.1.toNNReal
  have hT : (T : ℝ≥0∞) = v.1 := ENNReal.coe_toNNReal hb.1.2.1.ne
  have htT : t < T := by rw [← hT] at ht; exact_mod_cast ht
  have hne : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, htT⟩
  let V : Ultrafilter ℝ≥0 := Ultrafilter.of (𝓝[<] T)
  have hV : (V : Filter ℝ≥0) ≤ 𝓝[<] T := Ultrafilter.of_le _
  have hper : Tendsto (fun s : ℝ≥0 => (v.2.val s).1 + (v.2.val s).2) (𝓝[<] T) (𝓝 0) := hb.1.2.2.1
  have hside : ∀ a s, S07.sidePath v a s ≤ (v.2.val s).1 + (v.2.val s).2 := by
    intro a s
    have e1 := P183.sidePath_nonneg hb.1 .left s
    have e2 := P183.sidePath_nonneg hb.1 .right s
    simp only [S07.sidePath, S07.coordinate] at e1 e2
    cases a <;> simp only [S07.sidePath, S07.coordinate] <;> linarith
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[<] T, ∀ a p, (p = false → 0 < s) →
      stateHeight v a s p ≤ ε := by
    intro ε hε
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' htT).1
      (hper.eventually (gt_mem_nhds hε))
    filter_upwards [Ioo_mem_nhdsLT hu] with s hs a p _
    have e : ∀ c ∈ Ioo u T, S07.sidePath v a c ≤ ε := fun c hc =>
      (hside a c).trans (le_of_lt (hsub hc))
    cases p with
    | true => simpa [stateHeight] using e s hs
    | false =>
      have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨u, hs.1⟩
      simp only [stateHeight, Bool.false_eq_true, ite_false]
      refine le_of_tendsto (P183.tendsto_sideLeft v a s) ?_
      filter_upwards [Ioo_mem_nhdsLT hs.1] with c hc using e c ⟨hc.1, hc.2.trans hs.2⟩
  have hdata : ∀ᶠ s in 𝓝[<] T, ∃ x : F14.Side × Bool × ℝ, 0 ≤ x.2.2 ∧ (x.2.1 = false → 0 < s) ∧
      x.2.2 ≤ stateHeight v (cs x.1) s x.2.1 ∧ z = Bstate β (cs x.1) s x.2.1 x.2.2 ∧
      (s : ℝ≥0∞) < v.1 := by
    filter_upwards [Ioo_mem_nhdsLT htT] with s hs
    have hs' : (s : ℝ≥0∞) < v.1 := by rw [← hT]; exact_mod_cast hs.2
    obtain ⟨a, p, h, e1, e2, e3, e4⟩ := h1 s hs.1 hs'
    exact ⟨(a, p, h), e1, e2, e3, e4, hs'⟩
  let x : ℝ≥0 → F14.Side × Bool × ℝ := fun s => if h : ∃ x : F14.Side × Bool × ℝ, 0 ≤ x.2.2 ∧
      (x.2.1 = false → 0 < s) ∧ x.2.2 ≤ stateHeight v (cs x.1) s x.2.1 ∧
      z = Bstate β (cs x.1) s x.2.1 x.2.2 ∧ (s : ℝ≥0∞) < v.1 then h.choose else (.left, true, 0)
  have hx : ∀ᶠ s in 𝓝[<] T, 0 ≤ (x s).2.2 ∧ ((x s).2.1 = false → 0 < s) ∧
      (x s).2.2 ≤ stateHeight v (cs (x s).1) s (x s).2.1 ∧
      z = Bstate β (cs (x s).1) s (x s).2.1 (x s).2.2 ∧ (s : ℝ≥0∞) < v.1 := by
    filter_upwards [hdata] with s hs
    simp only [x, hs, dite_true]
    exact hs.choose_spec
  have hh0 : Tendsto (fun s => (x s).2.2) V (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hV hx, hV (hsmall (ε / 2) (half_pos hε))] with s e1 e2
    have := e1.2.2.1.trans (e2 _ _ e1.2.1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg e1.1]; linarith
  obtain ⟨a, ha⟩ : ∃ a, ∀ᶠ s in V, (x s).1 = a := by
    by_cases h : ∀ᶠ s in V, (x s).1 = .left
    · exact ⟨_, h⟩
    · refine ⟨.right, (Ultrafilter.eventually_not.2 h).mono fun n hn => ?_⟩
      cases h : (x n).1
      · exact absurd h hn
      · rfl
  set E := S07.contourEnd v (cs a)
  have hmem : ∀ᶠ s in V, stateCoordinate v (cs a) s (x s).2.1 ∈ Icc 0 E := by
    filter_upwards [hV hx] with s e1
    have := P183.coordinate_mem hb (cs a) (x s).2.1 e1.2.2.2.2
    exact ⟨zero_le_one.trans this.1, this.2.le⟩
  obtain ⟨u, hu, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := E)).ultrafilter_le_nhds
    (V.map fun s => stateCoordinate v (cs a) s (x s).2.1) (by
      simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]; exact hmem)
  have hlim : Tendsto (fun s => stateCoordinate v (cs a) s (x s).2.1) V (𝓝 u) := hlim
  have hu0 := P183.height_nonneg hb.1 (cs a) hu.1
  have hD := P183.D5_B_of D β hb
  let pt : BranchPrefixDomain β (cs a) := ⟨(u, 0), hu.1, hu.2, le_rfl, hu0⟩
  let f : ℝ≥0 → BranchPrefixDomain β (cs a) := fun s =>
    if h : 0 ≤ stateCoordinate v (cs a) s (x s).2.1 ∧ stateCoordinate v (cs a) s (x s).2.1 ≤ E ∧
      0 ≤ (x s).2.2 ∧ (x s).2.2 ≤ S07.contourHeight v (cs a) (stateCoordinate v (cs a) s (x s).2.1)
    then ⟨(stateCoordinate v (cs a) s (x s).2.1, (x s).2.2), h⟩ else pt
  have hf : ∀ᶠ s in V, (f s).val = (stateCoordinate v (cs a) s (x s).2.1, (x s).2.2) := by
    filter_upwards [hV hx, hmem, ha] with s e1 e2 e3
    have h : 0 ≤ stateCoordinate v (cs a) s (x s).2.1 ∧ stateCoordinate v (cs a) s (x s).2.1 ≤ E ∧
      0 ≤ (x s).2.2 ∧
      (x s).2.2 ≤ S07.contourHeight v (cs a) (stateCoordinate v (cs a) s (x s).2.1) := by
      refine ⟨e2.1, e2.2, e1.1, ?_⟩
      rw [P183.height_state hb (cs a) _ e1.2.2.2.2 e1.2.1, ← e3]
      exact e1.2.2.1
    simp only [f, h, and_self, dite_true]
  have hfl : Tendsto f V (𝓝 pt) := by
    rw [tendsto_subtype_rng]
    exact (hlim.prodMk_nhds hh0).congr' (hf.mono fun s hs => hs.symm)
  have hend := ((hD.2.1 (cs a)).tendsto pt).comp hfl
  have hzz : branchPrefixMap β (cs a) pt = β.parent.chart β.parent.target :=
    hD.2.2.1 (cs a) u hu.1 hu.2 hu0
  rw [← hzz]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hend
  filter_upwards [hf, hV hx, ha] with s e1 e2 e3
  rw [e2.2.2.2.1, e3, Function.comp_apply, branchPrefixMap, e1, Bstate]

end CriticalFK.P489

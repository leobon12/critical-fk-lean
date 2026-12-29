import CriticalFK.P1714Step
import CriticalFK.P657Final

/-! P1714: `P1664.Gap2`, from the root to every spot of the fan of one disk. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1714
open I01 S48 P1664

theorem record_eq {x : FanInput} {J : JoinedDisk x.1.1 x.1.2} (hJ : joinedDisk x.1.2 = some J) (w : Window) :
    (rootRecord w x).1 = callerSplit (seeded J x.2) (startCaller J x.2 w) ∧
    (rootRecord w x).2.1 = callerSteps (seeded J x.2) (startCaller J x.2 w) := by
  constructor <;> simp only [rootRecord, hJ]

/-- A hit below a rule is a hit in the matching input of the named child. -/
theorem hit_child {win : P657.Windows} (hwin : P657.WindowGeometry win) {w : Window} {v : FanInput × P910.Subs}
    (h2 : 2 ≤ v.1.1.1) (hw : P657.ValidWindow v.1.1.1 w) (hv : P657.BranchSeedMatch win w v)
    {f : Rule} {fs : List Rule} {s : Spot} {C : S08.Filling} (hC : 0 < C.1) (hh : v.1 ∈ fanHit w (f :: fs) s C) :
    (rootRecord w v.1, v.2) ∈ subHit f (win w) fs s C := by
  obtain ⟨J, hJ, D, hD, rfl⟩ := hh
  obtain ⟨J1, hJ1, hm⟩ := hv
  obtain rfl := Option.some.inj (hJ.symm.trans hJ1)
  obtain ⟨i, ev, hi, he, hf⟩ := found_cons hD
  obtain ⟨r1, r2⟩ := record_eq hJ w
  have hp : pick f ((rootRecord w v.1).1, (rootRecord w v.1).2.1) = i := by
    unfold pick; dsimp only; rw [r2, hi]; rfl
  have hpos : 0 < ev.child.filling.1 := by
    have h := found_pos (P656.detached_valid (List.mem_of_getElem? he)) hf hC
    rwa [P910.detached_disk] at h
  have hsize : P910.size (rootRecord w v.1).1 (rootRecord w v.1).2.1 i = ev.child.filling.1 := by
    rw [r1, r2, P910.size_eq he]
  change Ok f (win w) ((rootRecord w v.1).1, (rootRecord w v.1).2.1) ∧ v.2 (pick f _) ∈ fanHit (win w _ (pick f _)) fs s D.filling
  unfold Ok
  rw [hp]
  dsimp only
  rw [hsize]
  refine ⟨⟨hpos, ?_⟩, ?_⟩
  · obtain ⟨g1, g2⟩ := hwin v.1.1 h2 v.1.2 w hw J hJ i ev he hpos
    intro p hp'
    have hfr : (detachedCaller (seeded J v.1.2) (startCaller J v.1.2 w) ev).fresh = false := by
      by_contra h
      have h3 := g1.1 (by simpa using h)
      exact absurd (hp'.symm.trans h3) (by simp)
    obtain ⟨lo, hi', h3, h4, h5, -⟩ := g2 hfr
    obtain rfl := Option.some.inj (hp'.symm.trans h3)
    exact ⟨h4, h5⟩
  · obtain ⟨J', hJ', φ, hs⟩ := hm i ev he hpos
    obtain ⟨D', h3, h4⟩ := seed_replay hs fs s hf
    exact ⟨J', hJ', D', h3, h4⟩

/-- **One rule in front.** -/
theorem step {fs : List Rule} {s : Spot}
    (ih : ∀ n, 0 < n → ∀ v, Weak n v → Spread fun C => fanLaw n (fanHit v fs s C)) (f : Rule)
    (k : ℕ) (w : Window) (hw : Weak k w) : Spread fun C => fanLaw k (fanHit w (f :: fs) s C) := by
  by_cases hk : 2 ≤ k ∧ P657.ValidWindow k w
  swap
  · refine spread_null fun C => ?_
    filter_upwards [P658.fanLaw_perimeter k] with x hx
    rintro ⟨J, hJ, D, hD, -⟩
    obtain ⟨i, ev, -, he, -⟩ := found_cons hD
    subst hx
    simp [no_trace J x.2 hw hk] at he
  obtain ⟨hk, hw⟩ := hk
  obtain ⟨win, hwin⟩ := P799.Gap2_of
  obtain ⟨hr, hn⟩ := P798.Gap1_of
  obtain ⟨Q, hQ, h1, h2, h3⟩ := P842.Gap5_of P841.Gap4_of P804.Gap7_of win hwin k hk w hw (hr w)
    (hn k hk w hw).1 (P800.Gap3_of k hk w hw)
  have hr' : Measurable fun v : FanInput × P910.Subs => rootRecord w v.1 := (hr w).comp measurable_fst
  have : IsProbabilityMeasure (Q.map fun v => rootRecord w v.1) :=
    (Measure.isProbabilityMeasure_map_iff hr'.aemeasurable).2 hQ
  obtain ⟨q, hq, hb⟩ := average ih f (win w) (Q.map fun v => rootRecord w v.1)
  refine ⟨q, hq, fun C hC => ?_⟩
  have hp : ∀ᵐ v ∂Q, v.1.1.1 = k := by
    have h := P658.fanLaw_perimeter k
    rw [← h1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  refine le_trans ?_ (hb C hC)
  dsimp only
  rw [← h1, Measure.map_apply measurable_fst (fanHit_measurable _ _ _ _)]
  refine (measure_mono_ae (t := (fun v => (rootRecord w v.1, v.2)) ⁻¹' subHit f (win w) fs s C) ?_).trans
    (le_of_eq ?_)
  · filter_upwards [h3, hp] with v hv hvk hh
    exact hit_child hwin (hvk ▸ hk) (hvk ▸ hw) hv hC hh
  · rw [← Measure.map_apply (hr'.prodMk measurable_snd) (subHit_measurable _ _ _ _ _)]
    exact congrArg (fun m : Measure (P910.Rcd × P910.Subs) => m (subHit f (win w) fs s C)) h2

theorem whole_spread (k : ℕ) (w : Window) : Spread fun C => fanLaw k (fanHit w [] .whole C) := by
  refine spread_self fun C => .of_forall ?_
  rintro x ⟨J, -, D, hD, rfl⟩
  obtain rfl := Option.some.inj hD
  exact (start_filling J x.2 w).symm

theorem kid_eq (w : Window) (f : Rule) (C : S08.Filling) : fanHit w [] (.kid f) C = fanHit w [f] .whole C := by
  unfold fanHit
  simp only [found_kid]

/-- The survivor, also for a window with the active slot only: there it is the disk itself. -/
theorem front_spread (h : RootSurvivor) {f : Rule} (hf : Stops f) (k : ℕ) (hk : 0 < k) (w : Window) (hw : Weak k w) :
    Spread fun C => fanLaw k (fanHit w [] (.front f) C) := by
  by_cases hv : P657.ValidWindow k w
  · exact h k hk w hv f hf
  refine spread_self fun C => ?_
  filter_upwards [P658.fanLaw_perimeter k] with x hx
  rintro ⟨J, hJ, D, hD, rfl⟩
  subst hx
  have ht := no_trace J x.2 hw fun h => hv h.2
  cases w with
  | none => exact (hv fun p hp => by cases hp).elim
  | some p =>
    replace hD : spotAt (seeded J x.2) (startCaller J x.2 (some p)) (.front f) = some D := hD
    obtain ⟨l, hl, hD⟩ := Option.bind_eq_some_iff.1 hD
    have hl0 : l = 0 := by
      have := (hf _ _ hl).1
      rw [P910.steps_length, ht] at this
      simpa using this
    subst hl0
    split_ifs at hD
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hD
    obtain rfl := Option.some.inj hz
    have hlen : J.interior.boundary.length = x.1.1 := P656.boundary_length _
    unfold PeelState.pointedDisk
    dsimp only
    rw [P656.frameAt_active _ (show (startCaller J x.2 (some p)).sourceIndex <
      (startCaller J x.2 (some p)).disk.boundary.length from (show 0 < J.interior.boundary.length by omega))]
    change x.1 = (J.interior.rerootAt (J.interior.boundary.idxOf (J.interior.boundary[0]?.getD 0))).filling
    have h0 : J.interior.boundary.idxOf (J.interior.boundary[0]?.getD 0) = 0 := by
      cases hb : J.interior.boundary with
      | nil => rw [hb] at hlen; simp at hlen; omega
      | cons a l => simp
    rw [h0, reroot_zero _ (show 0 < J.interior.filling.1 from hk)]
    exact (start_filling J x.2 (some p)).symm

theorem spots (h : RootSurvivor) {s : Spot} (hs : s.Legal) (fs : List Rule) :
    ∀ k, 0 < k → ∀ w, Weak k w → Spread fun C => fanLaw k (fanHit w fs s C) := by
  induction fs with
  | cons f fs ih => exact fun k _ w hw => step ih f k w hw
  | nil =>
    intro k hk w hw
    cases s with
    | whole => exact whole_spread k w
    | kid f =>
      simp only [kid_eq]
      exact step (fun n _ v _ => whole_spread n v) f k w hw
    | front f => exact front_spread h hs k hk w hw

theorem Gap2_of : CriticalFK.P1664.Gap2 := fun h k hk w hw fs _ hs =>
  spots h hs fs k hk w fun p hp => ⟨(hw p hp).1, (hw p hp).2.1⟩

end CriticalFK.P1714

#print axioms CriticalFK.P1714.Gap2_of

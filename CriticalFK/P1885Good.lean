import CriticalFK.P1885Read
import CriticalFK.P1648Tops
import CriticalFK.P1338Old

/-! P1885, the good sample: `Site` collects what is known of it. A least length over an interval of steps tends to infinity (`low_top`); at the end of a sweep the active slot is new
(`no_old`; the argument of `P1648.tops_fixed`); so the ends of the consumer interfaces stand at the places of `Plc` (`place_ev`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1885
open I01 S08 P799 P965 P1153 P1374 P1160 P1645 P1647 P872 P1338
open P1644 (Set3 set3_ae Cut Win mn mn_limit above sw len no_back lim_flat lim_before)
open P1649 (On IsA IsT Bd Rim)
open P1884 (Smp Op)
open P1801 (OnceAll Work)
open P866 (Steady)
open P865 (firstAt firstAt_eq isRing)
open P1514 (lastAt lastAt_eq)
open P1793 (sd)

variable {Ω : Type} [MeasurableSpace Ω]

/-- What is known of one good sample and of its code. -/
structure Site (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode) : Prop where
  good : Good p ω c.key.requests m
  real : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m
  nice : ∀ᶠ j in atTop, P1684.Nice c (p.finite j ω) (p.scale j) m
  normal : P1629.Normal c
  steady : Steady c
  once : ∀ x P m, c.Realized x P m → OnceAll c x P m
  cover : P1801.Cover c
  keep : Keep c
  joint : Joint c

variable {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {n : S12.Address} {h i : ℕ}

/-- The sample number `j` as a bundle. -/
def Site.smp (Z : Site p ω m c) {j : ℕ} (hj : c.Realized (p.finite j ω) (p.scale j) m) : Smp c := ⟨_, _, _, hj, Z.once _ _ _ hj⟩

/-! ### Sequences -/

theorem fix_of {y : ℕ → ℤ} (hy : Sharp y) {d : ℤ} (h : ∃ᶠ j in atTop, y j = d) : ∀ᶠ j in atTop, y j = d := by
  rcases hy with ⟨e, he⟩ | hy | hy
  · obtain ⟨j, h1, h2⟩ := (h.and_eventually he).exists
    exact he.mono fun j hj => by rw [hj, ← h2, h1]
  · obtain ⟨j, h1, h2⟩ := (h.and_eventually (hy.eventually_gt_atTop d)).exists; omega
  · obtain ⟨j, h1, h2⟩ := (h.and_eventually (hy.eventually_lt_atBot d)).exists; omega

/-- Two such sequences which are often near each other are equal. -/
theorem sp_near {x y : ℕ → ℤ} (H : Sp x y) (N : ℤ) (h : ∃ᶠ j in atTop, x j ≤ y j + N ∧ y j ≤ x j + N) : ∀ᶠ j in atTop, x j = y j := by
  rcases H.cases with h1 | h1 | h1
  · exact h1
  · obtain ⟨j, h2, h3⟩ := (h.and_eventually (h1 (N + 1))).exists; omega
  · obtain ⟨j, h2, h3⟩ := (h.and_eventually (h1 (N + 1))).exists; omega

/-- A sharp sequence with constant bounds below is constant or tends to infinity. -/
theorem top_of_sharp {y : ℕ → ℤ} (hy : Sharp y) (hf : ¬ P965.Fixed y) {Q : ℕ → Prop} (hQ : ∃ᶠ j in atTop, Q j) (h0 : ∀ᶠ j in atTop, Q j → 0 ≤ y j) : Tendsto y atTop atTop := by
  rcases hy with h | h | h
  · exact (hf h).elim
  · exact h
  · obtain ⟨j, h1, h2, h3⟩ := (hQ.and_eventually (h0.and (h.eventually_lt_atBot 0))).exists
    have := h2 h1; omega

section one
variable (G : Good p ω h m) (hn : Here p ω n)
include G hn

/-- **A least length tends to infinity**, if the two cuts stand in the right order. -/
theorem low_top {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (s : F14.Side) (hle : ∃ᶠ j in atTop, stp p ω h m n t j ≤ stp p ω h m n u j) (N : ℤ) :
    ∀ᶠ j in atTop, N ≤ lowAt (fun j => p.finite j ω) p.scale h m n t u s j := by
  obtain ⟨a, v, hv, hf⟩ := G.node hn
  have g := G.three.ready.base
  have hV := G.env.adm.mono fun j hj => hj.2.1
  obtain ⟨f, x, C, e⟩ := P1644.cut_all G.three hv hf hn hV ht
  obtain ⟨f', y, C', e'⟩ := P1644.cut_all G.three hv hf hn hV hu
  have hno : ¬ ∃ᶠ j in atTop, f' j < f j := fun h1 => by
    obtain ⟨j, h2, h3, h4, h5⟩ := (hle.and_eventually ((P1513.order_persist g hv C'.fin C.fin h1).and (e.and e'))).exists
    simp only [stp] at h2
    rw [h4.1, h5.1] at h2; omega
  have W : Win p ω a v f f' x y := ⟨C, C', (not_frequently.1 hno).mono fun j hj => not_lt.1 hj⟩
  obtain ⟨μ, hμ, hl⟩ := mn_limit g hv (G.three.fine a v hv) W (P1644.num s)
  have h1 := hl.pos_mul_atTop hμ g.scale
  filter_upwards [h1.eventually_ge_atTop (N : ℝ), hn, hf, e, e', g.scale.eventually_gt_atTop 0] with j k1 ⟨c, k2⟩ k3 k4 k5 k6
  rw [div_mul_cancel₀ _ k6.ne'] at k1
  simp only [lowAt, k4.1, k5.1]
  rw [P1644.low_mn k2 k3 k5.2 s]
  exact_mod_cast k1
end one

/-- **The active slot at the end of a sweep is new.** -/
theorem no_old (Z : Site p ω m c) {t u : MosaicTime} (hi : (P865.reqs c)[i]? = some (.sweep n t u)) : ∀ᶠ j in atTop, ∀ s v,
    On (p.finite j ω) n (firstAt (p.finite j ω) (p.scale j) m (P865.reqs c) i) s (P965.sideLen (p.finite j ω) n (lastAt (p.finite j ω) (p.scale j) m (P865.reqs c) i) s) v →
      ¬ IsA (p.finite j ω) n (lastAt (p.finite j ω) (p.scale j) m (P865.reqs c) i) v := by
  have Z0 := Z.good
  have g := Z0.three.ready.base
  have hV := Z0.env.adm.mono fun j hj => hj.2.1
  have ht : IsCut c.key.requests n t := .sweep_first (List.mem_of_getElem? hi)
  have hu : IsCut c.key.requests n u := .sweep_last (List.mem_of_getElem? hi)
  have hop : Op c n i (.sweep n t u) := ⟨hi, rfl, .inl rfl⟩
  have hn : Here p ω n := Z.real.mono fun j hj => ((hop.states (Z.smp hj)).1).1
  obtain ⟨a, v, hv, hf⟩ := Z0.node hn
  have hfine := Z0.three.fine a v hv
  obtain ⟨f, x, C, e⟩ := P1644.cut_all Z0.three hv hf hn hV ht
  obtain ⟨f', y, C', e'⟩ := P1644.cut_all Z0.three hv hf hn hV hu
  have e1 : ∀ j, firstAt (p.finite j ω) (p.scale j) m (P865.reqs c) i = requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n t := fun j => firstAt_eq hi
  have e2 : ∀ j, lastAt (p.finite j ω) (p.scale j) m (P865.reqs c) i = requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n u := fun j => lastAt_eq hi
  have hlt : ∀ᶠ j in atTop, f j < f' j := by
    filter_upwards [Z.real, e, e'] with j h1 h2 h3
    have := (hop.states (Z.smp h1)).2.1
    change firstAt (p.finite j ω) (p.scale j) m (P865.reqs c) i < lastAt (p.finite j ω) (p.scale j) m (P865.reqs c) i at this
    rw [e1, e2, h2.1, h3.1] at this; exact this
  have one : ∀ s, ∀ᶠ j in atTop, ∀ v, On (p.finite j ω) n (f j) s (P965.sideLen (p.finite j ω) n (f' j) s) v → ¬ IsA (p.finite j ω) n (f' j) v := by
    intro s
    by_contra hfr
    have hfr : ∃ᶠ j in atTop, ∃ v, On (p.finite j ω) n (f j) s (P965.sideLen (p.finite j ω) n (f' j) s) v ∧ IsA (p.finite j ω) n (f' j) v := by
      refine (not_eventually.1 hfr).mono fun j hj => ?_
      push Not at hj; exact hj
    have W : Win p ω a v f f' x y := ⟨C, C', hlt.mono fun j hj => hj.le⟩
    have rec2 : ∃ᶠ j in atTop, (mn p ω a f f' (P1644.num s) j : ℝ) / p.scale j = (len p ω a j (f' j) (P1644.num s) : ℝ) / p.scale j := by
      refine (hfr.and_eventually (hn.and (hf.and (e.and (e'.and (Z.real.and hlt)))))).mono ?_
      rintro j ⟨⟨w, h1, h2⟩, ⟨c0, hc⟩, hf, ⟨-, k2⟩, ⟨-, k4⟩, hr, hl⟩
      rw [← P1644.low_mn hc hf k4 s, ← P1644.sideLen_eq hc hf k4 s]
      congr 2
      exact h2.low (hop.states (Z.smp hr)).1 hl h1
    obtain ⟨μ, -, hμ⟩ := mn_limit g hv hfine W (P1644.num s)
    have hxy : x ≤ y := not_lt.1 fun h1 => by
      obtain ⟨j, h2, h3⟩ := (hlt.and (P1514.lt_end g hv C'.fin C.fin h1)).exists; omega
    have before : x < y → ∀ l, Tendsto (fun j => (len p ω a j (f' j) (P1644.num s) : ℝ) / p.scale j) atTop (𝓝 l) → P143.BackAt (sw v (P1644.num s)) y l :=
      fun hxy l hl => by
        have : μ = l := tendsto_nhds_unique_of_frequently_eq hμ hl rec2
        exact ⟨x, hxy, fun r hr => this ▸ above g hv hfine W _ hμ hr.1 hr.2⟩
    by_cases h0 : G (path v) y = 0
    · -- a neutral cut
      have h1 : x ≠ y := by
        rintro rfl
        obtain ⟨j, hj⟩ := hlt.exists
        exact hj.ne (C.same_flat C' h0 j)
      have h2 := lt_of_le_of_ne hxy h1
      exact C'.no_loc h0 (zero_le.trans_lt h2) (P1644.num s) ⟨_, .inl rfl, .inl (before h2 _ (lim_flat g hv hfine C'.lt h0 le_rfl (C'.fin.tendsto g hv) _))⟩
    obtain ⟨I, q, hq, hI, hfI⟩ := (C'.fin.resolve_left fun h1 => h0 h1.1).2
    have hx := fun h1 : x = y => (h1 ▸ C : Cut p ω a v f y).at_jump g hv h0 hI
    interval_cases q
    · -- just before a jump
      have h1 : x ≠ y := fun h1 => by
        rcases hx h1 with h2 | h2 <;> obtain ⟨j, a, b, c⟩ := (hlt.and (h2.and hfI)).exists <;> omega
      obtain ⟨s', hne, hs'⟩ := P1644.other (P1644.num s)
      exact no_back hfine hne hs' C'.lt h0 (before (lt_of_le_of_ne hxy h1) _
        (lim_before g hv C'.lt h0 hI le_rfl (C'.fin.tendsto g hv) (hfI.mono fun j hj => by omega) _))
    -- just after a jump: then the jump lies in the sweep
    have hval := P1648.cut_valid hV hu
    obtain ⟨i', rfl⟩ := P1648.after_only Z0.three hV hv hf hval h0 hI (by filter_upwards [e', hfI] with j a b; rw [a.1, b])
    obtain ⟨j, h1, h2, h3⟩ := (Z.real.and (hval.and hlt)).exists
    have h4 := h2.2.2 i' (.inr rfl)
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h4
    obtain ⟨r, hr, ha, hj⟩ := P1645.designated_request h4
    have hop' : Op c n i' r := ⟨hr, ha, .inr hj⟩
    let A := Z.smp h1
    have k1 := P1884.op_apart A hop hop' (by rintro rfl; cases hi.symm.trans hr; cases hj)
    have k2 := P1884.op_lt A hop
    have k3 := P1884.op_lt A hop'
    have k4 : A.U i' = A.U i := by
      have h5 : A.U i = _ := e2 j
      obtain ⟨_, _, _, _, _, _, _, _, h6⟩ := P1683.jump_data A.adm hr ha hj
      have h6 : A.U i' = A.T i' + 1 := h6
      have h7 := (P865.jump_step hr hj ((P865.adm_of h1.1).valid _ _ hr)).1
      rw [ha] at h7
      have h8 : A.T i' = l := by
        have h9 : some (firstAt (p.finite j ω) (p.scale j) m (P865.reqs c) i') = some l := h7.symm.trans hl
        exact Option.some.inj h9
      rw [h5, h6, h8]
      simp [requestStep, hl]
    rcases k1 with k1 | k1 | ⟨-, k1, -⟩
    · omega
    · omega
    · cases k1
  filter_upwards [one .left, one .right, e, e'] with j h1 h2 h3 h4 s v
  rw [e1, e2, h3.1, h4.1]
  cases s
  · exact h1 v
  · exact h2 v

end CriticalFK.P1885
#print axioms CriticalFK.P1885.no_old

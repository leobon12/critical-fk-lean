import CriticalFK.P2141Size
import CriticalFK.P2046Plan
import CriticalFK.P1880Kids

/-! P2141: `P2046.Gap4`. For large sizes the perimeters of the callers below the entry are in the windows of a table which is shown in the limit
(`P1772.cut_limit`), so the table is ready (`ready_of`) and every side gets a ball (`gives_of`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2141
open I01 P1856 P2046
open P1295 (nodePerim)

theorem rope_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (C : Case) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c,
    P1471.Rope C.c C.x.primary.scale (fun j => C.x.primary.finite j s.1) (C.x.primary.limit s.1).tree s.2 := by
  have hp := P599.marked_of_surface C.kind C.x C.blocks.1
  obtain ⟨ν, B, -, -, hB, dx⟩ := P1471.trees h1 h3 C.kind
  obtain ⟨-, -, hP, mf, -⟩ := (P1471.kind_of hp).basic
  have := P599.Cut.markLaw_sfinite
  refine (ae_allCharts C.x.primary C.c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent C.x.primary C.c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable C.x.primary C.c bound j (mf j)))
  refine (ae_restrict_iff' hS).2 ?_
  filter_upwards [P1471.knots_ae h1 h3 hp C.c (dx C.Ω C.x.primary hp).2 bound] with z a1 hz
  exact P1471.Knots.rope hB hP (a1 hz)

/-- Children below an entry are born in a step. -/
theorem born_ae (hB : Base) (C : Case) (e : ℕ) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∀ a r, ∀ᶠ j in atTop, ∀ d ca,
    entryOf (C.scene j s) e = some d → descendCaller (C.scene j s).real.sample.2.1 d a = some ca →
      Born (C.scene j s).real.sample.2.1 ca r := by
  filter_upwards [rope_ae hB.1 hB.2.1 C, bit_ae hB C] with s h1 h2 a r
  obtain ⟨N, hN⟩ := h1.line
  exact (P1471.shift_ev (Q := fun j => ∀ d ca, entryOf (C.scene j s) e = some d → descendCaller (C.scene j s).real.sample.2.1 d a = some ca →
    Born (C.scene j s).real.sample.2.1 ca r) N).1
    (entry_born (hN fun j => (h1.chain.track.place _).some) (fun j => h2 (j + N)) (some C.b) e a r)

/-- Perimeter of the caller at address a below the entry e, at size number j. -/
def size (C : Case) (e : ℕ) (s : C.Ω × MosaicMarks) (j : ℕ) (a : S12.Address) : ℝ :=
  ((entryOf (C.scene j s) e).map fun d => sz (C.scene j s).real.sample.2.1 d a).getD 0

theorem size_entry {C : Case} {e : ℕ} {s : C.Ω × MosaicMarks} {j : ℕ} {d} (h : entryOf (C.scene j s) e = some d) (a : S12.Address) :
    size C e s j a = sz (C.scene j s).real.sample.2.1 d a := by
  unfold size; rw [h]; rfl

theorem perim_normal (m : EntryMode) (T : S12.PrimaryInput) (a : S12.Address) : nodePerim (normalTree m T a) = nodePerim (T a) := by
  unfold normalTree
  cases T a with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

theorem scale_atTop (C : Case) : Tendsto C.x.primary.scale atTop atTop := (P1159.labels_ring C.blocks.1).1

/-- **Perimeters converge.** -/
theorem size_ae (hB : Base) (C : Case) (e : ℕ) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∀ a,
    Tendsto (fun j => size C e s j a / C.x.primary.scale j) atTop (𝓝 (nodePerim ((Case.look C e s).2.1 a))) := by
  filter_upwards [P1772.cut_limit hB.1 hB.2.1 C.blocks C.sep] with s hs a
  have hP := scale_atTop C
  have hc : Continuous fun A : ChartCut C.c => nodePerim (A.2.2 (some C.b) e a) := P1295.continuous_nodePerim.comp (by fun_prop)
  have h2 := (hc.tendsto _).comp hs
  have h3 : nodePerim ((Case.look C e s).2.1 a) = nodePerim ((C.L.cut C.c s).2.2 (some C.b) e a) := perim_normal _ _ _
  rw [h3]
  have h4 : Tendsto (fun j => 2 / C.x.primary.scale j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hP
  refine tendsto_of_tendsto_of_dist h2 (squeeze_zero' (.of_forall fun j => dist_nonneg) ?_ h4)
  filter_upwards [hP.eventually_gt_atTop 1] with j hj
  have h0 : (0 : ℝ) ≤ 2 / C.x.primary.scale j := by positivity
  cases hd : entryOf (C.scene j s) e with
  | none =>
    have hd' : cutEntry C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (some C.b) e = none := hd
    have e1 : size C e s j a = 0 := by unfold size; rw [hd]; rfl
    simp only [Function.comp, finiteChartCut, hd', Option.map_none, Option.getD_none, e1, zero_div]
    simpa [S12.emptyPrimary, P1295.nodePerim] using h0
  | some d =>
    have hd' : cutEntry C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (some C.b) e = some d := hd
    rw [size_entry hd]
    have e2 : (finiteChartCut C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2).2.2 (some C.b) e a =
        callerTree (C.x.primary.finite j s.1).2.1 d (C.x.primary.scale j) (pairAreaUnit (C.x.primary.scale j)) a := by
      simp only [finiteChartCut, hd']; rfl
    simp only [Function.comp, e2]
    cases hc : descendCaller (C.x.primary.finite j s.1).2.1 d a with
    | none =>
      have e1 : sz (C.scene j s).real.sample.2.1 d a = 0 := by
        unfold sz
        rw [show descendCaller (C.scene j s).real.sample.2.1 d a = none from hc]; rfl
      have e3 : callerTree (C.x.primary.finite j s.1).2.1 d (C.x.primary.scale j) (pairAreaUnit (C.x.primary.scale j)) a = .inl () := by
        unfold callerTree; rw [hc]
      rw [e1, e3]
      simpa [P1295.nodePerim] using h0
    | some c =>
      have e3 : callerTree (C.x.primary.finite j s.1).2.1 d (C.x.primary.scale j) (pairAreaUnit (C.x.primary.scale j)) a =
          .inr (callerNode (C.x.primary.finite j s.1).2.1 c (Encodable.encode a) (C.x.primary.scale j) (pairAreaUnit (C.x.primary.scale j))) := by
        unfold callerTree; rw [hc]
      rw [sz_some (show descendCaller (C.scene j s).real.sample.2.1 d a = some c from hc), dist_comm, Real.dist_eq, e3]
      exact P1880.perim_near c _ hj _

theorem exact_of_good {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : P659.Located D) : P872.Exact D :=
  ⟨h.flip, h.cross, fun a ha => h.next a fun ⟨i, hi⟩ => P872.crossed_off ha i hi⟩

/-- **`P2046.Gap4`: every triangle gets a ball.** -/
theorem Gap4_of : CriticalFK.P2046.Gap4 := by
  intro hB C e h
  filter_upwards [born_ae hB C e, size_ae hB C e, fit_ae C, bit_ae hB C] with s hborn hsize hfit hbit hS
  have hP := scale_atTop C
  -- sizes of the listed callers
  have hpos : ∀ᶠ j in atTop, ∀ r ∈ h, 0 < size C e s j r.1 := by
    refine (Filter.eventually_all_finite h.finite_toSet).2 fun r hr => ?_
    filter_upwards [(hsize r.1).eventually_const_lt (hS.nodes r hr), hP.eventually_gt_atTop 0] with j h1 h2
    simpa using (lt_div_iff₀ h2).1 h1
  have split : ∀ {Q : ℕ → Row → S12.Address → ℕ → Prop}, (∀ r ∈ h, ∀ a i, r.1 = a ++ [i] → ∀ᶠ j in atTop, Q j r a i) →
      ∀ᶠ j in atTop, ∀ r ∈ h, ∀ a i, r.1 = a ++ [i] → Q j r a i := fun {Q} hQ => by
    refine (Filter.eventually_all_finite h.finite_toSet).2 fun r hr => ?_
    rcases List.eq_nil_or_concat r.1 with h0 | ⟨a, i, h0⟩
    · exact .of_forall fun j a i h1 => by rw [h0] at h1; simp at h1
    · rw [List.concat_eq_append] at h0
      filter_upwards [hQ r hr a i h0] with j hj a' i' h1
      obtain ⟨rfl, h2⟩ := List.append_inj' (h0.symm.trans h1) rfl
      cases h2
      exact hj
  have hb := split (Q := fun j _ a i => ∀ d ca, entryOf (C.scene j s) e = some d → descendCaller (C.scene j s).real.sample.2.1 d a = some ca →
    Born (C.scene j s).real.sample.2.1 ca i) fun r _ a i _ => hborn a i
  have hw := split (Q := fun j r a i => (r.2.1.1 : ℝ) * size C e s j a < size C e s j (a ++ [i]) ∧ size C e s j (a ++ [i]) < r.2.1.2 * size C e s j a ∧
      ∀ k ≤ i + 1, k ≠ i → size C e s j (a ++ [k]) < r.2.1.1 * size C e s j a ∨ (r.2.1.2 : ℝ) * size C e s j a < size C e s j (a ++ [k])) fun r hr a i h0 => by
    obtain ⟨a', ⟨p, q⟩, Bs⟩ := r
    dsimp only at h0
    subst h0
    obtain ⟨-, hwin⟩ := hS.window a i p q Bs hr
    have low : ∀ {u : ℚ} {A A' : S12.Address}, (u : ℝ) * nodePerim ((Case.look C e s).2.1 A) < nodePerim ((Case.look C e s).2.1 A') →
        ∀ᶠ j in atTop, (u : ℝ) * size C e s j A < size C e s j A' := fun {u A A'} h1 => by
      filter_upwards [((hsize A).const_mul (u : ℝ)).eventually_lt (hsize A') h1, hP.eventually_gt_atTop 0] with j h2 h3
      rw [← mul_div_assoc] at h2
      exact (div_lt_div_iff_of_pos_right h3).1 h2
    have high : ∀ {u : ℚ} {A A' : S12.Address}, nodePerim ((Case.look C e s).2.1 A') < (u : ℝ) * nodePerim ((Case.look C e s).2.1 A) →
        ∀ᶠ j in atTop, size C e s j A' < (u : ℝ) * size C e s j A := fun {u A A'} h1 => by
      filter_upwards [(hsize A').eventually_lt ((hsize A).const_mul (u : ℝ)) h1, hP.eventually_gt_atTop 0] with j h2 h3
      rw [← mul_div_assoc] at h2
      exact (div_lt_div_iff_of_pos_right h3).1 h2
    have hi := hwin i
    rw [ite_eq_left rfl] at hi
    refine (low hi.1).and ((high hi.2).and ((Filter.eventually_all_finite (finite_Iic (i + 1))).2 fun k _ => ?_))
    by_cases hk : k = i
    · exact .of_forall fun j h1 => absurd hk h1
    have h1 := hwin k
    rw [ite_eq_right hk] at h1
    rcases h1 with h1 | h1
    · exact (high h1).mono fun j hj _ => .inl hj
    · exact (low h1).mono fun j hj _ => .inr hj
  filter_upwards [hpos, hb, hw, hfit] with j j1 j2 j3 j4 d hd
  have hg := (disk_of_entry (hbit j) j4.2 hd).1
  simp only [size_entry hd] at j1 j3
  have H : Sized (C.scene j s).real.sample.2.1 h d := by
    refine ⟨exact_of_good hg.2, j1, fun a i hi c hc => ?_, fun a i p q Bs hr => ?_⟩
    · obtain ⟨w, Bs, hr⟩ := hi
      exact j2 _ hr a i rfl d c hd hc
    · exact ⟨(hS.window a i p q Bs hr).1, j3 _ hr a i rfl⟩
  have R := ready_of hS.once (fun r hr => (hS.balls r hr).1) H
  refine ⟨?_, fun α t ht => gives_of R hS.root _ (ht ▸ side_mem d.disk α)⟩
  obtain ⟨w, Bs, hr⟩ := hS.root
  have h0 := j1 _ hr
  rw [sz_some (a := []) (c := d) rfl] at h0
  exact_mod_cast h0

end CriticalFK.P2141
#check (CriticalFK.P2141.Gap4_of : CriticalFK.P2046.Gap4)
#print axioms CriticalFK.P2141.Gap4_of

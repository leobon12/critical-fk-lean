import CriticalFK.P1694Defs

/-! P1694: two runs with the same limit tree and the same axes cut off the same children after the stop. If a child is cut off before the stop in one
run, then it is owned by a sweep, which the axes show, or it is a named caller; in the other run it can then not lie in the terminal. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode}

/-- Every named caller of a run is marked. -/
theorem marked_ev (h : Run c P x m t C) {f : S12.Address} (hf : f ∈ names c) :
    ∀ᶠ j in (V : Filter ℕ), P1578.Marked (x j) (P j) (reqs c) (m j) f := by
  filter_upwards [holds_ev h hf] with j hj
  refine hj.imp id (Or.imp id ?_)
  rintro ⟨p, hp, h1, h2, u, hu⟩
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨r, hr, rfl⟩ := piece_request hn
  rw [P562.readMosaicPiece_request] at h1 h2
  exact ⟨n, r, u, hr, fun ⟨u, v, h⟩ => h1 u v h, P1578.under_of h2, hu⟩

/-- The step which cuts off a child, with a flag of the child. -/
theorem kid_flag (K : Ctx c P x m t C i e s a v) {k : ℕ} {I : ℕ → ℕ} (hI : Cuts x a k I) : ∀ᶠ j in atTop, ∃ ev d f,
    mosaicCaller (x j) e = some d ∧ (mosaicTrace (x j) e)[I j]? = some ev ∧ .inl f ∈ range ev.child.dart ∧
      finiteCaller (x j) (P873.child a k) = some (detachedCaller (x j).2.1 d ev) := by
  obtain ⟨H, g, -⟩ := K.run.base
  filter_upwards [hI, K.spot, volume_big g K.run.fine (P873.child a k) 0] with j ⟨ev, d, q1, q2, q3⟩ hj hvol
  have hc : mosaicCaller (x j) e = some d := hj.trans q2
  have q1' : (mosaicTrace (x j) e)[I j]? = some ev := by rw [P1374.trace_same hj]; exact q1
  obtain ⟨z, hz, hev, hx, hsp, -⟩ := P872.step_data hc q1'
  have hvol := hvol _ q3
  rw [P505.detachedCaller_disk] at hvol
  obtain ⟨f, hf⟩ := P1578.child_flag (P872.exact_event hx hev).1 hvol.ne'
  exact ⟨ev, d, f, hc, q1', hf, q3⟩

/-- A step after the stop lies in no sweep of the caller. -/
theorem sweep_before (K : Ctx c P x m t C i e s a v) {n : ℕ} {y z : MosaicTime} (hn : (reqs c)[n]? = some (.sweep e y z)) (j : ℕ) :
    requestStep (x j) (P j) (reqs c) (m j) e z ≤ stp c P x m e s j := by
  have A := P865.adm_of (K.run.real j).1
  have hne : n ≠ i := by rintro rfl; rw [K.req] at hn; cases hn
  have := A.separate n _ i _ hn K.req hne
  unfold MosaicPiece.Separate at this
  rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
  exact this rfl

/-- The caller has one terminal only. -/
theorem terminal_one (K : Ctx c P x m t C i e s a v) {n : ℕ} {y : MosaicTime} (hn : (reqs c)[n]? = some (.terminal e y)) : y = s := by
  have A := P865.adm_of (K.run.real 0).1
  by_cases hne : n = i
  · subst hne; rw [K.req] at hn; cases hn; rfl
  have := A.separate n _ i _ hn K.req hne
  unfold MosaicPiece.Separate at this
  rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
  exact absurd rfl this

/-- A named caller below e is not cut off after the stop. -/
theorem not_named (K : Ctx c P x m t C i e s a v) {k : ℕ} {I : ℕ → ℕ} (hI : Cuts x a k I) {f : S12.Address} (hf : f ∈ names c)
    (hu : P865.Under e f) (hne : e ≠ f) (hfa : ∀ᶠ j in (V : Filter ℕ), mosaicCaller (x j) f = finiteCaller (x j) (P873.child a k)) :
    ¬ ∀ᶠ j in (V : Filter ℕ), stp c P x m e s j ≤ I j := by
  intro h
  obtain ⟨j, h1, h2, h3, ev, d, u, q1, q2, q3, q4⟩ := (h.and ((marked_ev K.run hf).and (hfa.and (along (kid_flag K hI))))).exists
  have A := P865.adm_of (K.run.real j).1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (valid_at K.run.real K.req j).2.2.1
  have hy : mosaicState (x j) e (stp c P x m e s j) = some y := hy
  obtain ⟨z, hz, -, -, hsp, -⟩ := P872.step_data q1 q2
  have h5 := (P872.state_anti q1 h1 hy hz).2 (hsp.child q3)
  have h6 := (P872.state_anti q1 (Nat.zero_le _) (P874.requestState_zero q1) hy).1.good.range_subset h5
  refine P1578.no_above A h2 hu hne K.req rfl rfl (t := u) ?_ ?_
  · change P1578.rng (x j) u ⊆ ((mosaicState (x j) e (stp c P x m e s j)).map (·.disk.cell)).getD ∅
    rw [hy]; exact h6
  · rw [P865.nameDarts_eq (h3.trans q4), P505.detachedCaller_disk]; exact q3

end

section two
variable {c : FiniteChartCode} {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {m m' : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C C' : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode}

/-- **The same children are cut off after the stop.** -/
theorem after_mono (K : Ctx c P x m t C i e s a v) (K' : Ctx c P' x' m' t C' i e s a v) (hC : C.1 = C'.1) {k : ℕ}
    (h : After c P x m e s a k) : After c P' x' m' e s a k := by
  obtain ⟨H, g, hF⟩ := K.run.base
  obtain ⟨H', g', hF'⟩ := K'.run.base
  obtain ⟨I, τ, h0, hAt, hI⟩ := P1483.kid_step g hF K.node k
  obtain ⟨I', τ', h0', hAt', hI'⟩ := P1483.kid_step g' hF' K'.node k
  have hI : Cuts x a k I := hI
  have hI' : Cuts x' a k I' := hI'
  obtain rfl : τ = τ' := K.run.fine.good.ties a v K.node τ τ' h0
    ((cuts_size g K.run.fine K.node hAt hI).symm.trans (cuts_size g' K'.run.fine K'.node hAt' hI'))
  have hs := h I hI
  rcases after_or K' k hI' with ⟨h1, -⟩ | ⟨-, hs'⟩
  · exact h1
  exfalso
  -- the owner of the step in the second run
  have hown : ∀ᶠ j in (V : Filter ℕ), ∃ n ∈ Iio (reqs c).length, ∃ r, (reqs c)[n]? = some r ∧
      ((∃ y z, r = .sweep e y z ∧ requestStep (x' j) (P' j) (reqs c) (m' j) e y ≤ I' j ∧ I' j < requestStep (x' j) (P' j) (reqs c) (m' j) e z) ∨
        (holds r = true ∧ ∃ b, P865.Under (P873.child e b) r.address ∧ mosaicCaller (x' j) (P873.child e b) = finiteCaller (x' j) (P873.child a k))) := by
    filter_upwards [hs', along (kid_flag K' hI'), marked_ev K'.run K'.named] with j h1 ⟨ev, d, f, q1, q2, q3, q4⟩ h2
    have A := P865.adm_of (K'.run.real j).1
    obtain ⟨n, r, hr, hh, h3⟩ := P1578.owner A h2 q1 q2 (P872.child_at q1 q2 q3)
    refine ⟨n, (List.getElem?_eq_some_iff.1 hr).1, r, hr, ?_⟩
    rcases h3 with ⟨y, z, rfl, h3, h4⟩ | ⟨y, rfl, h3⟩ | ⟨-, -, -, h3⟩ | ⟨b, d', h3, h4, -, rfl⟩
    · exact Or.inl ⟨y, z, rfl, h3, h4⟩
    · obtain rfl := terminal_one K' hr
      exact absurd (show stp c P' x' m' e y j ≤ I' j from h3) (not_le.2 h1)
    · exact absurd q3 h3
    · exact Or.inr ⟨hh, b, h3, h4.trans q4.symm⟩
  obtain ⟨n, -, hn⟩ := pick (finite_Iio _) (q := fun n j => ∃ r, (reqs c)[n]? = some r ∧
      ((∃ y z, r = .sweep e y z ∧ requestStep (x' j) (P' j) (reqs c) (m' j) e y ≤ I' j ∧ I' j < requestStep (x' j) (P' j) (reqs c) (m' j) e z) ∨
        (holds r = true ∧ ∃ b, P865.Under (P873.child e b) r.address ∧ mosaicCaller (x' j) (P873.child e b) = finiteCaller (x' j) (P873.child a k)))) hown
  obtain ⟨-, r, hr, -⟩ := hn.exists
  have hn : ∀ᶠ j in (V : Filter ℕ), (∃ y z, r = .sweep e y z ∧ requestStep (x' j) (P' j) (reqs c) (m' j) e y ≤ I' j ∧
        I' j < requestStep (x' j) (P' j) (reqs c) (m' j) e z) ∨
      (holds r = true ∧ ∃ b, P865.Under (P873.child e b) r.address ∧ mosaicCaller (x' j) (P873.child e b) = finiteCaller (x' j) (P873.child a k)) := by
    filter_upwards [hn] with j ⟨r', hr', h⟩
    cases hr.symm.trans hr'
    exact h
  by_cases hsw : ∃ y z, r = .sweep e y z
  · -- a sweep: the axes show it
    obtain ⟨y, z, rfl⟩ := hsw
    have hw' : Tendsto (fun j => (finiteScales c (x' j) (P' j) (m' j)).2.2 (sweepRank (reqs c) n)) atTop (𝓝 (C.1.2.2 (sweepRank (reqs c) n))) := by
      rw [hC]; exact tendsto_pi_nhds.1 K'.run.cut.fst_nhds.snd_nhds.snd_nhds _
    have hw : Tendsto (fun j => (finiteScales c (x j) (P j) (m j)).2.2 (sweepRank (reqs c) n)) atTop (𝓝 (C.1.2.2 (sweepRank (reqs c) n))) :=
      tendsto_pi_nhds.1 K.run.cut.fst_nhds.snd_nhds.snd_nhds _
    have hin : ∀ᶠ j in (V : Filter ℕ), requestStep (x' j) (P' j) (reqs c) (m' j) e y ≤ I' j ∧ I' j < requestStep (x' j) (P' j) (reqs c) (m' j) e z := by
      filter_upwards [hn] with j hj
      rcases hj with ⟨y', z', h1, h2⟩ | ⟨-, b, h1, -⟩
      · cases h1; exact h2
      · have h2 := h1.length.1
        rw [P873.child_length] at h2
        exact absurd h2 (by change ¬ e.length + 1 ≤ e.length; omega)
    have key : ∀ {q : ℕ → Prop}, (∀ᶠ j in (V : Filter ℕ), q j) → (∀ᶠ j in atTop, ¬ q j) → False := fun h1 h2 =>
      let ⟨_, h3, h4⟩ := (h1.and (along h2)).exists
      h4 h3
    rcases P1693.window_iff K'.run.fine.good g' hr K'.node K'.spot hw' h0' hAt' (hI'.mono fun j ⟨ev, _, h, _⟩ => ⟨ev, h⟩) with ⟨h1, -⟩ | ⟨-, h1⟩
    swap
    · exact key hin h1
    rcases P1693.window_iff K.run.fine.good g hr K.node K.spot hw h0 hAt (hI.mono fun j ⟨ev, _, h, _⟩ => ⟨ev, h⟩) with ⟨-, h2⟩ | ⟨h2, -⟩
    swap
    · exact h2 h1
    refine key hs (h2.mono fun j hj => not_le.2 (lt_of_lt_of_le hj.2 (sweep_before K hr j)))
  · -- a named caller
    have hn : ∀ᶠ j in (V : Filter ℕ), holds r = true ∧ P865.Under e (r.address.take (e.length + 1)) ∧ e ≠ r.address.take (e.length + 1) ∧
        P865.Under (r.address.take (e.length + 1)) r.address ∧
        mosaicCaller (x' j) (r.address.take (e.length + 1)) = finiteCaller (x' j) (P873.child a k) := by
      filter_upwards [hn] with j hj
      rcases hj with ⟨y', z', h1, -⟩ | ⟨h0, b, h1, h2⟩
      · exact absurd ⟨y', z', h1⟩ hsw
      · have h3 := h1.length.2
        rw [P873.child_length] at h3
        rw [h3]
        exact ⟨h0, .single ⟨b, rfl⟩, fun h => P865.child_ne e b h.symm, h1, h2⟩
    set f := r.address.take (e.length + 1) with hf
    obtain ⟨-, k1, k2, k3, k4, -⟩ := hn.exists
    have hfn : f ∈ names c := P1578.names_of (List.mem_of_getElem? hr) k1 k4
    obtain ⟨b, w, hb, h1, h2⟩ := common K.run K'.run hfn
    obtain rfl : b = P873.child a k := by
      obtain ⟨j, h3, ⟨-, -, -, -, h4⟩, h5, d, h6, -⟩ := ((along h2).and (hn.and ((along (P1483.names_ev hF' (P873.child a k))).and
        (along (hF' (P873.child a k)))))).exists
      exact h5 b d h6 ((h3.symm.trans h4).trans h6)
    exact not_named K hI hfn k2 k3 (along h1) hs

theorem after_iff (K : Ctx c P x m t C i e s a v) (K' : Ctx c P' x' m' t C' i e s a v) (hC : C.1 = C'.1) (k : ℕ) :
    After c P x m e s a k ↔ After c P' x' m' e s a k := ⟨after_mono K K' hC, after_mono K' K hC.symm⟩

end two
end CriticalFK.P1694
#print axioms CriticalFK.P1694.after_iff

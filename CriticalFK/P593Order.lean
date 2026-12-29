import CriticalFK.P593Clock

/-! P593: two runs with one limit tree and equal axes have the same ranks: the jumps which a request designates stand at the same time. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01 S08 P1153 P1163 P560 P1695
open P1694 (mix mix_ev mix_tendsto mix_all even_ev mix_even mix_odd)

variable {c : FiniteChartCode} {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {m m' : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C C' : ChartCut c}
  {e a : S12.Address} {v : S12.PrimaryNode}

theorem mix_seq (h : Run c P x m t C) (h' : Run c P' x' m' t C') : P1159.Seq (mix P P') (mix x x') t := by
  refine ⟨mix_tendsto (f' := P) (g' := P') (F := fun a _ => a) h.seq.scale h'.seq.scale, fun a => ?_, fun a ε hε => ?_⟩
  · exact mix_tendsto (F := fun (P : ℝ) (x : PalmSample) => finitePrimary x P (pairAreaUnit P) a) (h.seq.node a) (h'.seq.node a)
  · exact mix_ev (q := fun (P : ℝ) (x : PalmSample) => P1159.Balanced x P a ε) (h.seq.ring a ε hε) (h'.seq.ring a ε hε)

/-- The caller e of a run stands at the address a. The chart need not name e: a bridge alone does not name its caller. -/
structure Site (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (t : S12.PrimaryInput) (C : ChartCut c)
    (e a : S12.Address) (v : S12.PrimaryNode) : Prop where
  run : Run c P x m t C
  spot : ∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a
  node : t a = .inr v

theorem site_of (S : Spot c P x m t C e a v) : Site c P x m t C e a v := ⟨S.run.run, S.spot, S.node⟩

/-- One rank selects one time: if the rank ρ selects steps in both runs, their times have the same limit. -/
theorem rank_time (S : Site c P x m t C e a v) (S' : Site c P' x' m' t C' e a v) (u : MosaicMarks) {i : ℕ} {J J' : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, designatedStep (x n) (P n) (reqs c) u e i = some (J n))
    (h' : ∀ᶠ n in atTop, designatedStep (x' n) (P' n) (reqs c) u e i = some (J' n)) :
    ∃ τ : ℝ≥0, Tendsto (fun n => (J n : ℝ) / F05.peelingTime (P n)) atTop (𝓝 (τ : ℝ)) ∧
      Tendsto (fun n => (J' n : ℝ) / F05.peelingTime (P' n)) atTop (𝓝 (τ : ℝ)) := by
  let H : ∀ j, P1159.Placement (mix x x' j) := fun j =>
    (mix_all (f' := x) (g' := x') (q := fun x _ => Nonempty (P1159.Placement x)) S.run.place S'.run.place j).some
  obtain ⟨g, -⟩ := P1159.SeqBase_of _ _ t H S.run.fine.good (mix_seq S.run S'.run)
  have hs : ∀ᶠ n in atTop, designatedStep (mix x x' n) (mix P P' n) (reqs c) u e i = some (mix J J' n) := by
    filter_upwards [P1694.half.eventually h, P1694.half.eventually h'] with n h1 h2
    unfold mix; split_ifs <;> assumption
  obtain ⟨I, τ, -, -, hA, h3⟩ := P1374.designated_limit (p := P1159.seqData (mix P P') (mix x x') t H) (ω := ()) g (n := e) S.node
    (mix_ev (q := fun (x : PalmSample) (_ : ℕ) => mosaicCaller x e = finiteCaller x a) (f' := id) (g' := id) S.spot S'.spot)
    (P1159.positive_of S.run.real) (m := u) (i := i) (hs.mono fun n hn => Option.isSome_iff_exists.2 ⟨_, hn⟩)
  have hI : Tendsto (fun n => (I n : ℝ) / F05.peelingTime (mix P P' n)) atTop (𝓝 (τ : ℝ)) := P1374.at_tendsto g S.node hA
  have hJ : Tendsto (fun n => ((mix J J' n : ℕ) : ℝ) / F05.peelingTime (mix P P' n)) atTop (𝓝 (τ : ℝ)) := by
    refine hI.congr' ?_
    filter_upwards [hs, h3] with n h1 h2
    rw [Option.some.inj (h1.symm.trans h2)]
  have e1 : Tendsto (fun n : ℕ => 2 * n) atTop atTop := tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  have e2 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  exact ⟨τ, (hJ.comp e1).congr fun n => by simp only [Function.comp, mix_even], (hJ.comp e2).congr fun n => by simp only [Function.comp, mix_odd]⟩

/-- What a jump request asks for, for all marks. -/
theorem asks {i : ℕ} {r : MosaicRequest} (hr : (reqs c)[i]? = some r) (hj : r.isJump = true) (ha : r.address = e) :
    ∃ (κ : ℚ) (f : Bool), ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
      designatedStep x P (reqs c) m e i = (mosaicJumpIndices x e P κ f)[m.2[i]?.getD 0]? := by
  subst ha
  cases r with
  | bridge b κ => exact ⟨κ, false, fun x P m => by unfold designatedStep; rw [hr]; exact ite_eq_left rfl⟩
  | face b κ => exact ⟨κ, true, fun x P m => by unfold designatedStep; rw [hr]; exact ite_eq_left rfl⟩
  | chunk b κ y z => exact ⟨κ, true, fun x P m => by unfold designatedStep; rw [hr]; exact ite_eq_left rfl⟩
  | _ => cases hj

/-- Two ranks which select the same limiting time are not strictly ordered. -/
theorem rank_not_lt (S : Site c P x m t C e a v) (S' : Site c P' x' m' t C' e a v) {u u' : MosaicMarks} {i : ℕ} {I I' : ℕ → ℕ} {τ : ℝ≥0}
    {r : MosaicRequest} (hr : (reqs c)[i]? = some r) (hj : r.isJump = true) (ha : r.address = e)
    (h : ∀ᶠ n in atTop, designatedStep (x n) (P n) (reqs c) u e i = some (I n))
    (h' : ∀ᶠ n in atTop, designatedStep (x' n) (P' n) (reqs c) u' e i = some (I' n))
    (hI : Tendsto (fun n => (I n : ℝ) / F05.peelingTime (P n)) atTop (𝓝 (τ : ℝ)))
    {H : ∀ j, P1159.Placement (x' j)} (g : P1374.Base (P1159.seqData P' x' t H) ()) (hA : P1374.At (P1159.seqData P' x' t H) () a v I' τ) :
    ¬ u.2[i]?.getD 0 < u'.2[i]?.getD 0 := by
  intro hlt
  have pos := P1159.positive_of S.run.real
  obtain ⟨κ, f, hD⟩ := asks (c := c) hr hj ha
  -- the smaller rank is defined in the second run
  have hJ : ∀ᶠ n in atTop, ∃ j, designatedStep (x' n) (P' n) (reqs c) u e i = some j ∧ j < I' n := by
    filter_upwards [h'] with n hn
    rw [hD] at hn
    rw [hD]
    obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 hn
    refine ⟨_, List.getElem?_eq_getElem (hlt.trans h2), ?_⟩
    rw [← h3]
    have srt : (mosaicJumpIndices (x' n) e (P' n) κ f).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    exact List.pairwise_iff_getElem.1 srt _ _ _ _ hlt
  let J' : ℕ → ℕ := fun n => (designatedStep (x' n) (P' n) (reqs c) u e i).getD 0
  have hJ1 : ∀ᶠ n in atTop, designatedStep (x' n) (P' n) (reqs c) u e i = some (J' n) ∧ J' n < I' n := by
    filter_upwards [hJ] with n ⟨j, h1, h2⟩
    simp only [J', h1, Option.getD_some, h2, and_self]
  obtain ⟨σ, s1, s2⟩ := rank_time S S' u h (hJ1.mono fun _ h => h.1)
  obtain rfl := P1695.time_unique hI s1
  obtain ⟨I₂, τ₂, -, -, hA₂, h3⟩ := P1374.designated_limit (p := P1159.seqData P' x' t H) (ω := ()) g (n := e) S'.node S'.spot pos (m := u) (i := i)
    (hJ1.mono fun n hn => Option.isSome_iff_exists.2 ⟨_, hn.1⟩)
  have h4 : ∀ᶠ n in atTop, I₂ n = J' n := by
    filter_upwards [h3, hJ1] with n h1 h2 using Option.some.inj (h1.symm.trans h2.1)
  have h5 : τ₂ = τ := P1695.time_unique (P1374.at_tendsto g S'.node hA₂) (s2.congr' (h4.mono fun n hn => by
    change _ = (I₂ n : ℝ) / F05.peelingTime (P' n); rw [hn]))
  subst h5
  obtain ⟨n, h6, h7, h8⟩ := ((P1374.At.same (p := P1159.seqData P' x' t H) (ω := ()) g S'.node hA hA₂).and (h4.and hJ1)).exists
  exact absurd (h6.trans h7) h8.2.ne'

/-- **Two runs with equal axes have the same rank at a jump.** -/
theorem same_rank (S : Spot c P x m t C e a v) (S' : Spot c P' x' m' t C' e a v) (hC : C.1 = C'.1) {u u' : MosaicMarks}
    (hu : ∀ᶠ n in atTop, (m n).2 = u.2) (hu' : ∀ᶠ n in atTop, (m' n).2 = u'.2) {i : ℕ} {r : MosaicRequest}
    (hr : (reqs c)[i]? = some r) (hj : r.isJump = true) (ha : r.address = e) : u.2[i]?.getD 0 = u'.2[i]?.getD 0 := by
  obtain ⟨s, val, val', W, W', R, R', T, T', K, K', hv⟩ := run_times S S' hC
  obtain ⟨H, g, -⟩ := S.run.run.base
  obtain ⟨H', g', -⟩ := S'.run.run.base
  obtain ⟨I, τ, i₁, hA, hd, h1, h2, h3⟩ := jump_used S T K g hr hj ha
  obtain ⟨I', τ', i₂, hA', hd', h1', h2', h3'⟩ := jump_used S' T' K' g' hr hj ha
  have e1 : τ = τ' := by
    have h4 := one_jump S S' h3
    obtain ⟨H₀, I₀, q1, -, q3⟩ := jump_time S' T' h1 (.inr rfl)
    have q4 : ∀ᶠ n in atTop, I₀ n = I' n := by
      filter_upwards [h4, q3, hd'] with n ⟨k, a1, a2⟩ a3 a4
      rw [a2] at a3; rw [a1] at a4
      exact (Option.some.inj a3).symm.trans (Option.some.inj a4)
    rw [← h2, hv _ h1]
    exact P1695.time_unique (P1374.at_tendsto g' S'.node q1) ((P1374.at_tendsto g' S'.node hA').congr' (q4.mono fun n hn => congrArg (fun k : ℕ => (k : ℝ) / F05.peelingTime (P' n)) hn.symm))
  subst e1
  have hs : ∀ᶠ n in atTop, designatedStep (x n) (P n) (reqs c) u e i = some (I n) := by
    filter_upwards [hu, hd] with n h1 h2 using (designated_congr h1 e i).symm.trans h2
  have hs' : ∀ᶠ n in atTop, designatedStep (x' n) (P' n) (reqs c) u' e i = some (I' n) := by
    filter_upwards [hu', hd'] with n h1 h2 using (designated_congr h1 e i).symm.trans h2
  exact le_antisymm (not_lt.1 (rank_not_lt (site_of S') (site_of S) hr hj ha hs' hs (P1374.at_tendsto g' S'.node hA') g hA))
    (not_lt.1 (rank_not_lt (site_of S) (site_of S') hr hj ha hs hs' (P1374.at_tendsto g S.node hA) g' hA'))

end CriticalFK.P593

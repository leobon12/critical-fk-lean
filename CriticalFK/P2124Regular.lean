import CriticalFK.P2124Place
import CriticalFK.P1693Rank
import CriticalFK.P1629Syntax

/-! P2124: the cut of a run is regular: the jumps of the limit paths of the sweeps have different sizes, infinitely many in each sweep. -/
noncomputable section
open Set Filter Topology
open scoped NNReal Classical
namespace CriticalFK.P2124
open I01 S08 P1153 P1192 P1159 P1693 P560 P594

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

/-- The words of a sweep have bounded length. -/
theorem word_length (h : Run c P x m t C) (hP : Tendsto P atTop atTop) {i a u v} (hi : requestAt c i = some (.sweep a u v)) :
    ∃ K : ℝ≥0, ∀ᶠ n in atTop, ((wordOf c (x n) (P n) (m n) (sweepRank (mosaicRequests c.key.requests) i)).length : ℝ≥0) * P163.clockMesh (P n) ≤ K := by
  have hel : Tendsto (fun n => (finiteScales c (x n) (P n) (m n)).2.1 (sweepRank (mosaicRequests c.key.requests) i)) atTop
      (𝓝 (C.1.2.1 (sweepRank (mosaicRequests c.key.requests) i))) := tendsto_pi_nhds.1 h.cut.fst_nhds.snd_nhds.fst_nhds _
  refine ⟨Real.toNNReal (C.1.2.1 (sweepRank (mosaicRequests c.key.requests) i) + 1), ?_⟩
  filter_upwards [hel.eventually_lt_const (lt_add_one _), hP.eventually_gt_atTop 1] with n h1 h2
  obtain ⟨q, d, z, q1, q2, -, -, -, q3, q4, -⟩ := entry_data (h.real n) hi
  have hlt : sweepRank (mosaicRequests c.key.requests) i < c.key.schema.sweeps := P1693.sweepRank_lt hi rfl
  have h3 : (finiteScales c (x n) (P n) (m n)).2.1 (sweepRank (mosaicRequests c.key.requests) i) =
      ((q.last - q.first : ℕ) : ℝ) / F05.peelingTime (P n) := by
    simp only [finiteScales, dite_eq_left hlt, chartCoordinates, mosaicCoordinates, q2, Option.map_some, Option.getD_some]
  have hc := P163.clock_pos h2
  have hm : (P163.clockMesh (P n) : ℝ) = 1 / F05.peelingTime (P n) := Real.coe_toNNReal _ (by positivity)
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [hm, q3, List.length_map, List.length_map, mul_one_div]
  refine le_trans ?_ ((h3 ▸ h1.le).trans (Real.le_coe_toNNReal _))
  gcongr

/-- The step of a jump of a sweep path, in the trace of the caller. -/
theorem jump_place (h : Run c P x m t C) {H} (g : P1374.Base (seqData P x t H) ()) {i n u z} (hr : requestAt c i = some (.sweep n u z)) {a : S12.Address} {v}
    (ha : t a = .inr v) (hf : ∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) a) {I : ℕ → ℕ} {τ θ : ℝ≥0}
    (h0 : G (C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i)) θ ≠ 0)
    (hσ : |G (path v) τ| = |G (C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i)) θ|) (hI : P1374.At (seqData P x t H) () a v I τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ∀ q, (finiteMosaicPieces (x j) (P j) c.key.requests (m j))[i]? = some q → ∀ k y,
      (wordOf c (x j) (P j) (m j) (sweepRank (mosaicRequests c.key.requests) i))[k]? = some y →
        |(y.2 : ℝ) / P j - G (C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i)) θ| ≤ ε → q.first + k = I j ∧ k < q.last - q.first := by
  set w := C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i)
  obtain ⟨ε, he, ho⟩ := only_step h.fine.good g ha (by intro h1; rw [h1, abs_zero] at hσ; exact h0 (abs_eq_zero.1 hσ.symm)) hI
  refine ⟨ε / 2, half_pos he, ?_⟩
  filter_upwards [ho, hf, change_size g a (half_pos he)] with j h1 h2 h3 q hq k y hy hk
  obtain ⟨q', d, z', q1, q2, -, -, -, q3, q4, -⟩ := entry_data (h.real j) hr
  obtain rfl := Option.some.inj (hq.symm.trans q1)
  have hlt : k < q.events.length := by
    have := (List.getElem?_eq_some_iff.1 hy).1
    rw [q3] at this; simpa using this
  obtain ⟨-, -, r3⟩ := sweep_parts hq hr
  rw [q3, List.getElem?_map, List.getElem?_map] at hy
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨e, h5, rfl⟩ := Option.map_eq_some_iff.1 hs
  rw [r3, List.getElem?_take] at h5
  split_ifs at h5 with h4
  rw [List.getElem?_drop, P1374.trace_same h2] at h5
  refine ⟨h1 _ e h5 ?_, h4⟩
  have h6 := h3 _ e h5
  rw [hσ]
  have h7 := abs_abs_sub_abs_le (((forgetStep e.step).2 : ℝ) / P j) (G w θ)
  have h8 := abs_sub_le ((stepSize e.step : ℝ) / P j) |((forgetStep e.step).2 : ℝ) / P j| |G w θ|
  linarith

/-- **The cut of a run is regular.** -/
theorem regular_of_run (h : Run c P x m t C) : Regular c C.1 := by
  obtain ⟨H, g, hF⟩ := h.base
  have hP : Tendsto P atTop atTop := h.seq.scale
  constructor
  · rintro k k' θ θ' ⟨i, n, u, z, hr, rfl⟩ ⟨i', n', u', z', hr', rfl⟩ h0 he
    have h0' : G (C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i')) θ' ≠ 0 := fun h1 => by
      rw [h1, abs_zero] at he; exact h0 (abs_eq_zero.1 he)
    obtain ⟨a, v, ha, hf⟩ := follow_at g h.real hr
    obtain ⟨a', v', ha', hf'⟩ := follow_at g h.real hr'
    obtain ⟨τ, t1, t2⟩ := jump_from g hr ha hf (word_tendsto h _) h0
    obtain ⟨τ', t1', t2'⟩ := jump_from g hr' ha' hf' (word_tendsto h _) h0'
    have hn : G (path v) τ ≠ 0 := by intro h1; rw [h1, abs_zero] at t2; exact h0 (abs_eq_zero.1 t2.symm)
    have hn' : G (path v') τ' ≠ 0 := by intro h1; rw [h1, abs_zero] at t2'; exact h0' (abs_eq_zero.1 t2'.symm)
    obtain ⟨I, k, hI, -, k2⟩ := kid_at h.fine.good h.seq g ha t1 hn
    obtain ⟨I', k', hI', -, k2'⟩ := kid_at h.fine.good h.seq g ha' t1' hn'
    have hc := child_apart h.fine.extra (k2.trans (t2.trans (he.trans (t2'.symm.trans k2'.symm))))
    obtain ⟨rfl, -⟩ := P1629.child_inj hc
    obtain rfl := Sum.inr.inj (ha.symm.trans ha')
    obtain ⟨ε, e1, e2⟩ := jump_place h g hr ha hf h0 t2 hI
    obtain ⟨ε', e1', e2'⟩ := jump_place h g hr' ha hf' h0' (t2.trans he) hI
    obtain ⟨K, hK⟩ := word_length h hP hr
    obtain ⟨K', hK'⟩ := word_length h hP hr'
    set w := C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i) with hw
    set w' := C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i') with hw'
    set K0 := max (max K K') (max θ θ') with hK0
    obtain ⟨η, n1, n2, n3, n4, n5⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ ε' ∧ η < |G w θ| ∧ η < |G w' θ'| := by
      have p1 : 0 < |G w θ| := abs_pos.2 h0
      have p2 : 0 < |G w' θ'| := abs_pos.2 h0'
      refine ⟨min (min ε ε') (min (|G w θ| / 2) (|G w' θ'| / 2)), by positivity, (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    have hθ : θ ≤ K0 + 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
    have hθ' : θ' ≤ K0 + 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
    have m1 := matching hP (word_tendsto h (sweepRank (mosaicRequests c.key.requests) i))
      (hK.mono fun j hj => hj.trans ((le_max_left K K').trans (le_max_left _ (max θ θ')))) n1
    have m2 := matching hP (word_tendsto h (sweepRank (mosaicRequests c.key.requests) i'))
      (hK'.mono fun j hj => hj.trans ((le_max_right K K').trans (le_max_left _ (max θ θ')))) n1
    obtain ⟨j, ⟨σ, s1, s2, s3, s4, -⟩, ⟨σ', s1', s2', s3', s4', -⟩, e2, e2', f1, f2⟩ := (m1.and (m2.and (e2.and (e2'.and (hf.and hf'))))).exists
    obtain ⟨b, b1, b2⟩ := s4 θ hθ n4
    obtain ⟨b', b1', b2'⟩ := s4' θ' hθ' n5
    have hb := s3 b _ (List.getElem?_eq_getElem b1)
    have hb' := s3' b' _ (List.getElem?_eq_getElem b1')
    rw [b2] at hb; rw [b2'] at hb'
    obtain ⟨q, d, zz, q1, q2, q3, -⟩ := entry_data (h.real j) hr
    obtain ⟨q', d', zz', q1', q2', q3', -⟩ := entry_data (h.real j) hr'
    obtain ⟨p1, p2⟩ := e2 q q1 b _ (List.getElem?_eq_getElem b1) (hb.trans n2)
    obtain ⟨p1', p2'⟩ := e2' q' q1' b' _ (List.getElem?_eq_getElem b1') (hb'.trans n3)
    by_cases hii : i = i'
    · subst hii
      obtain rfl := Option.some.inj (q1.symm.trans q1')
      refine ⟨rfl, ?_⟩
      have hbb : b = b' := by omega
      subst hbb
      -- the same matching for both jumps
      obtain ⟨b3, b4, b5⟩ := s4 θ' hθ' n5
      have hb3 := s3 b3 _ (List.getElem?_eq_getElem b4)
      rw [b5] at hb3
      obtain ⟨p3, -⟩ := e2' q q1 b3 _ (List.getElem?_eq_getElem b4) (hb3.trans n3)
      have : b3 = b := by omega
      rw [← b2, ← b5, this]
    · exfalso
      have hsep : ∀ {A : Type} (R : A → A → Prop) (l : List A), l.Pairwise R → ∀ {i j : ℕ} {a b}, l[i]? = some a → l[j]? = some b → i < j → R a b := by
        intro A R l hl i j a b ha hb hij
        obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 ha
        obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hb
        exact List.pairwise_iff_getElem.1 hl i j h1 h2 hij
      have hadm := (h.real j).1
      have hname : n = n' := by
        have h3 := hadm.2.2.2.2.2.2.2.2.2 _ (List.mem_of_getElem? hr) _ (List.mem_of_getElem? hr') n.length le_rfl n'.length le_rfl
        obtain ⟨r1, -⟩ := sweep_parts q1 hr
        obtain ⟨d, hd⟩ : ∃ d, mosaicCaller (x j) n = some d := ⟨d, by rw [r1] at q3; exact q3⟩
        have h4 := h3 d d (by simpa [MosaicRequest.address] using hd) (by
          have : mosaicCaller (x j) n' = some d := f2.trans (f1.symm.trans hd)
          simpa [MosaicRequest.address] using this) rfl
        simpa [MosaicRequest.address] using h4
      subst hname
      obtain ⟨r1, -⟩ := sweep_parts q1 hr
      obtain ⟨r1', -⟩ := sweep_parts q1' hr'
      have key : q.last ≤ q'.first ∨ q'.last ≤ q.first := by
        rcases Nat.lt_or_gt_of_ne hii with h5 | h5
        · have := hsep _ _ hadm.2.2.1 q1 q1' h5
          unfold MosaicPiece.Separate at this
          rw [r1, r1'] at this
          rcases this rfl with h6 | h6 | ⟨h6, -⟩
          · exact Or.inl h6
          · exact Or.inr h6
          · cases h6
        · have := hsep _ _ hadm.2.2.1 q1' q1 h5
          unfold MosaicPiece.Separate at this
          rw [r1, r1'] at this
          rcases this rfl with h6 | h6 | ⟨h6, -⟩
          · exact Or.inr h6
          · exact Or.inl h6
          · cases h6
      omega
  · rintro k ⟨i, n, y, z, hr, rfl⟩
    obtain ⟨a, v, ha, hf⟩ := follow_at g h.real hr
    obtain ⟨δ, hδ, hl⟩ := h.long
    have hinf := own_infinite h.fine.good (h.fine.nice a) h.seq g h.real hr ha hf (word_tendsto h _) hδ
      (hl.mono fun j hj => hj.1 _ (sweepRank_lt hr rfl))
    have hinj : InjOn (fun l => perimOf (t l)) (Own t (C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i))) := by
      rintro _ ⟨⟨a, k, rfl⟩, -⟩ _ ⟨⟨a', k', rfl⟩, -⟩ he
      exact child_apart h.fine.extra he
    refine Set.Infinite.of_image (fun θ => |G (C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i)) θ|) ((hinf.image hinj).mono ?_)
    rintro _ ⟨l, ⟨hl, θ, hθ⟩, rfl⟩
    exact ⟨θ, abs_pos.1 (hθ ▸ per_pos h.fine.good l), hθ⟩

end CriticalFK.P2124

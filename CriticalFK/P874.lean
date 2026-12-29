import CriticalFK.P874Repair
import CriticalFK.P874Full
import CriticalFK.P874Reserve
import CriticalFK.P874Names
import CriticalFK.P659ReadCode

/-! P874: `P537.Gap3` is proved from the extraction contract and one clause of it
in a sharper form, `PrimaryRequestsBoth` (`P874Repair`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P874
open I01

theorem window_ae (P : ℝ) : ∀ᵐ x ∂pairLaw P, 0 < palmBlue x ∧
    S03.centralWindow (palmBlue x) (palmRed x) := by
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (P659.palmWeight_measurable P)).mpr
  exact Filter.Eventually.of_forall fun x hx => (P659.weight_support hx).2

theorem mark_support (l : List ℕ) :
    MeasurableSet {m : MosaicMarks | m.2 = l} ∧
      S12.positiveChartSupport mosaicMarkLaw {m : MosaicMarks | m.2 = l} := by
  have h0 : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have h1 : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  have he : {m : MosaicMarks | m.2 = l} = univ ×ˢ {l} := by ext m; simp
  have hm : mosaicMarkLaw {m : MosaicMarks | m.2 = l} = 1 := by
    rw [he, mosaicMarkLaw, Measure.prod_prod, measure_univ, Measure.count_singleton, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [he]; exact MeasurableSet.univ.prod (measurableSet_singleton l)
  · rw [hm]; exact one_pos
  · rw [hm]; exact ENNReal.one_lt_top

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- Requests for all steps of one limit address, valid from some size on, with the
names of all callers on the way. -/
theorem exists_route
    (hclosed : S12.PrefixClosed (p.limit ω).tree)
    (hreq : ∀ (a : S12.Address) (i : ℕ), a ++ [i] ≠ [0] →
      (∃ v, (p.limit ω).tree (a ++ [i]) = .inr v) →
      ∃ (face : Bool) (ε ε' : ℚ) (rank rank' : ℕ), 0 < ε ∧ 0 < ε' ∧ ∀ᶠ j in atTop,
        ∃ s e c, requestJump (p.finite j ω) a (p.scale j) ε face rank = some (s, e) ∧
          requestJump (p.finite j ω) a (palmBlue (p.finite j ω)) ε' face rank' = some (s, e) ∧
          0 < s ∧ finiteCaller (p.finite j ω) a = some c ∧
          finiteCaller (p.finite j ω) (a ++ [i]) =
            some (detachedCaller (p.finite j ω).2.1 c e)) :
    ∀ (r : List ℕ) (b b' : S12.Address), (b = [] → r.head? ≠ some 0) →
      (∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) b = some c ∧
        mosaicCaller (p.finite j ω) b' = some c) →
      (∃ v, (p.limit ω).tree (b ++ r) = .inr v) →
      (∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) (b ++ r) = some c →
        0 < c.disk.filling.1) →
      ∃ L : List Lvl, (b' = [] → (L.map (·.1)).head? ≠ some 0) ∧
        (∀ᶠ j in atTop, Route (p.finite j ω) (p.scale j) b' L) ∧
        ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) (b ++ r) = some c ∧
          mosaicCaller (p.finite j ω) (b' ++ L.map (·.1)) = some c
  | [], b, b', _, hn, _, hpos => by
      rw [List.append_nil] at hpos ⊢
      refine ⟨[], by simp, ?_, by simpa using hn⟩
      filter_upwards [hn, hpos] with j ⟨c, h1, h2⟩ h3
      exact ⟨c, h2, h3 c h1⟩
  | i :: r, b, b', hb, hn, h, hpos => by
    have e0 : b ++ i :: r = (b ++ [i]) ++ r := by simp
    have h' : ∃ v, (p.limit ω).tree ((b ++ [i]) ++ r) = .inr v := by rwa [← e0]
    have hpre : ∀ s : List ℕ, (∃ v, (p.limit ω).tree ((b ++ [i]) ++ s) = .inr v) →
        ∃ v, (p.limit ω).tree (b ++ [i]) = .inr v := by
      intro s
      induction s using List.reverseRecOn with
      | nil => simp
      | append_singleton s k ih =>
        intro hs
        exact ih (hclosed _ k (by simpa using hs))
    have hne : b ++ [i] ≠ [0] := by
      intro he
      cases b with
      | nil =>
        have : i = 0 := by simpa using he
        exact hb rfl (by simp [this])
      | cons k b => simp at he
    obtain ⟨f, ε, ε', k, k', hε, hε', hj⟩ := hreq b i hne (hpre r h')
    obtain ⟨l, hl⟩ : ∃ l, l = letter b' f ε' k' := ⟨_, rfl⟩
    have hstep : ∀ᶠ j in atTop, ∃ s e c,
        mosaicJump (p.finite j ω) b' (p.scale j) ε f k = some (s, e) ∧ 0 < s ∧
        mosaicCaller (p.finite j ω) b' = some c ∧
        finiteCaller (p.finite j ω) (b ++ [i]) = some (detachedCaller (p.finite j ω).2.1 c e) ∧
        mosaicCaller (p.finite j ω) (b' ++ [l]) =
          some (detachedCaller (p.finite j ω).2.1 c e) := by
      filter_upwards [hj, hn] with j ⟨s, e, c, h1, h2, h3, h4, h5⟩ ⟨c', h6, h7⟩
      obtain rfl : c = c' := Option.some.inj (h4.symm.trans h6)
      refine ⟨s, e, c, (jump_name h4 h7 _ _ _ _).trans h1, h3, h7, h5, ?_⟩
      rw [mosaicCaller_letter l f ε' k' hl, h7]
      exact descend_one h4 hε' h2 rfl
    obtain ⟨L, -, hR, hN⟩ := exists_route hclosed hreq r (b ++ [i]) (b' ++ [l]) (by simp)
      (hstep.mono fun j ⟨s, e, c, _, _, _, h5, h6⟩ => ⟨_, h5, h6⟩) h' (by rwa [← e0])
    refine ⟨(l,f,ε,k) :: L, ?_, ?_, ?_⟩
    · rintro rfl
      simp [hl, letter]
    · filter_upwards [hstep, hR] with j ⟨s, e, c, h1, h2, h3, _, h6⟩ h7
      exact ⟨hε, ⟨s, e, c, h1, h2, h3, h6⟩, h7⟩
    · rw [e0]
      simpa using hN

theorem red_pos {k l : ℕ} (hk : 1 < k) (h : S03.centralWindow k l) : 0 < l := by
  by_contra hl
  obtain rfl : l = 0 := by omega
  have h1 : (1:ℝ) < k := by exact_mod_cast hk
  have h2 : (k:ℝ) ^ (3/4 : ℝ) < (k:ℝ) ^ (1:ℝ) := Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
  unfold S03.centralWindow at h
  rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_pos (by linarith)] at h
  rw [Real.rpow_one] at h2
  linarith

/-- `P537.Gap3`, when the clause on requests speaks about both units. -/
theorem Gap3_repaired_of : Gap3_repaired := by
  intro Ω _ p hp hreq
  obtain ⟨⟨hscale, hlaw, hD, -, -, -, hcell, hlab, -, hfill, -, -⟩, -⟩ := hp
  have hwin : ∀ᵐ ω ∂p.law, ∀ j, 0 < palmBlue (p.finite j ω) ∧
      S03.centralWindow (palmBlue (p.finite j ω)) (palmRed (p.finite j ω)) := by
    rw [ae_all_iff]
    intro j
    have h1 := window_ae (p.scale j)
    rw [← (hlaw j).2.2] at h1
    exact ae_of_ae_map (hlaw j).2.1.aemeasurable h1
  filter_upwards [hfill, hreq, hcell, hlab, hwin, hD.2.2.1, hD.2.2.2.2.1]
    with ω hfill hreq hcell hlab hwin hroot hD
  intro U hU hne
  obtain ⟨a, ⟨v, hv⟩, hsub, hper, har, hfin⟩ := hfill U hU hne
  have hclosed : S12.PrefixClosed (p.limit ω).tree := hD.1
  have hnode : ∀ a, (∃ v, (p.limit ω).tree a = .inr v) →
      ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c :=
    fun a ⟨v, hv⟩ => (node_limit hv (hlab a).2.2.2).2
  -- positive perimeter of a limit address is seen at finite sizes
  have hlen : ∀ a v, (p.limit ω).tree a = .inr v → 0 < (p.limit ω).perimeter a →
      ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) a = some c → 1 < c.disk.filling.1 := by
    intro a v hv hpa
    have h1 := length_limit (F := fun j => ((finiteCaller (p.finite j ω) a).elim 0
      fun c => (c.disk.filling.1 : ℝ)) / p.scale j) hscale hv (hlab a).2.2.2
      (Filter.Eventually.of_forall fun j c hc => by simp only [hc]; rfl)
    filter_upwards [h1.eventually_const_lt (half_lt_self hpa), hscale.eventually_gt_atTop 0,
      hscale.eventually_ge_atTop (2 / (p.limit ω).perimeter a)] with j h2 h3 h4 c hc
    simp only [hc, Option.elim_some] at h2
    rw [lt_div_iff₀ h3] at h2
    rw [div_le_iff₀ hpa] at h4
    have h5 : (1:ℝ) < c.disk.filling.1 := by linarith
    exact_mod_cast h5
  obtain ⟨⟨root, hrt⟩, hrp, -⟩ := hroot
  have hperim : ∀ᶠ j in atTop, 0 < palmBlue (p.finite j ω) ∧ 0 < palmRed (p.finite j ω) := by
    filter_upwards [hlen [] root hrt hrp, hnode [] ⟨root, hrt⟩] with j h1 ⟨c, hc⟩
    obtain ⟨pair, hp, h0, -⟩ := roots (x := p.finite j ω) ⟨[], c, by rw [root_names.1]; exact hc⟩
    have h2 := h1 _ (root_names.1.symm.trans h0)
    change 1 < pair.1.filling.1 at h2
    rw [(central_split _ hp).2.1] at h2
    exact ⟨(hwin j).1, red_pos h2 (hwin j).2⟩
  -- the side of the central loop
  obtain ⟨b₀, b₁, r, hb, rfl, hr⟩ : ∃ b₀ b₁ r, ((b₀ = [] ∧ b₁ = [0]) ∨ (b₀ = [0] ∧ b₁ = [])) ∧
      a = b₀ ++ r ∧ (b₀ = [] → r.head? ≠ some 0) := by
    rcases a with _ | ⟨i, r⟩
    · exact ⟨[], [0], [], Or.inl ⟨rfl, rfl⟩, rfl, by simp⟩
    · by_cases hi : i = 0
      · subst hi; exact ⟨[0], [], r, Or.inr ⟨rfl, rfl⟩, rfl, by simp⟩
      · exact ⟨[], [0], i :: r, Or.inl ⟨rfl, rfl⟩, rfl, by simp [hi]⟩
  have hstart : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) b₀ = some c ∧
      mosaicCaller (p.finite j ω) b₀ = some c := by
    filter_upwards [hnode [] ⟨root, hrt⟩] with j ⟨c, hc⟩
    obtain ⟨pair, -, h0, h1⟩ := roots (x := p.finite j ω) ⟨[], c, by rw [root_names.1]; exact hc⟩
    rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨_, root_names.1.symm.trans h0, h0⟩
    · exact ⟨_, root_names.2.symm.trans h1, h1⟩
  obtain ⟨L, hL, hR, hN⟩ := exists_route hclosed hreq r b₀ b₀ hr hstart ⟨v, hv⟩
    ((hlen _ v hv hper).mono fun j h c hc => zero_lt_one.trans (h c hc))
  have hsep : ∀ c, b₀ <+: c → c <+: b₀ ++ L.map (·.1) → c ≠ b₁ := by
    rintro c h1 h2 rfl
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨t, ht⟩ := h2
      refine hL rfl ?_
      rw [List.nil_append] at ht
      rw [← ht]; rfl
    · simpa using h1.length_le
  let h : ℕ := Encodable.encode (fullReq b₀ b₁ L)
  have hh : mosaicRequests h = fullReq b₀ b₁ L := by simp [mosaicRequests, h]
  have hidx : (mosaicRequests h)[3 * L.length + 1]? =
      some (.terminal (b₀ ++ L.map (·.1)) .start) := by
    have h1 := route_last L 1 b₀
    rw [hh, fullReq, List.getElem?_cons_succ,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1, h1]
  obtain ⟨hA, hpos⟩ := mark_support (fullMarks L)
  refine ⟨h, _, hA, hpos, fun m hm => ⟨?_, ?_⟩⟩
  · filter_upwards [hR, hscale.eventually_gt_atTop 1, hperim] with j hj h1 h2
    exact admissible h1 h2.1 h2.2 hb hsep hj hh hm
  · refine reserve_of (i := 3 * L.length + 1) (a' := b₀ ++ L.map (·.1)) hU hsub hscale hv
      hper har hfin ?_ hN ?_ ?_ (hcell.1 _) hcell.2 (hlab _).2.2.2
    · simp [retainedTerminal, hidx]
    · refine Filter.Eventually.of_forall fun j => ?_
      rw [pieces_get, hidx, Option.map_some, read_start]
    · filter_upwards [hR, hperim] with j hj h2
      exact route_good L b₀ hj (roots_good h2.1 (hb.imp (·.1) (·.1)))

/-- When the contract contains the clause in both units, the old text is proved. -/
theorem Gap3_of_contract
    (h1 : ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
      IsMarkedPrimaryExtraction p → PrimaryRequestsBoth p) : P537.Gap3 :=
  fun Ω _ p hp => Gap3_repaired_of Ω p hp (h1 Ω p hp)

/-- The clause in both units stands in the contract. -/
theorem requests_of {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsMarkedPrimaryExtraction p) : PrimaryRequestsBoth p := by
  filter_upwards [hp.1.2.2.2.2.2.2.2.2.2.2.1] with ω h a i hai hv
  obtain ⟨f, ε, ε', r, r', t, η, h1, h2, -, -, h3⟩ := h a i hai hv
  refine ⟨f, ε, ε', r, r', h1, h2, h3.mono ?_⟩
  rintro j ⟨-, s, e, c, k1, k2, k3, -, k4, k5⟩
  exact ⟨s, e, c, k1, k2, k3, k4, k5⟩

theorem Gap3_of : P537.Gap3 := Gap3_of_contract fun _ _ _ hp => requests_of hp

end CriticalFK.P874

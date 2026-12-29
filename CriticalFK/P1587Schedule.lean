import CriticalFK.P1587Route
import CriticalFK.P598Tree

/-! P1587: at almost every sample every positive caller of positive perimeter, except for the two roots, is the terminal
of a schedule with one fixed list of ranks. The proof is that of `P874.Gap3_repaired_of` for a given address. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1587
open I01 P874

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- `P874.exists_route` with the number of levels. -/
theorem route_levels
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
      ∃ L : List Lvl, L.length = r.length ∧ (b' = [] → (L.map (·.1)).head? ≠ some 0) ∧
        (∀ᶠ j in atTop, Route (p.finite j ω) (p.scale j) b' L) ∧
        (∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) (b ++ r) = some c ∧
          mosaicCaller (p.finite j ω) (b' ++ L.map (·.1)) = some c) ∧
        ∀ k, ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) (b ++ r.take k) = some c ∧
          mosaicCaller (p.finite j ω) (b' ++ (L.map (·.1)).take k) = some c
  | [], b, b', _, hn, _, hpos => by
      rw [List.append_nil] at hpos ⊢
      refine ⟨[], rfl, by simp, ?_, by simpa using hn, fun k => by simpa using hn⟩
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
    obtain ⟨L, hlen, -, hR, hN, hT⟩ := route_levels hclosed hreq r (b ++ [i]) (b' ++ [l]) (by simp)
      (hstep.mono fun j ⟨s, e, c, _, _, _, h5, h6⟩ => ⟨_, h5, h6⟩) h' (by rwa [← e0])
    refine ⟨(l,f,ε,k) :: L, by simp [hlen], ?_, ?_, ?_, ?_⟩
    · rintro rfl
      simp [hl, letter]
    · filter_upwards [hstep, hR] with j ⟨s, e, c, h1, h2, h3, _, h6⟩ h7
      exact ⟨hε, ⟨s, e, c, h1, h2, h3, h6⟩, h7⟩
    · rw [e0]
      simpa using hN
    · intro n
      cases n with
      | zero => simpa using hn
      | succ n => simpa using hT n

/-- The chronological name n is the primary caller a from some size on. -/
def Follow (p : PrimaryData Ω) (ω : Ω) (n a : S12.Address) : Prop :=
  ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c ∧ mosaicCaller (p.finite j ω) n = some c

/-- **The schedule of a positive caller.** -/
theorem sched_exists (hp' : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, ∀ a, a ≠ [] → a ≠ [0] →
    ∀ v, (p.limit ω).tree a = .inr v → v.2.1 = true → 0 < (p.limit ω).perimeter a →
      ∃ (h i : ℕ) (n n' : S12.Address) (i₀ : ℕ) (l : List ℕ), Sched (mosaicRequests h) i n n' i₀ ∧
        (∀ m : MosaicMarks, m.2 = l → eventuallyAdmissible p ω h m) ∧ Follow p ω n a ∧ Follow p ω n' a.dropLast := by
  obtain ⟨⟨hscale, hlaw, hD, -, -, -, hcell, hlab, -, hfill, -, -⟩, -⟩ := id hp'
  have hwin : ∀ᵐ ω ∂p.law, ∀ j, 0 < palmBlue (p.finite j ω) ∧
      S03.centralWindow (palmBlue (p.finite j ω)) (palmRed (p.finite j ω)) := by
    rw [ae_all_iff]
    intro j
    have h1 := window_ae (p.scale j)
    rw [← (hlaw j).2.2] at h1
    exact ae_of_ae_map (hlaw j).2.1.aemeasurable h1
  filter_upwards [requests_of hp', hlab, hwin, hD.2.2.1, hD.2.2.2.2.1]
    with ω hreq hlab hwin hroot hD
  intro a ha0 ha1 v hv hpos hper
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
  obtain ⟨L, hlen', hL, hR, hN, hT⟩ := route_levels hclosed hreq r b₀ b₀ hr hstart ⟨v, hv⟩
    ((hlen _ v hv hper).mono fun j h c hc => zero_lt_one.trans (h c hc))
  have hsep : ∀ c, b₀ <+: c → c <+: b₀ ++ L.map (·.1) → c ≠ b₁ := by
    rintro c h1 h2 rfl
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨t, ht⟩ := h2
      refine hL rfl ?_
      rw [List.nil_append] at ht
      rw [← ht]; rfl
    · simpa using h1.length_le
  have hsign : ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) (b₀ ++ r) = some c → c.positive = true := by
    obtain ⟨h1,-⟩ := node_limit hv (hlab _).2.2.2
    have hc : Continuous (fun v : S12.PrimaryNode => v.2.1) := by fun_prop
    have h2 := ((hc.tendsto _).comp h1).eventually ((isOpen_discrete ({true} : Set Bool)).mem_nhds hpos)
    filter_upwards [h2] with j h3 c hc'
    simp only [Function.comp_apply, finitePrimary, hc'] at h3
    exact h3
  have hr0 : r ≠ [] := by
    rintro rfl
    rcases hb with ⟨rfl,-⟩ | ⟨rfl,-⟩
    · exact ha0 rfl
    · exact ha1 rfl
  obtain ⟨L', ⟨l,f,ε,k⟩, rfl⟩ : ∃ L' v, L = L' ++ [v] := by
    rcases List.eq_nil_or_concat' L with h | h
    · exact (hr0 (List.length_eq_zero_iff.1 (by rw [← hlen', h]; rfl))).elim
    · exact h
  have hf : f = true := by
    obtain ⟨j,h1,⟨c,h2,h3⟩,h4⟩ := (hR.and (hN.and hsign)).exists
    obtain ⟨s,e,c',h5,h6⟩ := route_last_step l f ε k L' b₀ h1
    obtain rfl := Option.some.inj (h3.symm.trans h6)
    by_contra hf
    rw [Bool.not_eq_true] at hf
    subst hf
    have := (bridge_negative (c := c') h5).symm.trans (h4 _ h2)
    cases this
  subst hf
  have hh : mosaicRequests (Encodable.encode (fullReq b₀ b₁ (L' ++ [(l,true,ε,k)]))) =
      fullReq b₀ b₁ (L' ++ [(l,true,ε,k)]) := by simp [mosaicRequests]
  have hM : Follow p ω (b₀ ++ L'.map (·.1)) (b₀ ++ r).dropLast := by
    have h1 := hT L'.length
    have h2 : r.take L'.length = r.dropLast := by
      rw [List.dropLast_eq_take, ← hlen']; simp
    have h3 : ((L' ++ [(l,true,ε,k)]).map (·.1)).take L'.length = L'.map (·.1) := by simp
    rw [h2, h3] at h1
    rw [List.dropLast_append_of_ne_nil hr0]
    exact h1
  refine ⟨_,_,_,_,_,fullMarks (L' ++ [(l,true,ε,k)]),hh ▸ full_sched hL,fun m hm => ?_,hN,hM⟩
  filter_upwards [hR, hscale.eventually_gt_atTop 1, hperim] with j hj h1 h2
  exact admissible h1 h2.1 h2.2 hb hsep hj hh hm

end CriticalFK.P1587
#print axioms CriticalFK.P1587.sched_exists

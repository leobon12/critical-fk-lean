import CriticalFK.P1688Settle
import CriticalFK.P1688Null
import CriticalFK.P1688Pairs

/-! P1688: outside the null sets of `quiet`, every mark is far from the places which it has to avoid (`far_ev`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1688
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647 P1648

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {b : S12.Address} {h : ℕ}

/-- `y` converges in the unit of the scale. -/
def Lim (p : PrimaryData Ω) (y : ℕ → ℤ) : Prop := ∃ c : ℝ, Tendsto (fun j => (y j : ℝ) / p.scale j) atTop (𝓝 c)

theorem Lim.add {y y' : ℕ → ℤ} (h : Lim p y) (h' : Lim p y') : Lim p fun j => y j + y' j := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨c + c', (h.add h').congr fun j => by push_cast; ring⟩

theorem Lim.sub {y y' : ℕ → ℤ} (h : Lim p y) (h' : Lim p y') : Lim p fun j => y j - y' j := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨c - c', (h.sub h').congr fun j => by push_cast; ring⟩

theorem lim_of_tame (hs : Tendsto p.scale atTop atTop) {y : ℕ → ℤ} (h : Tame p.scale y) : Lim p y := by
  rcases h with ⟨q, h⟩ | ⟨c, -, h⟩
  · refine ⟨0, ((tendsto_const_nhds (x := (q : ℝ))).div_atTop hs).congr' (h.mono fun j hj => ?_)⟩
    dsimp only; rw [hj]
  · exact ⟨c, h⟩

/-- **The marks of a birth converge** (as `P1311.birth_limit`, for both kinds of extraction). -/
theorem mark_limit (g : P1513.Ready p ω m) (ht : ∀ a i, ∃ t, Tendsto (fun j => finitePrimaryTarget (p.finite j ω) a i) atTop (𝓝 t)) (i : ℕ)
    (h : ∀ᶠ j in atTop, ∃ D e, mosaicCaller (p.finite j ω) b = some (freshCaller (p.finite j ω).2.1 D e)) :
    Lim p fun j => birthMarkValue (p.finite j ω) (b, i) := by
  have hh : Here p ω b := h.mono fun j ⟨D, e, h⟩ => ⟨_, h⟩
  obtain ⟨a, v, hv, hf⟩ := P1374.follow g.base b hh
  obtain ⟨l, -, hl⟩ := rim_limit g hh
  let u : ℕ → ℝ := fun j => match i with
    | 0 => finitePrimarySource (p.finite j ω) a
    | k + 1 => finitePrimaryTarget (p.finite j ω) a k
  obtain ⟨σ, hσ⟩ : ∃ σ, Tendsto u atTop (𝓝 σ) := by
    rcases i with - | k
    · exact ⟨_, g.conv.source a⟩
    · exact ht a k
  have hr : ∀ᶠ j in atTop, u j ∈ Ico (0:ℝ) 1 := Eventually.of_forall fun j => by
    rcases i with - | k
    · exact Ioo_subset_Ico_self (g.seeds j _)
    · exact Ioo_subset_Ico_self (g.seeds j _)
  have key : ∀ᶠ j in atTop, birthMarkValue (p.finite j ω) (b, i) =
      (P1311.spot (((finiteCaller (p.finite j ω) a).map fun c => c.disk.filling.1).getD 0) (u j) : ℕ) := by
    filter_upwards [h, hf] with j ⟨D, e, h1⟩ h2
    have h3 : finiteCaller (p.finite j ω) a = some (freshCaller (p.finite j ω).2.1 D e) := h2 ▸ h1
    rw [P1311.fresh_value h1 (P656.boundary_nodup D (P505.finiteCaller_injective _ a h3)) i]
    rcases i with - | k <;> simp [u, h3, finitePrimarySource, finitePrimaryTarget, freshCaller]
  have hl' : Tendsto (fun j => ((((finiteCaller (p.finite j ω) a).map fun c => c.disk.filling.1).getD 0 : ℕ) : ℝ) /
      p.scale j) atTop (𝓝 l) := by
    refine hl.congr' ?_
    filter_upwards [h, hf] with j ⟨D, e, h1⟩ h2
    have h3 : finiteCaller (p.finite j ω) a = some (freshCaller (p.finite j ω).2.1 D e) := h2 ▸ h1
    rw [rimLen_eq h1, h3]
    simp
  refine ⟨_, (P1311.spot_limit g.base.scale hl' hσ hr).congr' ?_⟩
  filter_upwards [key] with j hj
  rw [hj, Int.cast_natCast]

/-- The target seeds converge. -/
theorem targets_ae (hp : P1630.Extr p) : ∀ᵐ ω ∂p.law, ∀ a i, ∃ t, Tendsto (fun j => finitePrimaryTarget (p.finite j ω) a i) atTop (𝓝 t) := by
  have h : PrimaryLabels p := by
    rcases hp with hp | ⟨n, hp, -⟩
    · exact hp.1.2.2.2.2.2.2.2.1
    · exact hp.2.2.2.2.2.2.2.2.1
  filter_upwards [h] with ω h a i
  exact ⟨_, (h a).2.1 i⟩

/-- All obstacles of one mark as finitely many converging sequences. -/
theorem places {R : ℕ → ℤ} (hR : Lim p R) (hRe : ∀ᶠ j in atTop, R j = (rimOf (p.finite j ω) b).length)
    (hM : ∀ i, Lim p fun j => birthMarkValue (p.finite j ω) (b, i)) {Y : List (ℕ → ℤ)}
    (hY : ∀ y ∈ Y, Lim p y ∧ ∀ᶠ j in atTop, ∃ k ∈ breaks (pcs p ω h m j) h b, (k : ℤ) = y j)
    (hc : ∀ᶠ j in atTop, ∀ k ∈ breaks (pcs p ω h m j) h b, ∃ y ∈ Y, y j = k) (I : Finset ℕ) (i : ℕ) :
    ∃ O : List (ℕ → ℤ), (∀ o ∈ O, Lim p o ∧ ∀ᶠ j in atTop, o j ∈ obst (pcs p ω h m j) h b I i) ∧
      ∀ᶠ j in atTop, ∀ e ∈ obst (pcs p ω h m j) h b I i, ∃ o ∈ O, o j = e := by
  cases i with
  | zero =>
    refine ⟨Y, fun y hy => ⟨(hY y hy).1, (hY y hy).2.mono fun j ⟨k, h1, h2⟩ => Finset.mem_image.2 ⟨k, h1, h2⟩⟩, hc.mono fun j h1 e he => ?_⟩
    obtain ⟨k, h2, rfl⟩ := Finset.mem_image.1 he
    exact h1 k h2
  | succ i =>
    let M : ℕ → ℕ → ℤ := fun i j => birthMarkValue (p.finite j ω) (b, i)
    have h0 : Lim p fun _ => (0 : ℤ) := ⟨0, by simp⟩
    refine ⟨Y.map (fun y j => y j - M 0 j) ++ (Y.map (fun y j => y j - M 0 j + R j) ++ ((fun _ => 0) :: R :: (I.erase i).toList.map fun i' => M (i'+1))),
      fun o ho => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, List.mem_cons, Finset.mem_toList] at ho
      rcases ho with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | rfl | rfl | ⟨i', hi, rfl⟩
      · refine ⟨(hY y hy).1.sub (hM 0), (hY y hy).2.mono fun j ⟨k, h1, h2⟩ => ?_⟩
        simp only [obst, Finset.mem_union, Finset.mem_image]
        exact .inl (.inl (.inl ⟨k, h1, by rw [h2]⟩))
      · refine ⟨((hY y hy).1.sub (hM 0)).add hR, ((hY y hy).2.and hRe).mono fun j ⟨⟨k, h1, h2⟩, h3⟩ => ?_⟩
        simp only [obst, Finset.mem_union, Finset.mem_image]
        exact .inl (.inl (.inr ⟨k, h1, by rw [h2, h3]⟩))
      · exact ⟨h0, .of_forall fun j => by simp [obst]⟩
      · exact ⟨hR, hRe.mono fun j h1 => by simp [obst, h1]⟩
      · refine ⟨hM _, .of_forall fun j => ?_⟩
        simp only [obst, Finset.mem_union, Finset.mem_image]
        exact .inr ⟨i', hi, rfl⟩
    · filter_upwards [hc, hRe] with j h1 h2 e he
      simp only [obst, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at he
      simp only [List.mem_append, List.mem_map, List.mem_cons, Finset.mem_toList]
      rcases he with ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl | rfl) | ⟨i', hi, rfl⟩
      · obtain ⟨y, hy, e⟩ := h1 k hk
        exact ⟨_, .inl ⟨y, hy, rfl⟩, by simp only [e]; rfl⟩
      · obtain ⟨y, hy, e⟩ := h1 k hk
        exact ⟨_, .inr (.inl ⟨y, hy, rfl⟩), by simp only [e, h2]; rfl⟩
      · exact ⟨_, .inr (.inr (.inl rfl)), rfl⟩
      · exact ⟨_, .inr (.inr (.inr (.inl rfl))), h2⟩
      · exact ⟨_, .inr (.inr (.inr (.inr ⟨i', hi, rfl⟩))), rfl⟩

/-- **Every mark is far from its obstacles.** -/
theorem far_ev (E : Env p ω h m) (ht : ∀ a i, ∃ t, Tendsto (fun j => finitePrimaryTarget (p.finite j ω) a i) atTop (𝓝 t))
    (B : ∀ᶠ j in atTop, Born (p.finite j ω) (mosaicRequests h) b)
    (Q : ∀ (b : S12.Address) (I : Finset ℕ) (i N k : ℕ), (ω, m) ∉ Stays p h b I i N (1 / ((k:ℝ) + 1))) (I : Finset ℕ) (K i : ℕ) :
    ∀ᶠ j in atTop, Far (pcs p ω h m j) h b I K i := by
  have hs : Tendsto p.scale atTop atTop := E.set.ready.base.scale
  have hF : Fed h b := B.exists.choose_spec.eater
  have hh : Here p ω b := (trace_pos E (named_of_occurs hF.occurs)).mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
  have hRe : ∀ᶠ j in atTop, (rimLen (p.finite j ω) b : ℤ) = (rimOf (p.finite j ω) b).length := hh.mono fun j ⟨c, h1⟩ => by
    rw [rimLen_eq h1, ← P656.boundary_length, rim_same, rimB_eq h1]
  obtain ⟨l, hl, hlim⟩ := rim_limit E.set.ready hh
  have hM : ∀ i, Lim p fun j => birthMarkValue (p.finite j ω) (b, i) := fun i => by
    exact mark_limit E.set.ready ht i (B.mono fun j hj => by obtain ⟨c, h1, ⟨D, pos, h2⟩, -⟩ := hj.birth; exact ⟨D, pos, by rw [h1, h2]⟩)
  obtain ⟨Y, hY, hc⟩ := breaks_list E hF
  obtain ⟨O, hO, hcov⟩ := places (R := fun j => (rimLen (p.finite j ω) b : ℤ)) ⟨l, by simpa using hlim⟩ hRe hM
    (fun y hy => ⟨lim_of_tame hs (E.set.tame b y (hY y hy).1), (hY y hy).2⟩) hc I i
  obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt hl
  have card : ∀ᶠ j in atTop, (obst (pcs p ω h m j) h b I i).card ≤ O.length := hcov.mono fun j h1 => by
    refine (Finset.card_le_card (t := (O.map fun o => o j).toFinset) fun e he => ?_).trans ((List.toFinset_card_le _).trans (by simp))
    obtain ⟨o, ho, e1⟩ := h1 e he
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨o, ho, e1⟩)
  have each : ∀ᶠ j in atTop, ∀ o ∈ O.toFinset, (K : ℤ) < |o j - birthMarkValue (p.finite j ω) (b, i)| := by
    refine (Finset.eventually_all _).2 fun o ho => ?_
    obtain ⟨h1, h2⟩ := hO o (List.mem_toFinset.1 ho)
    obtain ⟨c, h3⟩ := h1.sub (hM i)
    have h4 := h3.abs
    by_cases h5 : c = 0
    · refine absurd (fun k => ?_ : (ω, m) ∈ Stays p h b I i O.length (1 / ((k0:ℝ) + 1))) (Q _ _ _ _ _)
      rw [h5, abs_zero] at h4
      filter_upwards [B, card, h2, hs.eventually_gt_atTop 0, hRe, h4.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1 / ((k:ℝ) + 1))),
        hlim.eventually (lt_mem_nhds hk0)] with j g1 g2 g3 g4 g5 g6 g7
      have g8 : 1 / ((k0:ℝ) + 1) * p.scale j ≤ (rimOf (p.finite j ω) b).length := by
        have : (rimLen (p.finite j ω) b : ℝ) = (rimOf (p.finite j ω) b).length := by exact_mod_cast g5
        rw [← this]; exact ((lt_div_iff₀ g4).1 g7).le
      have g9 : 0 < 1 / ((k0:ℝ) + 1) * p.scale j := by positivity
      obtain ⟨d, d1, -, -⟩ := g1.birth
      refine ⟨g1.birth, ?_, by exact_mod_cast g9.trans_le g8, g8, g2, _, g3, ?_⟩
      · rw [rim_same, rimB_eq d1]
        exact P656.boundary_nodup _ (g1.inj d d1)
      · rw [abs_div, abs_of_pos g4, div_lt_iff₀ g4] at g6
        push_cast at g6
        exact g6.le.trans (le_of_eq (by ring))
    · have h6 : 0 < |c| := abs_pos.2 h5
      filter_upwards [h4.eventually (lt_mem_nhds (half_lt_self h6)), hs.eventually_gt_atTop 0, hs.eventually_ge_atTop (2 * K / |c|)] with j g1 g2 g3
      rw [abs_div, abs_of_pos g2, lt_div_iff₀ g2] at g1
      rw [div_le_iff₀ h6] at g3
      have : (K : ℝ) < |((o j - birthMarkValue (p.finite j ω) (b, i) : ℤ) : ℝ)| := by linarith
      exact_mod_cast this
  filter_upwards [hcov, each] with j h1 h2 e he
  obtain ⟨o, ho, rfl⟩ := h1 e he
  exact h2 o (List.mem_toFinset.2 ho)

end CriticalFK.P1688

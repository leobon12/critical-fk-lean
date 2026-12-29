import CriticalFK.P1693Sweep

/-! P1693: the large entries of one sweep stand at a fixed finite set of addresses, which depends on the limit tree and on the
limiting path of the sweep only; and there are infinitely many entries. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1693
open I01 S08 P1153 P1159 P594

/-- The disks of the tree whose perimeter is the size of a jump of w. -/
def Own (t : S12.PrimaryInput) (w : S12.SidePath) : Set S12.Address :=
  {l | (∃ a k, l = P873.child a k) ∧ ∃ θ, |G w θ| = perimOf (t l)}

/-- The entries of the sweep with the rank s, in the order of time. -/
def entries (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (s : ℕ) : List (Option (FanCaller (ST1.representative x.2.1.1.1))) :=
  ((pieceWithSweep (finiteMosaicPieces x P h m) s).map fun p => (List.range p.events.length).map (sweepEntry x p)).getD []

theorem child_ne (a : S12.Address) (k : ℕ) : P873.child a k ≠ [] ∧ P873.child a k ≠ [0] := by
  unfold P873.child
  split_ifs with h
  · simp
  · refine ⟨by simp, fun h1 => h ?_⟩
    cases a with
    | nil => rfl
    | cons b a => simp at h1

theorem child_apart {t : S12.PrimaryInput} (hX : P560.Extra t) {a b k r} (h : perimOf (t (P873.child a k)) = perimOf (t (P873.child b r))) :
    P873.child a k = P873.child b r := by
  by_contra hne
  rcases hX.apart _ _ hne h with ⟨h1, -⟩ | ⟨h1, -⟩
  exacts [(child_ne a k).1 h1, (child_ne a k).2 h1]

theorem range_map_get {A B : Type*} (l : List A) (f : A → B) (g : ℕ → B) (h : ∀ k e, l[k]? = some e → g k = f e) :
    (List.range l.length).map g = l.map f := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact h k _ (List.getElem?_eq_getElem (by simpa using h2))

/-- The entries of a sweep at one sample. -/
theorem entries_eq {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} {n a : S12.Address} {y z : MosaicTime}
    (hr : (mosaicRequests h)[i]? = some (.sweep n y z)) (hj : mosaicCaller x n = finiteCaller x a) {d} (hd : finiteCaller x a = some d) :
    entries x P h m (sweepRank (mosaicRequests h) i) = (((requestTrace x a).drop (requestStep x P (mosaicRequests h) m n y)).take
      (requestStep x P (mosaicRequests h) m n z - requestStep x P (mosaicRequests h) m n y)).map fun e =>
        some (detachedCaller x.2.1 d e) := by
  have hev : (readMosaicPiece x P (mosaicRequests h) m i (.sweep n y z)).events =
      ((requestTrace x a).drop (requestStep x P (mosaicRequests h) m n y)).take
        (requestStep x P (mosaicRequests h) m n z - requestStep x P (mosaicRequests h) m n y) := by
    rw [← P1374.trace_same hj]; rfl
  rw [entries, sweep_piece hr rfl, Option.map_some, Option.getD_some, ← hev]
  refine range_map_get _ _ _ fun k e he => ?_
  have h1 : mosaicCaller x (readMosaicPiece x P (mosaicRequests h) m i (.sweep n y z)).request.address = some d := by
    rw [P562.readMosaicPiece_request]; exact hj.trans hd
  simp only [sweepEntry, h1, he, Option.bind_eq_bind, Option.bind_some]

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)}
  {m : ℕ → MosaicMarks}

section sweep
variable {i : ℕ} {n a : S12.Address} {y z : MosaicTime} {v : S12.PrimaryNode} {w : S12.SidePath}

/-- **The large entries of one sweep.** -/
theorem sweep_large (hT : TreeGood t) (hX : P560.Extra t) (hS : Seq P x t) (g : P1374.Base (seqData P x t H) ())
    (hF : P1483.Full (seqData P x t H) ()) (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep n y z))
    (ha : t a = .inr v) (hf : ∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) a)
    (hW : Tendsto (fun j => (finiteScales c (x j) (P j) (m j)).2.2 (sweepRank (mosaicRequests c.key.requests) i)) atTop (𝓝 w))
    {κ : ℚ} (hκ : 0 < κ) : ∃ F : Finset S12.Address, (∀ l, l ∈ F ↔ l ∈ Own t w ∧ (κ : ℝ) < perimOf (t l)) ∧
      ∀ᶠ j in atTop, ((entries (x j) (P j) c.key.requests (m j) (sweepRank (mosaicRequests c.key.requests) i)).filter
        fun o => decide (κ * P j < osz o)).Perm (F.toList.map fun l => finiteCaller (x j) l) := by
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hP : Tendsto P atTop atTop := hS.scale
  have hfin := finite_big (path v) (P1374.top v) (half_pos hκ')
  obtain ⟨δ, hd, hδ⟩ := finset_gap hfin.toFinset fun σ => |G (path v) σ| - κ
  have hne : ∀ σ, |G (path v) σ| ≠ κ := fun σ => (hT.free a v ha κ hκ σ).1
  -- the jumps above κ, their steps and children
  set J : Finset ℝ≥0 := hfin.toFinset.filter fun σ => (κ : ℝ) < |G (path v) σ| with hJ
  have hJm : ∀ σ, σ ∈ J ↔ σ ≤ P1374.top v ∧ (κ : ℝ) < |G (path v) σ| := fun σ => by
    rw [hJ, Finset.mem_filter, hfin.mem_toFinset]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩
  have hkid : ∀ σ, ∃ (I : ℕ → ℕ) (k : ℕ), σ ∈ J → P1374.At (seqData P x t H) () a v I σ ∧
      (∀ᶠ j in atTop, ∃ e d, (requestTrace (x j) a)[I j]? = some e ∧ finiteCaller (x j) a = some d ∧
        finiteCaller (x j) (P873.child a k) = some (detachedCaller (x j).2.1 d e)) ∧
      perimOf (t (P873.child a k)) = |G (path v) σ| := fun σ => by
    by_cases h : σ ∈ J
    · obtain ⟨h1, h2⟩ := (hJm σ).1 h
      obtain ⟨I, k, h3⟩ := kid_at hT hS g ha h1 (abs_pos.1 (hκ'.trans h2))
      exact ⟨I, k, fun _ => h3⟩
    · exact ⟨fun _ => 0, 0, fun h' => absurd h' h⟩
  choose I k hk using hkid
  set F : Finset S12.Address := (J.filter fun σ => ∃ θ, |G w θ| = |G (path v) σ|).image fun σ => P873.child a (k σ) with hFd
  have hFm : ∀ l, l ∈ F ↔ l ∈ Own t w ∧ (κ : ℝ) < perimOf (t l) := by
    intro l
    rw [hFd, Finset.mem_image]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨h1, θ, h2⟩ := Finset.mem_filter.1 hσ
      have h3 := (hk σ h1).2.2
      exact ⟨⟨⟨a, _, rfl⟩, θ, h2.trans h3.symm⟩, h3 ▸ ((hJm σ).1 h1).2⟩
    · rintro ⟨⟨⟨b, r, rfl⟩, θ, h2⟩, h3⟩
      have h4 : G w θ ≠ 0 := abs_pos.1 (by rw [h2]; exact hκ'.trans h3)
      obtain ⟨σ, h5, h6⟩ := jump_from g hr ha hf hW h4
      have h7 : σ ∈ J := (hJm σ).2 ⟨h5, by rw [h6, h2]; exact h3⟩
      exact ⟨σ, Finset.mem_filter.2 ⟨h7, θ, h6.symm⟩, child_apart hX ((hk σ h7).2.2.trans (h6.trans h2))⟩
  refine ⟨F, hFm, ?_⟩
  -- the steps of the jumps
  have hsteps : ∀ᶠ j in atTop, ∀ σ ∈ J, (∃ e d, (requestTrace (x j) a)[I σ j]? = some e ∧ finiteCaller (x j) a = some d ∧
        finiteCaller (x j) (P873.child a (k σ)) = some (detachedCaller (x j).2.1 d e)) ∧
      ((∃ θ, |G w θ| = |G (path v) σ|) ↔ lo c P x m n y j ≤ I σ j ∧ I σ j < lo c P x m n z j) := by
    refine (Filter.eventually_all_finset _).2 fun σ hσ => ?_
    obtain ⟨h1, h2, -⟩ := hk σ hσ
    have h0 : G (path v) σ ≠ 0 := abs_pos.1 (hκ'.trans ((hJm σ).1 hσ).2)
    rcases window_iff hT g hr ha hf hW h0 h1 (h2.mono fun j ⟨e, _, h, _⟩ => ⟨e, h⟩) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · filter_upwards [h2, h4] with j h5 h6 using ⟨h5, iff_of_true h3 h6⟩
    · filter_upwards [h2, h4] with j h5 h6 using ⟨h5, iff_of_false h3 h6⟩
  have hat : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ≤ ε₀, ∀ᶠ j in atTop, ∀ σ ∈ J, ∀ R,
      Matched (x j) a (P j) (G (path v)) (P1374.top v) ε R → R (I σ j) σ := by
    have h1 : ∀ σ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ (σ ∈ J → ∀ ε ≤ ε₀, ∀ᶠ j in atTop, ∀ R,
        Matched (x j) a (P j) (G (path v)) (P1374.top v) ε R → R (I σ j) σ) := fun σ => by
      by_cases h : σ ∈ J
      · obtain ⟨ε₀, h0, h1⟩ := (hk σ h).1
        exact ⟨ε₀, h0, fun _ => h1⟩
      · exact ⟨1, one_pos, fun h' => absurd h' h⟩
    choose e h1 h2 using h1
    obtain ⟨ε₀, h3, h4⟩ := margin J e
    exact ⟨ε₀, h3, fun ε hε => (Filter.eventually_all_finset _).2 fun σ hσ => h2 σ hσ ε (hε.trans (h4 σ hσ (h1 σ)).le)⟩
  obtain ⟨ε₀, h00, hat⟩ := hat
  set ε : ℝ := min ε₀ (min (δ / 4) (κ / 8)) with hε
  have he : 0 < ε := by positivity
  have e1 : ε ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : ε ≤ κ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hlarge : ∀ᶠ j in atTop, ∀ l ∈ F, (κ : ℝ) * P j < osz (finiteCaller (x j) l) := by
    refine (Filter.eventually_all_finset _).2 fun l hl => ?_
    filter_upwards [(per_ev hT hS H l).eventually_const_lt ((hFm l).1 hl).2, hP.eventually_gt_atTop 0] with j h1 h2
    exact (lt_div_iff₀ h2).1 h1
  have hnames : ∀ᶠ j in atTop, ∀ l ∈ F, ∀ b' d, finiteCaller (x j) l = some d → finiteCaller (x j) b' = some d → b' = l :=
    (Filter.eventually_all_finset _).2 fun l _ => P1483.names_ev hF l
  filter_upwards [hsteps, hat ε (min_le_left _ _), P1374.base_ev g (a := a) (v := v) ha he, child_near hS a he, hlarge, hnames, hf, hF a,
    hP.eventually_gt_atTop 0] with j s1 s2 ⟨R, M⟩ s3 s4 s5 s6 hda s8
  obtain ⟨d, s7⟩ : ∃ d, finiteCaller (x j) a = some d := hda.imp fun _ h => h.1
  rw [entries_eq hr s6 s7]
  set f := requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n y with hfd
  set u := requestStep (x j) (P j) (mosaicRequests c.key.requests) (m j) n z with hud
  have htr : requestTrace (x j) a = callerTrace (x j).2.1 d := by simp [requestTrace, s7]
  -- both lists have no repetition
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun o => ?_
  · have h1 : (callerTrace (x j).2.1 d).Pairwise fun a b => Disjoint (P913.rg a.child) (P913.rg b.child) := by
      unfold callerTrace
      split
      · exact List.Pairwise.nil
      · exact (P913.trace_split _ _).1
    have h2 : (((requestTrace (x j) a).drop f).take (u - f)).Pairwise fun a b => Disjoint (P913.rg a.child) (P913.rg b.child) := by
      rw [htr]; exact h1.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
    have h3 : ((((requestTrace (x j) a).drop f).take (u - f)).map fun e => some (detachedCaller (x j).2.1 d e)).Pairwise
        fun o o' => o = o' → osz o = 0 := by
      rw [List.pairwise_map]
      refine h2.imp fun {e e'} h4 h5 => ?_
      rw [osz_kid]
      by_contra h6
      have h7 : e.child = e'.child := by
        have := congrArg FanCaller.disk (Option.some.inj h5)
        rwa [P505.detachedCaller_disk, P505.detachedCaller_disk] at this
      rw [← h7] at h4
      exact P874.key_ne_of_disjoint (Nat.pos_of_ne_zero h6) h4 rfl
    have h4 := h3.filter fun o => decide (κ * P j < osz o)
    rw [List.Nodup]
    refine (List.pairwise_iff_forall_sublist.2 fun {o o'} h5 h6 => ?_)
    have h7 := (List.pairwise_iff_forall_sublist.1 h4) h5 h6
    have h8 := (List.mem_filter.1 (h5.subset (List.mem_cons_self))).2
    rw [decide_eq_true_eq, h7] at h8
    have : 0 < (κ : ℝ) * P j := by positivity
    rw [Nat.cast_zero] at h8; linarith
  · refine List.Nodup.map_on (fun l hl l' hl' h => ?_) F.nodup_toList
    have h1 := s4 l (Finset.mem_toList.1 hl)
    cases h2 : finiteCaller (x j) l with
    | none =>
      rw [h2] at h1
      have : 0 < (κ : ℝ) * P j := by positivity
      simp only [osz, Option.map_none, Option.getD_none, Nat.cast_zero] at h1; linarith
    | some b => exact (s5 l (Finset.mem_toList.1 hl) l' b h2 (h ▸ h2)).symm
  · rw [List.mem_filter, decide_eq_true_eq, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨⟨e, h1, rfl⟩, h2⟩
      rw [osz_kid] at h2
      obtain ⟨r, hr'⟩ := List.getElem?_of_mem h1
      rw [List.getElem?_take] at hr'
      split_ifs at hr' with h3
      rw [List.getElem?_drop] at hr'
      obtain ⟨σ, hσ⟩ := M.all _ (List.getElem?_eq_some_iff.1 hr').1
      have h4 := abs_le.1 (M.size hσ hr')
      have h5 := abs_le.1 (s3 _ e hr')
      have h6 := (lt_div_iff₀ s8).2 h2
      change -ε ≤ (stepSize e.step : ℝ) / P j - |G (path v) σ| ∧ (stepSize e.step : ℝ) / P j - |G (path v) σ| ≤ ε at h4
      have h7 : σ ∈ J := by
        refine (hJm σ).2 ⟨(M.dom hσ).2, ?_⟩
        by_contra h8
        have h9 := hδ σ (hfin.mem_toFinset.2 ⟨(M.dom hσ).2, by linarith [h4.2, h5.2]⟩) (sub_ne_zero.2 (hne σ))
        rw [abs_of_nonpos (by linarith [not_lt.1 h8])] at h9
        linarith [h4.2, h5.2]
      have h8 : f + r = I σ j := M.right hσ (s2 σ h7 R M)
      obtain ⟨⟨e', d', q1, q2, q3⟩, q4⟩ := s1 σ h7
      cases s7.symm.trans q2
      rw [← h8, hr'] at q1
      cases q1
      refine ⟨P873.child a (k σ), Finset.mem_toList.2 (Finset.mem_image.2 ⟨σ, Finset.mem_filter.2 ⟨h7, q4.2 ?_⟩, rfl⟩), q3⟩
      change f ≤ I σ j ∧ I σ j < u
      omega
    · rintro ⟨l, hl, rfl⟩
      have hl := Finset.mem_toList.1 hl
      refine ⟨?_, s4 l hl⟩
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hσ
      obtain ⟨⟨e', d', q1, q2, q3⟩, q4⟩ := s1 σ h1
      cases s7.symm.trans q2
      have h3 : f ≤ I σ j ∧ I σ j < u := q4.1 h2
      refine ⟨e', List.mem_of_getElem? (i := I σ j - f) ?_, q3.symm⟩
      rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_sub_cancel' h3.1, q1]

end sweep
end CriticalFK.P1693
#print axioms CriticalFK.P1693.sweep_large

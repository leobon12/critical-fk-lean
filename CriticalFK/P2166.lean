import CriticalFK.P2126Plan
import CriticalFK.P2121Good
import CriticalFK.P1926Red

/-! P2166: `P2126.Gap3`. At a good sample of a code with mass in the limit take one late size. A caller which the chart uses has a
terminal (`P1926.terminal_of`). If this terminal is not `.start`, it stands behind step 0, and the pieces in front of it cover
step 0 (`P2121.covered`); no designated jump and no mark stands there, so a sweep from `.start` does. If it is `.start`, nothing else
can belong to the caller or to a child of it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2166
open I01 S03 P1153 P1374 P1160 P1302 P1597 P865 P872 P873

/-- A prefix is an ancestor, apart from the red root. -/
theorem under_prefix {a b : S12.Address} (h : a <+: b) : Under a b ∨ a = [] ∧ ∃ l, b = 0 :: l := by
  induction b using List.reverseRecOn with
  | nil => exact .inl (List.prefix_nil.1 h ▸ .refl)
  | append_singleton b s ih =>
    rcases List.prefix_concat_iff.1 h with rfl | h
    · exact .inl .refl
    by_cases hb : b = []
    · subst hb
      obtain rfl := List.prefix_nil.1 h
      rcases s with _ | s
      · exact .inr ⟨rfl, [], rfl⟩
      · exact .inl (.single ⟨s, by simp [child]⟩)
    · rcases ih h with h2 | ⟨h2, l, rfl⟩
      · exact .inl (h2.tail ⟨s, by simp [child, hb]⟩)
      · exact .inr ⟨h2, l ++ [s], rfl⟩

/-- A chart which covers the sphere uses the blue root, if the blue disk has a triangle (compare `P1926.red_used`). -/
theorem blue_used {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (A : Adm x P (mosaicRequests c.key.requests) m)
    {ca} (hca : mosaicCaller x [] = some ca) (hvol : diskVolume ca.disk.filling.2 ≠ 0) : [] ∈ callers c := by
  obtain ⟨pair, hp⟩ := cut_of hca
  have hx : Exact ca.disk := (state_anti hca (Nat.zero_le 0) (P874.requestState_zero hca) (P874.requestState_zero hca)).1
  obtain ⟨t, ht⟩ := volume_flag hx hvol
  have hna : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x [] := by simpa [nameDarts, hca] using ht
  obtain ⟨i, r, hi, hcell⟩ := A.cover (centreOf x t)
  have hv := A.valid i r hi
  rcases under_root r.address with h | h
  · exact mem_callers.2 ⟨r, List.mem_of_getElem? hi, h⟩
  exfalso
  have hr : ¬ IsCentral r := by
    rintro ⟨u, v, rfl⟩
    exact absurd (h.length.1) (by simp [MosaicRequest.address])
  obtain ⟨cr, hcr⟩ := caller_of hv hr
  have hin : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x r.address := by
    rcases centre_cases hv hr hcell with ⟨-, l', -, -, h⟩ | ⟨-, h⟩ | ⟨-, e1, -, h, -⟩
    · exact st_sub hcr _ (at_sub _ h)
    · exact st_sub hcr _ h
    · exact st_sub hcr _ (at_sub _ h)
  have h1 := (under_some h hcr).choose_spec.2 hin
  rw [(root_darts hp).2] at h1
  rw [(root_darts hp).1] at hna
  exact disjoint_left.mp (P874.central_split x hp).1 hna h1

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- **A caller which is stopped at once** has no other request, neither has a child. -/
theorem stopped (A : Adm x P (mosaicRequests c.key.requests) m) (hL : Lively x P (mosaicRequests c.key.requests) m) {a : S12.Address}
    (ha : MosaicRequest.terminal a .start ∈ mosaicRequests c.key.requests) :
    ∀ r ∈ mosaicRequests c.key.requests, a <+: r.address →
      r = .terminal a .start ∨ (∃ t u, r = .central t u) ∨ a = [] ∧ ∃ l, r.address = 0 :: l := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ha
  -- requests which are not `fresh`
  have key : ∀ r ∈ mosaicRequests c.key.requests, (∀ b, r ≠ .fresh b) → a <+: r.address →
      r = .terminal a .start ∨ (∃ t u, r = .central t u) ∨ a = [] ∧ ∃ l, r.address = 0 :: l := by
    intro r hr hf hp
    by_cases hc : IsCentral r
    · exact .inr (.inl hc)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    have hv := A.valid i r hi
    rcases under_prefix hp with h | h
    swap
    · exact .inr (.inr h)
    rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
    · left
      by_contra hne
      have hij : i ≠ j := by
        rintro rfl; exact hne (Option.some.inj (hi.symm.trans hj))
      have hs := A.separate i r j _ hi hj hij
      unfold MosaicPiece.Separate at hs
      rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at hs
      have h0 : (readMosaicPiece x P (mosaicRequests c.key.requests) m j (.terminal a .start)).first = 0 := rfl
      by_cases hjump : r.isJump = true
      · have h1 := (P1755.jump_first (c := c) hi hjump hv).2
        unfold rd at h1
        cases r <;> first | (cases hjump; done) | skip
        all_goals
          have := hs h.symm
          omega
      · cases r with
        | sweep b t u =>
          have h1 : (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep b t u)).first < _ := hv.2.2.2.2.2.1
          have := hs h.symm
          omega
        | terminal b t => exact hs h.symm
        | central t u => exact hc ⟨t, u, rfl⟩
        | fresh b => exact hf b rfl
        | _ => exact hjump rfl
    · exfalso
      obtain ⟨cr, hcr⟩ := caller_of hv hc
      obtain ⟨d, hd, -⟩ := under_some hw hcr
      obtain ⟨l, e, hl, -, -⟩ := mem_entered hr hw hd
      exact absurd (terminal_free A hL rfl hl hj) (Nat.not_lt_zero _)
  intro r hr hp
  by_cases hf : ∃ b, r = .fresh b
  swap
  · exact key r hr (fun b hb => hf ⟨b, hb⟩) hp
  obtain ⟨b, rfl⟩ := hf
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨d, -, -, -, -, r', h1, h2, h3, h4, h5⟩ := (A.valid i _ hi).2.2.2
  have h2 : r'.address = b := h2
  have hf' : ∀ b', r' ≠ .fresh b' := by
    rintro b' rfl
    exact h3 (congrArg _ h2)
  rcases key r' h1 hf' (h2 ▸ hp) with h | ⟨t, u, h⟩ | h
  · subst h
    exact absurd (congrArg (fun z => MosaicRequest.terminal z .start) h2) h4
  · exact absurd h (h5 t u)
  · exact .inr (.inr (h2 ▸ h))

/-- **A caller which is not stopped at once** starts with a sweep, if step 0 is no designated jump and no mark. -/
theorem sweeps (H : P2121.Fine c P m x) {a : S12.Address} {t : MosaicTime} (ha : MosaicRequest.terminal a t ∈ mosaicRequests c.key.requests)
    (ht : t ≠ .start) (hd : ∀ k, designatedStep x P (mosaicRequests c.key.requests) m a k ≠ some 0)
    (hm : ∀ lo hi k u, MosaicRequest.sweep a (.mark lo hi k) u ∈ mosaicRequests c.key.requests → 0 < mosaicTime m (.mark lo hi k) →
      0 < requestStep x P (mosaicRequests c.key.requests) m a (.mark lo hi k)) :
    ∃ u, MosaicRequest.sweep a .start u ∈ mosaicRequests c.key.requests := by
  have A := adm_of H.real.1
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  have h1 : 0 < (P1752.pieceOf c x P m i (.terminal a t)).first := (A.valid i _ hi).2.2.2.2 ht
  obtain ⟨j, s, hj, hsa, hs, h2, h3⟩ := P2121.covered H H.real _ i _ hi (.inr (.inr ⟨a, t, rfl⟩)) rfl h1
  have hsa : s.address = a := hsa
  have h2 := Nat.le_zero.1 h2
  have hv := A.valid j s hj
  by_cases hjump : s.isJump = true
  · have h4 := (P1755.jump_first (c := c) hj hjump hv).1
    rw [hsa] at h4
    exact absurd (h4.trans (congrArg some h2)) (hd j)
  cases s with
  | sweep b t' u =>
    obtain rfl : b = a := hsa
    have h5 : ValidTime x P (mosaicRequests c.key.requests) m b t' := hv.2.2.2.1
    have h6 : requestStep x P (mosaicRequests c.key.requests) m b t' = 0 := h2
    have h7 := List.mem_of_getElem? hj
    cases t' with
    | start => exact ⟨u, h7⟩
    | stop => exact absurd rfl h5.2.1
    | mark lo hi' k =>
      have h8 : 0 < mosaicTime m (.mark lo hi' k) := (by exact_mod_cast h5.1.1 : (0 : ℝ) ≤ lo).trans_lt h5.1.2.2.1
      exact absurd h6 (hm lo hi' k u h7 h8).ne'
    | beforeJump k =>
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (h5.2.2 k (.inl rfl))
      simp only [requestStep, hl, Option.getD_some] at h6
      exact absurd (h6 ▸ hl) (hd k)
    | afterJump k =>
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (h5.2.2 k (.inr rfl))
      simp [requestStep, hl] at h6
  | _ => rcases hs with hs | hs <;> first | exact absurd hs hjump | cases hs

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The blue root is used from some size on. -/
theorem blue_ev (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (c : FiniteChartCode) :
    ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m → [] ∈ callers c := by
  filter_upwards [(area_tendsto g hG []).eventually (lt_mem_nhds (hG []).area_pos), (P873.follows_root p ω).1] with j h1 h2 h3
  cases h : finiteCaller (p.finite j ω) [] with
  | none => simp [P594.diskSize, h] at h1
  | some d =>
    refine blue_used (P865.adm_of h3.1) (h2.trans h) fun h0 => ?_
    simp [P594.diskSize, h, h0] at h1

/-- Step 0 is no designated jump of a caller of the chart, from some size on. -/
theorem jumps_late (g : Base p ω) (h : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∀ᶠ j in atTop, ∀ a ∈ callers c, ∀ k, designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m a k ≠ some 0 := by
  have hq : Positive (mosaicRequests c.key.requests) := by
    obtain ⟨j, hj⟩ := h.exists
    exact P1404.positive_of hj.1.2.1
  have h1 : ∀ᶠ j in atTop, ∀ a : {a // a ∈ callers c}, ∀ k : Fin (mosaicRequests c.key.requests).length,
      designatedStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m a.1 k ≠ some 0 := by
    refine eventually_all.2 fun a => eventually_all.2 fun k => ?_
    obtain ⟨n, v, hv, hf⟩ := P1926.follow_caller g a.2 h
    exact P1926.not_first g hq hv hf
  filter_upwards [h1] with j h1 a ha k h2
  obtain ⟨r, hr, -⟩ := P1755.designated_jump h2
  exact h1 ⟨a, ha⟩ ⟨k, (List.getElem?_eq_some_iff.1 hr).1⟩ h2

/-- No mark of a sweep stands at step 0, from some size on. -/
theorem marks_late (g : Base p ω) (c : FiniteChartCode) :
    ∀ᶠ j in atTop, ∀ a lo hi k u, MosaicRequest.sweep a (.mark lo hi k) u ∈ mosaicRequests c.key.requests → 0 < mosaicTime m (.mark lo hi k) →
      0 < requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m a (.mark lo hi k) := by
  have h1 : ∀ᶠ j in atTop, ∀ i : Fin (mosaicRequests c.key.requests).length, ∀ a lo hi k u,
      (mosaicRequests c.key.requests)[i] = MosaicRequest.sweep a (.mark lo hi k) u → 0 < mosaicTime m (.mark lo hi k) →
        1 ≤ T p j * mosaicTime m (.mark lo hi k) := by
    refine eventually_all.2 fun i => ?_
    by_cases h : ∃ a lo hi k u, (mosaicRequests c.key.requests)[i] = MosaicRequest.sweep a (.mark lo hi k) u ∧ 0 < mosaicTime m (.mark lo hi k)
    · obtain ⟨a, lo, hi, k, u, h2, h3⟩ := h
      filter_upwards [((T_atTop g.scale).atTop_mul_const h3).eventually_ge_atTop 1] with j hj a' lo' hi' k' u' h4 _
      rw [h2] at h4
      cases h4
      exact hj
    · exact .of_forall fun j a lo hi k u h2 h3 => absurd ⟨a, lo, hi, k, u, h2, h3⟩ h
  filter_upwards [h1] with j h1 a lo hi k u h2 h3
  obtain ⟨i, hi', h4⟩ := List.mem_iff_getElem.1 h2
  exact Nat.floor_pos.2 (h1 ⟨i, hi'⟩ a lo hi k u h4 h3)

/-- The claim for one sample whose nodes converge to good nodes. -/
theorem started_of (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hQ : P1160.Quiet (p.limit ω) m) (hA : P1755.Apart m)
    (h : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) : P2126.Started c := by
  obtain ⟨j, hx, e1, e2, e3, e4, e5, e6, e7, e8⟩ := (h.and_eventually ((P1755.noGap_ev g hG hQ c).and ((P1755.linked_ev g hG hQ hA c).and
    ((P1926.closed_ev g hG hQ c).and ((P1926.tight_ev g hG hQ c).and ((P1404.live_ev g (P1755.dense_of hG) hQ c).and
      ((blue_ev g hG c).and ((jumps_late g h).and (marks_late (m := m) g c))))))))).exists
  have H : P2121.Fine c (p.scale j) m (p.finite j ω) := ⟨hx, P2121.apart_all hx, e2 hx, e1 hx, e3 hx, e4 hx⟩
  rintro a ⟨r, hr, hp⟩
  have ha : a ∈ callers c := by
    rcases under_prefix hp with h1 | ⟨rfl, -⟩
    · exact mem_callers.2 ⟨r, hr, h1⟩
    · exact e6 hx
  obtain ⟨t, ht⟩ := P1926.terminal_of g hG hQ h ha
  by_cases h0 : t = .start
  · subst h0
    exact .inr ⟨ht, stopped (adm_of hx.1) (lively_of (e5 hx)) ht⟩
  · exact .inl (sweeps H ht h0 (e7 a ha) fun lo hi k u => e8 a lo hi k u)

/-- **`P2126.Gap3`.** -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2126.Gap3 := by
  intro Ω _ p F L h c _ bound h0
  have hp := h.1
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have := P1402.marks_sfinite
  have hT := P1514.typical_ae h1 h3 (.inl hp.1) hp.2
  have hQ := P1160.quiet_ae (p := p) hp.1.2.2.1.2.1 (hT.mono fun ω h => h.2)
  have hA : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1755.Apart z.2 := Measure.quasiMeasurePreserving_snd.ae P1341.marks_apart
  have hB : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1374.Base p z.1 ∧ ∀ A, _ := Measure.quasiMeasurePreserving_fst.ae hT
  by_contra hcon
  refine h0 (Measure.restrict_eq_zero.2 (measure_mono_null (fun z hz => ?_) (ae_iff.1 (hB.and (hQ.and hA)))))
  rintro ⟨⟨g, hG⟩, hq, ha⟩
  have hz : ∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j := hz
  exact hcon (started_of g hG hq ha (hz.mono fun j hj => hj.2).frequently)

end CriticalFK.P2166
#print axioms CriticalFK.P2166.Gap3_of

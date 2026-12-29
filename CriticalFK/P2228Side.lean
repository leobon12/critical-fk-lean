import CriticalFK.P2228Fam
import CriticalFK.P1345Down

/-! P2228: the labels of a list on the rim of a caller (`RimD`) and on its two sides at a cut (`SideD`): number = constant of ONE family + slope · place. The place on the sides is
counted from the target (left: -(1+k), right: 1+k); so the constants do not change during the peeling. From the rim to the start, to later cuts, to the children. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2228
open I01 S08 P799 P961 P965 P1645 P1647 P872 P1680 P865 P1514 P1338
open P873 (IsCentral)
open P1345 (Sg dir_sg pos_eq)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- On the rim. -/
structure RimD (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  live : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ OldBoundary (Lb (S j)) d.disk
  rim : ∃ ρ : ℤ, Sg ρ ∧ ∃ L, Fm p ω h m n L ∧ ∀ᶠ j in atTop, ∀ d, mosaicCaller (p.finite j ω) n = some d →
    ∀ q v e : ℕ, d.disk.boundary[q]? = some v → (v, e) ∈ S j → ∃ a ∈ L, (e : ℤ) = a j + ρ * q

/-- On the slots at one cut. -/
structure SideD (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop where
  cut : IsCut h n t
  live : Live p ω h m n t
  old : ∀ᶠ j in atTop, AtS p ω h m n t j fun w => OldBoundary (Lb (S j)) w.disk
  cov : ∃ ρ : ℤ, Sg ρ ∧ ∃ L, Fm p ω h m n L ∧ ∀ᶠ j in atTop, ∀ w, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some w → ∀ v e : ℕ, (v, e) ∈ S j →
    (∀ s q, (w.frame.sideList s)[q]? = some v → ∃ a ∈ L, (e : ℤ) = a j + ρ * (dir s * (1 + (q : ℕ)))) ∧
    (w.frame.active = v → ∃ s, ∃ a ∈ L, (e : ℤ) = a j + ρ * (dir s * (1 + ((w.frame.sideList s).length : ℕ)))) ∧
    (w.frame.target = v → ∃ a ∈ L, (e : ℤ) = a j)

theorem RimD.here (A : RimD p ω h m S n) : Here p ω n := A.live.mono fun _ ⟨d, h, _⟩ => ⟨d, h⟩
theorem SideD.here {t : MosaicTime} (A : SideD p ω h m S n t) : Here p ω n := A.live.mono fun _ ⟨d, _, h, _⟩ => ⟨d, h⟩

/-- No label. -/
theorem RimD.none (hl : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    ∀ e ∈ range d.disk.dart, sideNumber e ∉ Lb (S j)) : RimD p ω h m S n := by
  refine ⟨hl.mono fun j ⟨d, h1, h2, h3⟩ => ⟨d, h1, h2, fun a ha => (h3 _ ⟨a, rfl⟩ ha).elim⟩, 1, .inl rfl, [], .nil, ?_⟩
  filter_upwards [hl] with j ⟨d, h1, h2, h3⟩ d' h4 q v e h5 h6
  cases h1.symm.trans h4
  obtain ⟨d', h7, h8⟩ := slot_of (List.mem_of_getElem? h5)
  exact (h3 d' h7 (h8 ▸ List.mem_map.2 ⟨_, h6, rfl⟩)).elim

/-- **Later cuts**: the same constants. -/
theorem SideD.move {t t' : MosaicTime} (A : SideD p ω h m S n t) (ht : IsCut h n t') (hl : Live p ω h m n t')
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n t' j) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = stp p ω h m n t' j) : SideD p ω h m S n t' := by
  obtain ⟨ρ, hρ, L, hL, hc⟩ := A.cov
  rcases ho with ho | ho
  · have both : ∀ᶠ j in atTop, ∃ d x w, mosaicCaller (p.finite j ω) n = some d ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
        mosaicState (p.finite j ω) n (stp p ω h m n t j) = some x ∧ mosaicState (p.finite j ω) n (stp p ω h m n t' j) = some w ∧
        stp p ω h m n t j < stp p ω h m n t' j ∧ OldBoundary (Lb (S j)) x.disk := by
      filter_upwards [A.live, hl, ho, A.old] with j ⟨d, x, h1, h2, h3⟩ ⟨d', w, _, _, h4⟩ h5 h6
      exact ⟨d, x, w, h1, h2, h3, h4, h5, (AtS.iff h3).1 h6⟩
    refine ⟨ht, hl, ?_, ρ, hρ, L, hL, ?_⟩
    · filter_upwards [both] with j ⟨d, x, w, h1, h2, h3, h4, h5, h6⟩
      exact ⟨w, h4, old_state h1 h5.le h3 h4 h6⟩
    · filter_upwards [both, hc] with j ⟨d, x, w, h1, h2, h3, h4, h5, h6⟩ h7 w' k2 v e hv
      cases h4.symm.trans k2
      obtain ⟨g1, g2, g3⟩ := h7 x h3 v e hv
      have hlb : v ∈ Lb (S j) := List.mem_map.2 ⟨_, hv, rfl⟩
      have vw := valid_state h1 h2 h4
      refine ⟨fun s q hq => g1 s q ?_, fun ha => ?_, fun ha => g3 ?_⟩
      · have h8 := old_later h1 h5.le h3 h4 h6 ((mem_boundary vw).2 (.inr (.inr ⟨s, q, hq⟩))) hlb
        have h9 := side_old h1 h2 h5.le h3 h4 hq
        exact h9.2 (h9.1.1 h8)
      · subst ha
        obtain ⟨s, hs⟩ := top_old h1 h2 h5 h3 h4 (old_later h1 h5.le h3 h4 h6 ((mem_boundary vw).2 (.inl rfl)) hlb)
        exact ⟨s, g1 s _ hs⟩
      · rw [← target_later h1 h3 h4, ha]
  · refine ⟨ht, hl, ?_, ρ, hρ, L, hL, ?_⟩
    · filter_upwards [A.old, ho] with j h1 h2
      obtain ⟨w, h3, h4⟩ := h1
      exact ⟨w, h2 ▸ h3, h4⟩
    · filter_upwards [hc, ho] with j h1 h2 w h4
      exact h1 w (by rw [h2]; exact h4)

/-- **From the rim to the sides at the start.** The places are known up to the length of the rim. -/
theorem RimD.start (G : Good p ω h m) (A : RimD p ω h m S n) : SideD p ω h m S n .start := by
  have Z := G.env.set
  have C := cls Z n
  have hn := A.here
  obtain ⟨ρ, hρ, L, hL, hc⟩ := A.rim
  have both : ∀ᶠ j in atTop, ∃ d w, mosaicCaller (p.finite j ω) n = some d ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      Rim (p.finite j ω) n d.disk.boundary w ∧ w.disk = d.disk ∧ OldBoundary (Lb (S j)) d.disk := by
    filter_upwards [A.live] with j ⟨d, h1, h2, h3⟩
    obtain ⟨w, R, h4⟩ := rim_of h1 h2
    exact ⟨d, w, h1, h2, R, h4, h3⟩
  refine ⟨.start, both.mono fun j ⟨d, w, h1, h2, R, _⟩ => ⟨d, w, h1, h2, R.state⟩, ?_, ρ, hρ, _,
    hL.lifts Z hn (x := fun j => ρ * targetAt (p.finite j ω) n) (C.sgn (seen_target Z hn) hρ) [0, 1, -1], ?_⟩
  · filter_upwards [both] with j ⟨d, w, h1, h2, R, h3, h4⟩
    exact ⟨w, R.state, by dsimp only; rw [h3]; exact h4⟩
  filter_upwards [both, hc] with j ⟨d, w, h1, h2, R, h3, h4⟩ h5 w' k7 v e hv
  obtain rfl : w = w' := Option.some.inj (R.state.symm.trans k7)
  have h5 := h5 d h1
  have main : ∀ (y : ℤ) (q : ℕ) (k : ℤ), d.disk.boundary[q]? = some v → (k = 0 ∨ k = 1 ∨ k = -1) → (q : ℤ) = targetAt (p.finite j ω) n + y + k * rimLen (p.finite j ω) n →
      ∃ a ∈ L.flatMap fun a => [0, 1, -1].map fun (k : ℤ) j => a j + ρ * targetAt (p.finite j ω) n + k * rm p ω n j, (e : ℤ) = a j + ρ * y := by
    intro y q k hq hk hx
    obtain ⟨a, ha, hae⟩ := h5 q v e hq hv
    refine ⟨fun j => a j + ρ * targetAt (p.finite j ω) n + (ρ * k) * rm p ω n j, List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨ρ * k, ?_, rfl⟩⟩, ?_⟩
    · rcases hρ with rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> simp
    · dsimp only; rw [hae, hx]; ring
  have hlen : ((w.frame.sideList .left).length : ℤ) = sideLen (p.finite j ω) n 0 .left := by rw [sideLen_eq R.state]
  refine ⟨fun s q hq => ?_, fun ha => ⟨.left, ?_⟩, fun ha => ?_⟩
  · obtain ⟨q', h6, h7⟩ := R.side s q v hq
    simp only [pos_eq] at h7
    rcases h7 with h7 | h7 | h7
    · exact main _ q' 0 h6 (.inl rfl) (by rw [h7]; ring)
    · exact main _ q' 1 h6 (.inr (.inl rfl)) (by rw [h7]; ring)
    · exact main _ q' (-1) h6 (.inr (.inr rfl)) (by rw [h7]; ring)
  · obtain ⟨q1, q2, q3⟩ := R.source
    have q4 : (((sourceAt (p.finite j ω) n).toNat : ℕ) : ℤ) = sourceAt (p.finite j ω) n := Int.toNat_of_nonneg q1
    rw [ha] at q3
    rcases R.tgt with k4 | k4
    · exact main _ _ 0 q3 (.inl rfl) (by rw [q4, hlen]; simp only [dir]; omega)
    · exact main _ _ 1 q3 (.inr (.inl rfl)) (by rw [q4, hlen]; simp only [dir]; omega)
  · obtain ⟨q1, q2, q3⟩ := R.target
    have q4 : (((targetAt (p.finite j ω) n).toNat : ℕ) : ℤ) = targetAt (p.finite j ω) n := Int.toNat_of_nonneg q1
    rw [ha] at q3
    obtain ⟨a, ha, he⟩ := main 0 _ 0 q3 (.inl rfl) (by rw [q4]; ring)
    exact ⟨a, ha, by rw [he]; ring⟩

/-- **From a caller to the rim of a child.** -/
theorem SideD.child (G : Good p ω h m) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (A : SideD p ω h m S n (.beforeJump i)) (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e)
    (hl : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) n').length)
    (hk : (∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s runs, e.step = .face s runs) ∨
      ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s k, e.step = .bridge s k) : RimD p ω h m S n' := by
  have Z := G.env.set
  have both : ∀ᶠ j in atTop, ∃ c z e c', mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧
      IsPeelEvent (p.finite j ω).2.1 z e ∧ mosaicCaller (p.finite j ω) n' = some c' ∧ c'.disk = e.child ∧
      0 < (mosaicTrace (p.finite j ω) n').length ∧ OldBoundary (Lb (S j)) z.disk ∧ OldBoundary (Lb (S j)) e.child := by
    filter_upwards [hb, hl, A.old] with j ⟨z, e, h1, c, h2, h3⟩ h4 h5
    obtain ⟨z', hz', hpe, -⟩ := step_data h2 h1.2
    cases h1.1.symm.trans hz'
    have h6 := (AtS.iff h1.1).1 h5
    obtain ⟨f, hf, he⟩ := (P659.event_sub hpe).1
    exact ⟨c, z, e, _, h2, h1, hpe, h3, P505.detachedCaller_disk _ _ _, h4, h6, oldBoundary_sub h6 hf he⟩
  have hd := born_designated Z.ready hb
  rcases hk with hk | hk
  · refine .none ?_
    filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9
    obtain ⟨s, runs, hs⟩ := h9 z e h2
    refine ⟨c', h4, h6, fun d hd hm => ?_⟩
    rw [h5] at hd
    exact face_child_new h3 h7 hs _ (old_mem h8 hm ⟨d, hd, rfl⟩) hm
  obtain ⟨s, hs⟩ := bridge_side Z hr ha hj (by
    filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, _⟩ h9
    obtain ⟨s, k, h3⟩ := h9 z e h2
    exact ⟨c, z, e, s, k, h1, h2, h3⟩) hd
  have hn' : Here p ω n' := both.mono fun j ⟨_, _, _, c', _, _, _, h, _⟩ => ⟨c', h⟩
  have P : Parent p ω h m n n' := ⟨i, r, hr, ha, hj, by
    filter_upwards [hb, hk] with j ⟨z, e, h1⟩ h9
    obtain ⟨s, k, h3⟩ := h9 z e h1.1
    exact ⟨z, e, s, k, h1, h3⟩⟩
  have up : ∀ y, KK p ω h m n y → KK p ω h m n' y := fun y hy => by
    obtain ⟨i, r, hr, ha, hj, hb⟩ := P
    exact .up hr ha hj hy hb
  have info : ∀ᶠ j in atTop, ∃ c z e c' q, mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧
      IsPeelEvent (p.finite j ω).2.1 z e ∧ mosaicCaller (p.finite j ω) n' = some c' ∧ c'.disk = e.child ∧ e.step = .bridge s q ∧ rimLen (p.finite j ω) n' = q ∧
      (sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s : ℤ) = (z.frame.sideList s).length ∧
      (sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s : ℤ) + 2 + q = (z.frame.sideList s).length := by
    filter_upwards [both, hs, hd] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9 h10
    obtain ⟨q, hq⟩ := h9 z e h2
    obtain ⟨-, k1, -⟩ := bridge_eats h1 (List.length_pos_of_mem (List.mem_of_getElem? h2.2)) h2.1 h2.2 hq
    obtain ⟨-, -, -, -, -, k2⟩ := step_data h1 h2.2
    refine ⟨c, z, e, c', q, h1, h2, h3, h4, h5, hq, by rw [rimLen_eq h4, h5, (step_lengths h2.1 h2.2).1 s q hq], by rw [sideLen_eq h2.1], ?_⟩
    rw [stp, after_eq h10, sideLen_eq k2]; exact_mod_cast k1
  have cb : IsCut h n (.beforeJump i) := .before hr ha hj
  have ca : IsCut h n (.afterJump i) := .after hr ha hj
  obtain ⟨ρ, hρ, L, hL, hc⟩ := A.cov
  have F := hL.child G P (s := s) cb ca (info.mono fun j ⟨c, z, e, c', q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by simp only [rm]; omega)
  have C := cls Z n'
  -- place on the side of the parent of the first slot of the child
  let u : ℕ → ℤ := fun j => P1647.start (sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s) (rimLen (p.finite j ω) n') s
  have kH := up _ (seen_len (p := p) (ω := ω) (m := m) cb s)
  have ku : KK p ω h m n' u := by
    cases s with
    | left => exact C.addc kH (-1)
    | right => exact C.sub kH (seen_rim Z hn')
  refine ⟨both.mono fun j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨c', h4, h6, by rw [h5]; exact h8⟩, ρ, hρ, _,
    F.lifts Z hn' (x := fun j => (ρ * dir s) * (u j + 1)) (C.sgn (C.addc ku 1) (hρ.mul (dir_sg s))) [0], ?_⟩
  filter_upwards [info, hc] with j ⟨c, z, e, c', k, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ h10 d' h11 q v a hq hv
  cases h4.symm.trans h11
  rw [h5] at hq
  obtain ⟨⟨⟨q', v', a', h13, h14, h15, h16⟩, -⟩, -⟩ := (child_rel h3 h6 (S j) q a).1 ⟨q, v, a, rfl, rfl, hq, hv⟩
  obtain rfl : a' = a := by exact_mod_cast h14
  obtain ⟨b, hb, he⟩ := (h10 z h2.1 v' a' h16).1 s q' h15
  refine ⟨_, List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨0, List.mem_singleton_self _, rfl⟩⟩, ?_⟩
  have hd2 : dir s * dir s = 1 := by cases s <;> rfl
  rw [he, h13]
  simp only [u]
  rw [h7, h8]
  linear_combination (ρ * (q : ℤ)) * hd2

/-- **To the rim of a named child** which is born later. -/
theorem SideD.kid (G : Good p ω h m) {t : MosaicTime} (A : SideD p ω h m S n t) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address)
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < birthStep (p.finite j ω) n s) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = birthStep (p.finite j ω) n s) :
    RimD p ω h m S (P873.child n s) := by
  have E := G.env
  have T := typ_of E.set
  have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hj h0).up hu
  obtain ⟨i, r, hi, ha, hjmp, hd⟩ := birth_request T E.adm hj h0 hf hu
  have hb : ∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s := hd.mono fun j hj => by simp [stp, requestStep, hj]
  have born : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e ∧ ((∃ a b, e.step = .face a b) ↔ OfKind true s) := by
    filter_upwards [hb, trace_pos E (named_of_occurs hoc)] with j h1 ⟨d, hd, _⟩
    obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
    obtain ⟨z, hz, -⟩ := step_data h2 h3
    obtain ⟨e', _, -, h4, -, -, -, h5⟩ := birth_data hd
    cases h3.symm.trans h4
    exact ⟨z, e, ⟨⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩, h5⟩
  have hl : Live p ω h m n (.beforeJump i) := by
    filter_upwards [born] with j ⟨z, e, ⟨⟨h1, h2⟩, c, h3, _⟩, _⟩
    exact ⟨c, z, h3, List.length_pos_of_mem (List.mem_of_getElem? h2), h1⟩
  have B := A.move (.before hi ha hjmp) hl (ho.imp (fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
    fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
  refine B.child G hi ha hjmp (born.mono fun j ⟨z, e, h1, _⟩ => ⟨z, e, h1⟩) ((trace_pos E (named_of_occurs hoc)).mono fun j ⟨_, _, h1⟩ => h1) ?_
  by_cases hk : OfKind true s
  · refine .inl (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    exact h2.2 hk
  · refine .inr (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    cases hs : e'.step with
    | face a b => exact (hk (h2.1 ⟨a, b, hs⟩)).elim
    | bridge a b => exact ⟨a, b, rfl⟩

/-- **Down a line of children.** -/
theorem RimD.down (G : Good p ω h m) {b : S12.Address} (hu : Under b n') (A : RimD p ω h m S b) {j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hr : Under n' r0.address) : RimD p ω h m S n' := by
  induction hu with
  | refl => exact A
  | @tail v a _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    have hoc : Occurs (mosaicRequests h) (P873.child v s) := (occurs_of hj h0).up hr
    refine ((ih (.head ⟨s, rfl⟩ hr)).start G).kid G hj h0 hf hr ?_
    rcases order (typ_of G.env.set) (named_parent hoc) (u := .zero) (w := .birth s) trivial hoc with k | k | k
    · exact .inl k
    · exact .inr k
    · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim

end CriticalFK.P2228

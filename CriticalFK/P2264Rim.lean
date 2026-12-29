import CriticalFK.P2264Old
import CriticalFK.P2264Tap
import CriticalFK.P1648Reach

/-! P2264, part 4: the labels of a slice on the rim of a caller are arcs whose ends were fixed before the caller began (`RimC`); if the source of the caller is 0, then near the root they are one arc or none (`Tap`).
Here: the two roots and the inside of a ring (`blue_c`, `red_c`, `inner_c`; the proofs follow `P1648Source`). These callers are fresh, so their source is not 0 (`fresh_src`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2264
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647 P1648 P1680 P2254
open P1681 (numSum Piece Legit Reach ringNum ringLen)
open P1153 (path tot)
open P1374 (follow)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

theorem Old.sub (Z : Sure p ω h m) {A A' : ℕ → ℤ} (H : Old p ω h m n A) (H' : Old p ω h m n A') : Old p ω h m n fun j => A j - A' j := by
  obtain ⟨h1, q, y, l, h2, h3, h4⟩ := H
  obtain ⟨h1', q', y', l', h2', h3', h4'⟩ := H'
  refine ⟨h1.sub h1', q - q', fun j => y j - y' j, l ++ l'.map fun a => (-a.1, a.2), ?_, fun a ha => ?_, ?_⟩
  · rcases h2 with ⟨c, h2⟩ | ⟨n₁, h2, h5⟩ <;> rcases h2' with ⟨c', h2'⟩ | ⟨n₂, h2', h5'⟩
    · exact .inl ⟨c - c', by filter_upwards [h2, h2'] with j a b; rw [a, b]⟩
    · exact .inr ⟨n₂, h2', ((Seen.const n₂ c).congr (h2.mono fun j hj => hj.symm)).sub h5'⟩
    · exact .inr ⟨n₁, h2, h5.sub ((Seen.const n₁ c').congr (h2'.mono fun j hj => hj.symm))⟩
    · obtain rfl := h2.unique Z.gen.site.ready Z.gen.env.adm h2'
      exact .inr ⟨n₁, h2, h5.sub h5'⟩
  · rcases List.mem_append.1 ha with ha | ha
    · exact h3 a ha
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact h3' a' ha'
  · filter_upwards [h4, h4'] with j a b
    rw [P1681.num_append, P1681.num_neg, a, b]; ring

theorem old_const (c : ℤ) : Old p ω h m n fun _ => c := ⟨.const n c, 0, fun _ => c, [], .inl ⟨c, .of_forall fun _ => rfl⟩, by simp, .of_forall fun j => by simp [numSum]⟩

theorem Old.congr {A A' : ℕ → ℤ} (H : Old p ω h m n A) (e : ∀ᶠ j in atTop, A j = A' j) : Old p ω h m n A' := by
  obtain ⟨h1, q, y, l, h2, h3, h4⟩ := H
  exact ⟨h1.congr e, q, y, l, h2, h3, by filter_upwards [h4, e] with j a b; rw [← b, a]⟩

theorem old_cls (Z : Sure p ω h m) (n : S12.Address) : Cls (Old p ω h m n) :=
  ⟨old_const, fun a b => a.sub Z b, fun a b => a.congr b, fun a => (cls Z.gen.env.set n).sharp a.1⟩

theorem old_rim (Z : Sure p ω h m) (hn : Here p ω n) : Old p ω h m n fun j => rimLen (p.finite j ω) n :=
  ((old_const 0).shift Z hn 1 0).congr (.of_forall fun j => by ring)

/-- Every reading at the mother is old at the child. -/
theorem old_up (Z : Sure p ω h m) (H : Parent p ω h m n₁ n) {y : ℕ → ℤ} (hy : KK p ω h m n₁ y) : Old p ω h m n y := by
  obtain ⟨w, l, -, h2, h3, h4⟩ := P1681.split Z.gen.site.ready hy
  obtain ⟨i, r, hr, ha, hj, hb⟩ := id H
  refine ⟨.up hr ha hj hy hb, 0, _, l, .inr ⟨n₁, H, h2⟩, fun a ha => ⟨(h3 a ha).1, (h3 a ha).2.1, (h3 a ha).2.2.up Z.gen.site.ready (i' := i) ?_⟩, h4.mono fun j hj => by rw [hj]; ring⟩
  exact hb.mono fun j ⟨z, e, s, k, q1, q2⟩ => ⟨z, e, q1, by rw [q2]; rfl⟩

/-- A ring cut. -/
theorem old_num {b : Bool} {i : ℕ} {t : MosaicTime} (H : Legit p ω h n (1, b, i, t)) {y : ℕ → ℤ} (hK : KK p ω h m n y) (hy : ∀ᶠ j in atTop, y j = ringNum (p.finite j ω) (p.scale j) h m b i t) :
    Old p ω h m n y :=
  ⟨hK, 0, fun _ => 0, [(1, b, i, t)], .inl ⟨0, .of_forall fun _ => rfl⟩, by simpa using H, hy.mono fun j hj => by rw [hj]; simp [numSum]⟩

/-- **The source of a fresh caller is not 0.** -/
theorem fresh_src (Z : Sure p ω h m) (H : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ c.fresh = true) : ¬ ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0 := by
  intro hs
  have X := Z.gen.site
  have C := X.ready.conv
  have hn : Here p ω n := H.mono fun j ⟨c, hc, _⟩ => ⟨c, hc⟩
  obtain ⟨a, v, hv, hf⟩ := follow X.ready.base n hn
  have h0 : (P964.limT (p.limit ω) a).1 ≠ 0 := fun h0 => by
    obtain ⟨j, h1, h2, c, hc, h3⟩ := (hf.and ((P964.fresh_fin C (X.keyed a)).and H)).exists
    rw [← h1, hc] at h2
    simp [h0, h3] at h2
  have hR := P1680.rim_lim X hv hf
  have hpos : 0 < tot (path v) 0 := by
    obtain ⟨v', hv', hg⟩ := P964.present C.good a
    cases hv.symm.trans hv'
    exact hg.start
  have l1 : Tendsto (fun j => (P964.finT (p.finite j ω) a).1) atTop (𝓝 (P964.limT (p.limit ω) a).1) := (continuous_fst.tendsto _).comp (C.fin a)
  have l3 : Tendsto (fun j => 1 / (rimLen (p.finite j ω) n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (top_of X.ready.base.scale hpos hR)
  refine h0 (tendsto_nhds_unique l1 (squeeze_zero_norm' ?_ l3))
  filter_upwards [hf, P964.fin_val C a, P964.fin_seed C (X.keyed a), hs] with j h1 ⟨c, hc, h3, h4⟩ h5 h6
  rw [h4] at h5
  have h7 := P964.source_near (P964.clear_mosaic n (h1.trans hc)) h3 h5
  rw [sourceAt_eq (h1.trans hc)] at h6
  rw [Real.norm_eq_abs, rimLen_eq (h1.trans hc), h4, Int.cast_natCast]
  have h8 : c.sourceIndex = 0 := by exact_mod_cast h6
  rw [h8] at h7
  simpa using h7

/-- **The labels of S on the rim of `n`**: arcs whose ends are old; one arc or none behind the root, if the caller begins there. -/
structure RimC (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  live : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ OldBoundary (Lb (S j)) c.disk
  rim : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Arcs3 (Old p ω h m n) τ fun j k d => Rel (rimB (p.finite j ω) n) (S j) k d
  root : (∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) → Tap p.scale fun j k d => Rel (rimB (p.finite j ω) n) (S j) k d

theorem RimC.here (A : RimC p ω h m S n) : Here p ω n := A.live.mono fun _ ⟨c, h, _⟩ => ⟨c, h⟩

theorem RimC.ok (A : RimC p ω h m S n) : RimOK p ω h m S n := by
  obtain ⟨τ, hτ, a⟩ := A.rim
  refine ⟨A.live, τ, hτ, (a.mono fun y hy => hy.1).congr ?_⟩
  filter_upwards [A.live] with j ⟨c, h1, _⟩ k d
  rw [rimB_eq h1]
  exact ⟨fun h => ⟨c, h1, h⟩, fun ⟨c', h3, h4⟩ => by cases h1.symm.trans h3; exact h4⟩

/-- A fresh caller. -/
theorem rimC_of (Z : Sure p ω h m) (hn : Named (mosaicRequests h) n) (hf : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ c.fresh = true)
    (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (p.finite j ω) n) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (a : Arcs3 (Old p ω h m n) τ fun j k d => Rel (rimB (p.finite j ω) n) (S j) k d) :
    RimC p ω h m S n :=
  ⟨(rim_ok Z.gen.env hn hs hτ (a.mono fun _ hy => hy.1)).live, ⟨τ, hτ, a⟩, fun h0 => (fresh_src Z hf h0).elim⟩

section central
variable (Z : Sure p ω h m) {i : ℕ} {a b : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.central a b))
include Z hi

theorem root_fresh (hn : n = [] ∨ n = [0]) : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ c.fresh = true := by
  filter_upwards [central_ev Z.gen.env hi] with j ⟨pair, _, _, hp, _⟩
  rcases hn with rfl | rfl
  · exact ⟨freshCaller (p.finite j ω).2.1 pair.1 true, by unfold mosaicCaller; rw [hp]; rfl, rfl⟩
  · exact ⟨freshCaller (p.finite j ω).2.1 pair.2 true, by unfold mosaicCaller; rw [hp]; rfl, rfl⟩

/-- **The blue side of a slice.** -/
theorem blue_c : RimC p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) [] := by
  have E := Z.gen.env
  have hm := List.mem_of_getElem? hi
  have C := old_cls Z ([] : S12.Address)
  have hs := (blue_rim E hi).2
  have cut : ∀ t, t = a ∨ t = b → Old p ω h m [] fun j => (⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ : ℤ) := fun t ht => by
    rcases central_ends E.set.legal hm ht with rfl | rfl | hneu
    · exact (old_const 0).congr (.of_forall fun j => by simp [mosaicTime])
    · exact (old_rim Z (here_root E.set.ready).1).congr ((palm_blue E.set.ready).mono fun j hj => by simp [mosaicTime, hj.1])
    · exact old_num (b := false) (i := i) (t := t) ⟨⟨_, hi, .inl ⟨a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hneu, (Reach.root hi).1⟩ (seen_blue E.set hm ht)
        (.of_forall fun j => by simp only [ringNum, P1681.ringLen_central hi, Bool.false_eq_true, ite_false])
  refine rimC_of Z (.inl rfl) (root_fresh Z hi (.inl rfl)) hs (.inl rfl) (.one (cut a (.inl rfl)) (cut b (.inr rfl)) (C.neg (cut a (.inl rfl))) ?_)
  filter_upwards [central_ev E hi, E.set.legal.at hi] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv k d
  obtain ⟨k1, k2, k3, -⟩ := central_read hi hv hp
  have g : ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ≤ (rimB (p.finite j ω) []).length := by
    rw [rimB_eq h1, P656.boundary_length, h2, (P874.central_split _ hp).2.1]; exact k2
  refine fwd_rel (rimB_eq h1 ▸ P656.boundary_nodup _ (disk_inj h1 h3)) g ?_ k d
  rw [rimB_eq h1, h2]; exact k3

/-- **The red side of a slice.** -/
theorem red_c : RimC p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) [0] := by
  have E := Z.gen.env
  have hm := List.mem_of_getElem? hi
  have C := old_cls Z ([0] : S12.Address)
  have hs := (red_rim E hi).2
  have hN : Old p ω h m [0] fun j => (palmRed (p.finite j ω) : ℤ) := (old_rim Z (here_root E.set.ready).2).congr ((palm_blue E.set.ready).mono fun j hj => hj.2.1)
  have cut : ∀ t, t = a ∨ t = b → Old p ω h m [0] fun j => (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ : ℤ) := fun t ht => by
    rcases central_ends E.set.legal hm ht with rfl | rfl | hneu
    · exact (old_const 0).congr (.of_forall fun j => by simp [mosaicTime, innerBefore])
    · exact hN.congr ((palm_blue E.set.ready).mono fun j hj => by simp [mosaicTime, hj.2.2])
    · exact old_num (b := true) (i := i) (t := t) ⟨⟨_, hi, .inl ⟨a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hneu, (Reach.root hi).2⟩ (.red rfl hm ht hneu)
        (.of_forall fun j => by rw [P1681.ringNum_central hi])
  refine rimC_of Z (.inr (.inl rfl)) (root_fresh Z hi (.inr rfl)) hs (.inr rfl) (back_arcs C hN (cut a (.inl rfl)) (cut b (.inr rfl)) ?_)
  filter_upwards [central_ev E hi, E.set.legal.at hi, palm_blue E.set.ready] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv hb
  obtain ⟨k1, k2, -, k3, -⟩ := central_read hi hv hp
  rw [rimB_eq h4]
  refine ⟨P656.boundary_nodup _ (disk_inj h4 h6), ?_, (inner_mono _ k2).trans hb.2.2.le, by rw [h5]; exact k3⟩
  rw [P656.boundary_length, h5, (P874.central_split _ hp).2.2.1]
end central

section ring
variable (Z : Sure p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
include Z hi hr

/-- **The inner side of a slice** on the rim of the inside. -/
theorem inner_c (hn' : Named (mosaicRequests h) n') (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e) :
    RimC p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) n' := by
  have E := Z.gen.env
  have C := old_cls Z n'
  have hh : Here p ω n' := (trace_pos E hn').mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
  obtain ⟨s, hs⟩ := ring_side E hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  have G : ∀ᶠ j in atTop, ∃ q : ℕ × ℕ × ℕ, ∃ z e runs, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e ∧ e.step = .face s runs ∧ q.1 = runs.sum ∧
      q.2.1 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ∧
      q.2.2 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ∧
      q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ q.1 ∧ (rimB (p.finite j ω) n').Nodup ∧ (rimB (p.finite j ω) n').length = q.1 ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1) = (arc (rimB (p.finite j ω) n') (fun k => (q.1 - k) % q.1)
        (if s = .left then q.2.1 else q.1 - q.2.2) (if s = .left then q.2.2 else q.1 - q.2.1)).zipIdx ∧
      innerBefore (facePanel (p.finite j ω).2.1 z e) runs.length = runs.sum := by
    filter_upwards [hb, hs, E.set.legal.at hi, trace_pos E hn'] with j ⟨z, e, h1⟩ h2 hv ⟨c, h3, h4⟩
    obtain ⟨runs, h5⟩ := h2 z e h1.1
    obtain ⟨z', e', s', runs', k1, k2, k3, k4, k5, -, k6, -⟩ := face_read hi hr hv
    cases h1.1.1.symm.trans k1.1; cases h1.1.2.symm.trans k1.2
    cases h5.symm.trans k3
    obtain ⟨-, hc⟩ := h1
    obtain ⟨c0, hc0, hc⟩ := hc
    cases h3.symm.trans hc
    have hd : (detachedCaller (p.finite j ω).2.1 c0 e).disk = e.child := P505.detachedCaller_disk _ _ _
    have hsum := ((step_lengths k1.1 k1.2).2 s runs h5).1
    have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 h5).2.1
    rw [hcut] at k4 k5 k6
    refine ⟨(runs.sum, _, _), z, e, runs, ⟨k1, c0, hc0, hc⟩, h5, rfl, rfl, rfl, inner_mono _ k4.le, (inner_mono _ k5).trans hall.le, ?_, ?_, ?_, hall⟩
    · rw [rimB_eq hc]; exact P656.boundary_nodup _ (disk_inj hc h4)
    · rw [rimB_eq hc, P656.boundary_length, hd, hsum]
    · rw [rimB_eq hc, hd]; exact k6
  obtain ⟨q, G⟩ := G.choice
  have kN : Old p ω h m n' fun j => ((q j).1 : ℤ) := by
    refine C.congr (old_rim Z hh) ?_
    filter_upwards [G, trace_pos E hn'] with j ⟨z, e, runs, _, _, _, _, _, _, _, _, h1, _⟩ ⟨c, h2, _⟩
    rw [rimLen_eq h2, ← P656.boundary_length, ← rimB_eq h2, h1]
  have cut : ∀ (t : MosaicTime) (y : ℕ → ℕ), RingCut h i r.address t → (∀ᶠ j in atTop, ∃ z e runs, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e ∧ e.step = .face s runs ∧ (q j).1 = runs.sum ∧
      y j = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m t⌋₊ ∧ innerBefore (facePanel (p.finite j ω).2.1 z e) runs.length = runs.sum) →
      Old p ω h m n' fun j => (y j : ℤ) := fun t y ht hy => by
    rcases ring_ends E.set.legal ht with rfl | rfl | ⟨ε, a, b, hr', hab, hneu⟩
    · exact (old_const 0).congr (hy.mono fun j ⟨z, e, runs, _, _, _, h4, _⟩ => by rw [h4]; simp [mosaicTime, innerBefore])
    · exact C.congr kN (hy.mono fun j ⟨z, e, runs, _, _, h3, h4, h5⟩ => by rw [h4, h3, ← h5]; simp [mosaicTime])
    · refine old_num (b := true) (i := i) (t := t) ⟨⟨_, hr', .inr ⟨_, ε, a, b, rfl⟩, by simpa [MosaicRequest.times] using hab⟩, hneu,
        .inside Z.gen.site.ready hr' (hy.mono fun j ⟨z, e, runs, h1, h2, _⟩ => ⟨z, e, h1, by rw [h2]; rfl⟩)⟩ (.inner rfl hr' hab hneu (hy.mono fun j ⟨z, e, runs, h1, h2, _, h4, _⟩ =>
          ⟨z, e, s, runs, h1, h2, by rw [h4]⟩)) ?_
      filter_upwards [hy] with j ⟨z, e, runs, h1, h2, _, h4, _⟩
      rw [h4, P1681.ringNum_chunk hr' h1.1 h2]
  have k1 := cut _ (fun j => (q j).2.1) c1 (G.mono fun j ⟨z, e, runs, h1, h2, h3, h4, _, _, _, _, _, _, h5⟩ => ⟨z, e, runs, h1, h2, h3, h4, h5⟩)
  have k2 := cut _ (fun j => (q j).2.2) c2 (G.mono fun j ⟨z, e, runs, h1, h2, h3, _, h4, _, _, _, _, _, h5⟩ => ⟨z, e, runs, h1, h2, h3, h4, h5⟩)
  refine rimC_of Z hn' ?_ ?_ (.inr rfl) (back_arcs C (N := fun j => (q j).1) (u := fun j => if s = .left then (q j).2.1 else (q j).1 - (q j).2.2)
    (w := fun j => if s = .left then (q j).2.2 else (q j).1 - (q j).2.1) kN ?_ ?_ ?_)
  · filter_upwards [G] with j ⟨z, e, runs, ⟨_, c0, _, h1⟩, h2, _⟩
    exact ⟨_, h1, by unfold detachedCaller; rw [h2]; rfl⟩
  · filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, h1, h2, h3, h4, h5, _⟩ v hv
    rw [h5] at hv
    exact arc_mem_back h4 (by split_ifs <;> omega) hv
  · by_cases h0 : s = .left
    · simpa only [h0, ite_true] using k1
    · simp only [h0, ite_false]
      refine C.congr (C.sub kN k2) ?_
      filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, h1, h2, _⟩
      omega
  · by_cases h0 : s = .left
    · simpa only [h0, ite_true] using k2
    · simp only [h0, ite_false]
      refine C.congr (C.sub kN k1) ?_
      filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, h1, h2, _⟩
      omega
  · filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, h1, h2, h3, h4, h5, _⟩
    exact ⟨h3, h4, by split_ifs <;> omega, h5⟩
end ring

end CriticalFK.P2264

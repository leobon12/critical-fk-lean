import CriticalFK.P1420Ident
import CriticalFK.P1172Plan
import CriticalFK.P491RingConvergence
import CriticalFK.P491RingTail

/-! P1420: a short slice of a ring is small (`P1172.Gap3`). Two points of one ring with outer ranks at a distance at most `s * size` are, in the limit along
an ultrafilter, on a ring which tends to a point (`P491.tail_ring_points`) or at two labels of a fixed jump (`P491.probe_fixed`), where `NodeMod` applies. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P1420
open S03 S08 S48 F14 I01 P187 P491

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {U : Ultrafilter ℕ}

/-- The points of probes on the ring of a fixed jump converge to the image of their limit rank. -/
theorem probe_limit (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    (hU : (U : Filter ℕ) ≤ atTop) {j : ℕ} {d : S05.PinchDisk S05.D}
    (hj : T.piece ω j = some d) {a : F14.Side} (hJ : IsJ (T.branch ω) d (cs a))
    (q : ∀ n, RingProbe L n) (hq : ∀ᶠ n in U, (q n).Valid hL (H n)) (hi : ∀ᶠ n in U, (q n).index = L.step j n) :
    ∃ ρ ∈ Icc (0 : ℝ) 1, Tendsto (fun n => (q n).rank) U (𝓝 ρ) ∧
      Tendsto (fun n => (q n).point) U (𝓝 (OnePoint.some (d.image ((if a = .left then 1 - ρ else ρ) * d.perimeter)) : ST3.Sphere)) := by
  obtain ⟨ρ, hρ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds
    (U.map fun n => (q n).rank) (by
      simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact hq.mono fun n hn => hn.rank)
  have hlim : Tendsto (fun n => (q n).rank) U (𝓝 ρ) := hlim
  refine ⟨ρ, hρ, hlim, ?_⟩
  have hr : ∀ᶠ n in U, (L.word n)[L.step j n]? = some (.face (q n).side (q n).runs) := by
    filter_upwards [hq, hi] with n hn he
    rw [← he]; exact hn.word
  have hp := ring_parameter_limit hL hU hj hr (hq.mono fun n hn => hn.positive)
    (fun n => (q n).k) (fun n => ringParameter (q n).bit (q n).s) hlim
  have ht := (orientedJump (piece_jordan hL.2.2.2.1 hj) a).continuous.continuousAt.tendsto.comp
    ((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp hp)
  change Tendsto (fun n => orientedJump (piece_jordan hL.2.2.2.1 hj) a ((q n).parameter : ST3.LoopCircle)) U
    (𝓝 (orientedJump (piece_jordan hL.2.2.2.1 hj) a (ρ : ST3.LoopCircle))) at ht
  rw [orientedJump_apply _ _ hρ] at ht
  exact ht.congr_dist ((probe_fixed hcap hL F H G hG hH hU hj hJ q hq hi).congr fun n => dist_comm _ _)

/-- Two labels of a jump whose distance is allowed by the modulus. -/
theorem label_near (hL : Level T ω L) {η s : ℝ} (hs : P1172.NodeMod T ω η s) {j : ℕ} {d : S05.PinchDisk S05.D}
    (hj : T.piece ω j = some d) (a : F14.Side) {ρ ρ' : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hρ' : ρ' ∈ Icc (0 : ℝ) 1)
    (h : |ρ - ρ'| * d.perimeter ≤ s) :
    dist (d.image ((if a = .left then 1 - ρ else ρ) * d.perimeter)) (d.image ((if a = .left then 1 - ρ' else ρ') * d.perimeter)) ≤ η := by
  obtain ⟨b, he, -⟩ := P489.exists_isJ hL.2.2.2.1 hj
  have hl := (hL.2.2.2.1.2.2.2.2.2.2.2.2.2.1 j d hj).2.2.2.1
  have key : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| = |ρ - ρ'| → dist (d.image (x * d.perimeter)) (d.image (y * d.perimeter)) ≤ η := by
    intro x hx y hy hxy
    rw [← hl x hx, ← hl y hy]
    refine hs.2.2 j (by rw [he]; rfl) _ _ ?_
    rw [P492.jumpSize_eq hL.2.2.2.1 hj]
    split_ifs
    · rw [hxy]; exact h
    · rw [show -x - -y = -(x - y) by ring, abs_neg, hxy]; exact h
  split_ifs
  · exact key _ ⟨by linarith [hρ.2], by linarith [hρ.1]⟩ _ ⟨by linarith [hρ'.2], by linarith [hρ'.1]⟩
      (by rw [show 1 - ρ - (1 - ρ') = -(ρ - ρ') by ring, abs_neg])
  · exact key _ hρ _ hρ' rfl

/-- The number of outer bases up to the place of the probe. -/
def cnt {n : ℕ} (q : RingProbe L n) : ℕ := R.ct (runWord q.side q.runs) true (q.k.val + 1)

/-- **Points of one ring with near ranks are near.** -/
theorem probes_near (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {η s : ℝ} (hη : 0 ≤ η) (hs : P1172.NodeMod T ω η s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ q : RingProbe L n × RingProbe L n, q.1.Valid hL (H n) → q.2.Valid hL (H n) → q.1.index = q.2.index →
      |(cnt q.1 : ℝ) - cnt q.2| ≤ s * L.size n → dist q.1.point q.2.point < 4 * η + δ := by
  by_contra hn
  obtain ⟨U, hU, hbad⟩ := ultra hn
  have hbad : ∀ᶠ n in U, ∃ q : RingProbe L n × RingProbe L n, q.1.Valid hL (H n) ∧ q.2.Valid hL (H n) ∧ q.1.index = q.2.index ∧
      |(cnt q.1 : ℝ) - cnt q.2| ≤ s * L.size n ∧ 4 * η + δ ≤ dist q.1.point q.2.point := by
    filter_upwards [hbad] with n hn
    push Not at hn
    exact hn
  obtain ⟨q, hq⟩ := pick_dep (fun n => ⟨(RingProbe.nonempty hL n).some, (RingProbe.nonempty hL n).some⟩) hbad
  obtain ⟨N, hN⟩ := tail_ring_points hcap hL F H G hG hH hδ
  by_cases hx : ∃ j, (T.piece ω j).isSome ∧ ∀ᶠ n in U, L.step j n = (q n).1.index
  · obtain ⟨j, hj, hi⟩ := hx
    obtain ⟨d, hj⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨a, _, hJ⟩ := exists_isJ hL.2.2.2.1 hj
    obtain ⟨a, rfl⟩ := exists_cs a
    obtain ⟨ρ, hρ, h1, h2⟩ := probe_limit hcap hL F H G hG hH hU hj hJ (fun n => (q n).1) (hq.mono fun n hn => hn.1) (hi.mono fun n hn => hn.symm)
    obtain ⟨ρ', hρ', h1', h2'⟩ := probe_limit hcap hL F H G hG hH hU hj hJ (fun n => (q n).2) (hq.mono fun n hn => hn.2.1)
      ((hq.and hi).mono fun n hn => hn.1.2.2.1.symm.trans hn.2.symm)
    have hr : ∀ᶠ n in U, (L.word n)[L.step j n]? = some (.face (q n).1.side (q n).1.runs) := by
      filter_upwards [hq, hi] with n hn he
      rw [he]; exact hn.1.word
    have hlen := (jump_face_limits hL hU hj hr).2.1
    have h3 : |ρ - ρ'| * d.perimeter ≤ s := by
      refine le_of_tendsto ((h1.sub h1').abs.mul hlen) ?_
      filter_upwards [hq] with n ⟨v, v', he, hc, _⟩
      have hP : (0 : ℝ) < L.size n := zero_lt_one.trans (size_one hL n)
      have hl : (0 : ℝ) < (q n).1.runs.length := by exact_mod_cast v.positive
      have hw := v'.word
      rw [← he, v.word] at hw
      obtain ⟨-, hrr⟩ := F14.Step.face.inj (Option.some.inj hw)
      have e : (q n).1.rank - (q n).2.rank = ((cnt (q n).1 : ℝ) - cnt (q n).2) / (q n).1.runs.length := by
        rw [sub_div]; nth_rewrite 2 [hrr]; rfl
      rw [e, abs_div, abs_of_pos hl, div_mul_div_cancel₀ hl.ne', div_le_iff₀ hP]
      exact hc
    have h4 := (P482.dist_coe_le _ _).trans (mul_le_mul_of_nonneg_left (label_near hL hs hj a hρ hρ' h3) (by norm_num : (0 : ℝ) ≤ 4))
    obtain ⟨n, hn, hn'⟩ := (hq.and ((h2.dist h2').eventually (gt_mem_nhds (h4.trans_lt (lt_add_of_pos_right _ hδ))))).exists
    exact (not_lt_of_ge hn.2.2.2.2) hn'
  · push Not at hx
    have hne : ∀ᶠ n in U, ∀ j ∈ Finset.range N, (T.piece ω j).isSome → L.step j n ≠ (q n).1.index := by
      rw [Filter.eventually_all_finset]
      intro j _
      by_cases hj : (T.piece ω j).isSome
      · exact (hx j hj).mono fun n hn _ => hn
      · exact .of_forall fun n h => absurd h hj
    obtain ⟨n, hn, hn', hn''⟩ := (hq.and (hne.and (hU hN))).exists
    have := hn'' _ _ hn.1 hn.2.1 hn.2.2.1 fun j hj => hn' j (Finset.mem_range.2 hj)
    linarith [hn.2.2.2.2]

/-- The base numbers of two darts of a slice differ at most by its length. -/
theorem base_near {side : F14.Side} {runs : List ℕ} {k k' lo hi : ℕ}
    (h1 : 1 ≤ R.ct (runWord side runs) true (k + 1)) (h2 : R.ct (runWord side runs) true (k + 1) ≤ runs.length)
    (h1' : 1 ≤ R.ct (runWord side runs) true (k' + 1)) (h2' : R.ct (runWord side runs) true (k' + 1) ≤ runs.length)
    (a : lo ≤ P1172.baseNumber side runs k) (b : P1172.baseNumber side runs k < hi)
    (a' : lo ≤ P1172.baseNumber side runs k') (b' : P1172.baseNumber side runs k' < hi) :
    |(R.ct (runWord side runs) true (k + 1) : ℝ) - R.ct (runWord side runs) true (k' + 1)| ≤ (hi : ℝ) - lo := by
  have e (i : ℕ) : ((runWord side runs).take i).count true = R.ct (runWord side runs) true i := List.count_eq_length_filter
  unfold P1172.baseNumber at a b a' b'
  rw [e] at a b a' b'
  have h3 : R.ct (runWord side runs) true (k + 1) + lo ≤ R.ct (runWord side runs) true (k' + 1) + hi := by split_ifs at * <;> omega
  have h4 : R.ct (runWord side runs) true (k' + 1) + lo ≤ R.ct (runWord side runs) true (k + 1) + hi := by split_ifs at * <;> omega
  have h3 : (R.ct (runWord side runs) true (k + 1) : ℝ) + lo ≤ R.ct (runWord side runs) true (k' + 1) + hi := by exact_mod_cast h3
  have h4 : (R.ct (runWord side runs) true (k' + 1) : ℝ) + lo ≤ R.ct (runWord side runs) true (k + 1) + hi := by exact_mod_cast h4
  rw [abs_le]; constructor <;> linarith

/-- **ONE LEVEL: A SHORT SLICE OF A RING IS SMALL.** -/
theorem Gap3_of : CriticalFK.P1172.Gap3 := by
  intro Ω _ T ω L hL F 𝒦 _ H G hG hH m s _ hm
  have hcap : CapSphere := P481.CapSphere_of
  have hη := P1172.rad_pos m
  filter_upwards [track_ring_flags_small hcap hL F H G hG hH hη, probes_near hcap hL F H G hG hH hη.le hm hη] with n h1 h2 B hB
  obtain ⟨l, lo, hi, hlh⟩ := hB
  intro β β' hβ hβ' z hz z' hz'
  obtain ⟨r, k, b, hr, a1, a2, hc⟩ := ring_dart hL (H n) hβ
  obtain ⟨r', k', b', hr', a1', a2', hc'⟩ := ring_dart hL (H n) hβ'
  obtain rfl := r.same_index (hr.trans hr'.symm)
  rw [id_eq] at hc hc'
  rw [hc] at hz
  rw [hc'] at hz'
  obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hz
  obtain ⟨_, ⟨p', rfl⟩, rfl⟩ := hz'
  have c := r.counts hL k
  have c' := r.counts hL k'
  have h3 := h2 (RingProbe.ofRing hL (H n) r k b 0, RingProbe.ofRing hL (H n) r k' b' 0) ⟨r, k, b, 0, rfl⟩ ⟨r, k', b', 0, rfl⟩ rfl
    ((base_near c.1 c.2.1 c'.1 c'.2.1 a1 a2 a1' a2').trans hlh)
  have f := h1 _ _ (levelTrack hL n) _ _ _ r.word k b p
    (ST1.segmentPoint (ST1.representative (H n).cap.sample.1).2 (centralFlag (r.step hL).joined (r.embedding hL) (H n) k b) 0)
  have f' := h1 _ _ (levelTrack hL n) _ _ _ r.word k' b'
    (ST1.segmentPoint (ST1.representative (H n).cap.sample.1).2 (centralFlag (r.step hL).joined (r.embedding hL) (H n) k' b') 0) p'
  have h4 := (dist_triangle4 _ _ _ _).trans_lt (add_lt_add (add_lt_add f h3) f')
  refine h4.trans_le ?_
  have e : 1 / (2 * ((m : ℝ) + 1)) = 32 * P1172.rad m := by unfold P1172.rad; field_simp; norm_num
  rw [e]; linarith

#print axioms Gap3_of
end CriticalFK.P1420

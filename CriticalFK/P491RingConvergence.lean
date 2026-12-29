import CriticalFK.P491RingProbe
import CriticalFK.P491OrientedJump

/-! Uniform cyclic comparison of the central ring belonging to a fixed jump. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P491
open S03 S08 S48 F14 I01 ST3 P187

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}
  {𝒱 : Ultrafilter ℕ}

lemma probe_fixed (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) {j : ℕ} {d : S05.PinchDisk S05.D}
    (hj : T.piece ω j = some d) {a : Side} (hJ : IsJ (T.branch ω) d (cs a))
    (q : ∀ n, RingProbe L n) (hq : ∀ᶠ n in 𝒱, (q n).Valid hL (H n))
    (hi : ∀ᶠ n in 𝒱, (q n).index = L.step j n) :
    Tendsto (fun n => dist (q n).point
      (orientedJump (piece_jordan hL.2.2.2.1 hj) a ((q n).parameter : LoopCircle))) 𝒱 (𝓝 0) := by
  obtain ⟨ρ,hρ,hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds
    (𝒱.map fun n => (q n).rank) (by
      simp only [le_principal_iff,Ultrafilter.mem_coe,Ultrafilter.mem_map]
      exact hq.mono fun n hn => hn.rank)
  have hlim : Tendsto (fun n => (q n).rank) 𝒱 (𝓝 ρ) := hlim
  have hr : ∀ᶠ n in 𝒱, (L.word n)[L.step j n]? = some (.face (q n).side (q n).runs) := by
    filter_upwards [hq,hi] with n hn he
    rw [← he]; exact hn.word
  have hc : ∀ᶠ n in 𝒱, beforeLengths (L.split n) (asSequence (L.word n)) (L.step j n) =
      some (levelLengths hL n (q n).index) := by
    filter_upwards [hq,hi] with n hn he
    rw [← he]; exact hn.lens
  have ha : ∀ᶠ n in 𝒱, OccAt (L.x n) (L.split n) (L.word n) (L.step j n+1)
      (R.outOcc (levelLengths hL n (q n).index) (q n).runs.length
        (R.ct (runWord (q n).side (q n).runs) true ((q n).k.val+1)-1) (q n).side) (q n).dart := by
    filter_upwards [hq,hi] with n hn he
    rw [← he]; exact hn.occ
  have hg := outer_label hL h𝒱 F (fun n => (H n).cap) G hG hj hJ hr hc
    (hq.mono fun n hn => hn.counts) hρ hlim (fun n => (q n).dart) ha
  have hg' := OnePoint.continuous_coe.continuousAt.tendsto.comp hg
  have hz : Tendsto (fun n => (q n).point) 𝒱
      (𝓝 (OnePoint.some (d.image ((if a = .left then 1-ρ else ρ)*d.perimeter)) : Sphere)) :=
    hg'.congr_dist ((probe_vertex_limit hcap hL F H G hG hH h𝒱 q hq).congr fun n => dist_comm _ _)
  have hp := ring_parameter_limit hL h𝒱 hj hr (hq.mono fun n hn => hn.positive)
    (fun n => (q n).k) (fun n => ringParameter (q n).bit (q n).s) hlim
  have ht := (orientedJump (piece_jordan hL.2.2.2.1 hj) a).continuous.continuousAt.tendsto.comp
    ((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp hp)
  change Tendsto (fun n => orientedJump (piece_jordan hL.2.2.2.1 hj) a
    ((q n).parameter : LoopCircle)) 𝒱
    (𝓝 (orientedJump (piece_jordan hL.2.2.2.1 hj) a (ρ : LoopCircle))) at ht
  rw [orientedJump_apply _ _ hρ] at ht
  simpa only [dist_self] using hz.dist ht

lemma fixed_ring_segments (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {j : ℕ} {d : S05.PinchDisk S05.D} (hj : T.piece ω j = some d)
    {a : Side} (hJ : IsJ (T.branch ω) d (cs a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (r : LevelRing L n), r.index = L.step j n →
      ∀ k b s, dist (r.segment hL (H n) k b s)
        (orientedJump (piece_jordan hL.2.2.2.1 hj) a
          ((RingProbe.ofRing hL (H n) r k b s).parameter : LoopCircle)) < ε := by
  by_contra hn
  obtain ⟨𝒱,h𝒱,hbad⟩ := ultra hn
  have hq : ∀ᶠ n in 𝒱, ∃ q : RingProbe L n, q.Valid hL (H n) ∧ q.index = L.step j n ∧
      ε ≤ dist q.point (orientedJump (piece_jordan hL.2.2.2.1 hj) a (q.parameter : LoopCircle)) := by
    filter_upwards [hbad] with n hn
    push Not at hn
    obtain ⟨r,hr,k,b,s,hh⟩ := hn
    exact ⟨RingProbe.ofRing hL (H n) r k b s,⟨r,k,b,s,rfl⟩,hr,hh⟩
  obtain ⟨q,hq⟩ := pick_dep (RingProbe.nonempty hL) hq
  have hz := probe_fixed hcap hL F H G hG hH h𝒱 hj hJ q
    (hq.mono fun _ hn => hn.1) (hq.mono fun _ hn => hn.2.1)
  obtain ⟨n,hn,hh⟩ := (hq.and (hz.eventually (gt_mem_nhds hε))).exists
  exact (not_lt_of_ge hn.2.2) hh

lemma fixed_ring_loop (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {j : ℕ} {d : S05.PinchDisk S05.D} (hj : T.piece ω j = some d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (r : LevelRing L n), r.index = L.step j n →
      dLoop (loopOf ((H n).tour (r.loop hL (H n)))) (loopOf (jumpTour (piece_jordan hL.2.2.2.1 hj))) < ε := by
  obtain ⟨a,_,hJ⟩ := exists_isJ hL.2.2.2.1 hj
  obtain ⟨a,rfl⟩ := exists_cs a
  filter_upwards [fixed_ring_segments hcap hL F H G hG hH hj hJ (show 0 < ε/2 by positivity)]
    with n hn r hr
  rw [← r.tour_loop,← orientedJump_loop _ a,dLoop_loopOf]
  apply (P12.frechet_le_dist _ _).trans_lt
  apply lt_of_le_of_lt ((ContinuousMap.dist_le (show 0 ≤ ε/2 by positivity)).mpr ?_) (by linarith)
  intro t
  obtain ⟨k,b,s,rfl⟩ := r.tour_surjective hL (H n) t
  rw [r.tour_segment]
  exact (hn r hr k b s).le

end CriticalFK.P491

import CriticalFK.P491Diagonal
import CriticalFK.P491Times

/-! Rings which do not represent one of finitely many jumps have small diameter. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P491
open S48 S08 S03 ST3

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

lemma probe_tail_pair (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (q q' : ∀ n, RingProbe L n)
    (hq : ∀ᶠ n in U, (q n).Valid hL (H n)) (hq' : ∀ᶠ n in U, (q' n).Valid hL (H n))
    (he : ∀ᶠ n in U, (q n).index = (q' n).index)
    (hj : ∀ j, (T.piece ω j).isSome → ∀ᶠ n in U, L.step j n ≠ (q n).index) :
    Tendsto (fun n => dist (q n).point (q' n).point) U (𝓝 0) := by
  obtain ⟨σ,hσ,ht⟩ := exists_sigma (T := T) (ω := ω) (L := L) (𝒱 := U) (fun n => (q n).index)
  have ht' : Tendsto (fun n => min (ut L n (q' n).index).toNNReal (fin T ω)) U (𝓝 σ) :=
    ht.congr' (he.mono fun n hn => by rw [hn])
  have hj' : ∀ j, (T.piece ω j).isSome → ∀ᶠ n in U, L.step j n ≠ (q' n).index := by
    intro j h
    filter_upwards [hj j h,he] with n hn hn'
    rwa [← hn']
  have hz := OnePoint.continuous_coe.continuousAt.tendsto.comp
    (probe_tail_label hL F H G hG hU q hq hj hσ ht)
  have hz' := OnePoint.continuous_coe.continuousAt.tendsto.comp
    (probe_tail_label hL F H G hG hU q' hq' hj' hσ ht')
  have hv := hz.congr_dist ((probe_vertex_limit hcap hL F H G hG hH hU q hq).congr
    fun n => dist_comm _ _)
  have hv' := hz'.congr_dist ((probe_vertex_limit hcap hL F H G hG hH hU q' hq').congr
    fun n => dist_comm _ _)
  simpa only [dist_self] using hv.dist hv'

lemma tail_ring_points (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ n in atTop, ∀ q q' : RingProbe L n,
      q.Valid hL (H n) → q'.Valid hL (H n) → q.index = q'.index →
      (∀ j < N, (T.piece ω j).isSome → L.step j n ≠ q.index) → dist q.point q'.point < ε := by
  by_contra hn
  push Not at hn
  let Q : ℕ → ∀ n, RingProbe L n × RingProbe L n → Prop := fun N n p =>
    p.1.Valid hL (H n) ∧ p.2.Valid hL (H n) ∧ p.1.index = p.2.index ∧
    (∀ j < N, (T.piece ω j).isSome → L.step j n ≠ p.1.index) ∧ ε ≤ dist p.1.point p.2.point
  have hf : ∀ N, ∃ᶠ n in atTop, ∃ p, Q N n p := by
    intro N
    apply (hn N).mono
    intro n hn
    obtain ⟨q,q',hq,hq',he,hj,hd⟩ := hn
    exact ⟨(q,q'),hq,hq',he,hj,hd⟩
  obtain ⟨U,q,hU,hq⟩ := diagonal_frequently
    (fun n => ⟨(RingProbe.nonempty hL n).some,(RingProbe.nonempty hL n).some⟩)
    (Q := Q) (fun k n p hp => ⟨hp.1,hp.2.1,hp.2.2.1,
      fun j hj => hp.2.2.2.1 j (by omega),hp.2.2.2.2⟩) hf
  have hd := probe_tail_pair hcap hL F H G hG hH hU (fun n => (q n).1) (fun n => (q n).2)
    ((hq 0).mono fun _ hn => hn.1) ((hq 0).mono fun _ hn => hn.2.1)
    ((hq 0).mono fun _ hn => hn.2.2.1)
    (fun j hj => (hq (j+1)).mono fun n hn => hn.2.2.2.1 j (by omega) hj)
  obtain ⟨n,hn,hn'⟩ := ((hq 0).and (hd.eventually (gt_mem_nhds hε))).exists
  exact (not_lt_of_ge hn.2.2.2.2) hn'

lemma tail_ring_small (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ n in atTop, ∀ r : LevelRing L n,
      (∀ j < N, (T.piece ω j).isSome → L.step j n ≠ r.index) →
      (loopOf ((H n).tour (r.loop hL (H n)))).diameter < ε := by
  obtain ⟨N,hN⟩ := tail_ring_points hcap hL F H G hG hH (show 0 < ε/2 by positivity)
  refine ⟨N,hN.mono fun n hn r hr => ?_⟩
  rw [← r.tour_loop]
  unfold Loop.diameter
  rw [trace_loopOf]
  apply lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (show 0 ≤ ε/2 by positivity) ?_) (by linarith)
  rintro _ ⟨t,rfl⟩ _ ⟨t',rfl⟩
  obtain ⟨k,b,s,rfl⟩ := r.tour_surjective hL (H n) t
  obtain ⟨k',b',s',rfl⟩ := r.tour_surjective hL (H n) t'
  rw [r.tour_segment,r.tour_segment]
  exact (hn (RingProbe.ofRing hL (H n) r k b s) (RingProbe.ofRing hL (H n) r k' b' s')
    ⟨r,k,b,s,rfl⟩ ⟨r,k',b',s',rfl⟩ rfl hr).le

end CriticalFK.P491

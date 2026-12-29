import CriticalFK.P491RingConvergence

/-! Uniform perimeter comparison for rings at a fixed jump. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P491
open S48 S08 S03 ST3 I01 F14

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

lemma fixed_face_numbers (hL : Level T ω L) {j : ℕ} {d : S05.PinchDisk S05.D}
    (hj : T.piece ω j = some d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s runs, (L.word n)[L.step j n]? = some (.face s runs) →
      d.positive = true ∧ |(runs.length : ℝ) / L.size n - d.perimeter| < ε ∧
      |(runs.sum : ℝ) / L.size n - d.perimeter| < ε := by
  by_contra hn
  obtain ⟨U,hU,hu⟩ := ultra hn
  have hb : ∀ᶠ n in U, ∃ p : Side × List ℕ,
      (L.word n)[L.step j n]? = some (.face p.1 p.2) ∧
      ¬ (d.positive = true ∧ |(p.2.length : ℝ) / L.size n - d.perimeter| < ε ∧
        |(p.2.sum : ℝ) / L.size n - d.perimeter| < ε) := by
    filter_upwards [hu] with n hn
    push Not at hn
    obtain ⟨s,r,hr,hh⟩ := hn
    exact ⟨(s,r),hr,fun h => (not_lt_of_ge (hh h.1 h.2.1)) h.2.2⟩
  obtain ⟨p,hp⟩ := pick_dep (fun _ => ⟨(.left,[])⟩) hb
  obtain ⟨hpos,hl,hs,_⟩ := jump_face_limits hL hU hj (hp.mono fun _ hn => hn.1)
  have hl' := hl.eventually (Metric.ball_mem_nhds _ hε)
  have hs' := hs.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨n,hn,hnl,hns⟩ := (hp.and (hl'.and hs')).exists
  exact hn.2 ⟨hpos,hnl,hns⟩

lemma fixed_ring_perimeters (hL : Level T ω L) (H : ∀ n, Frame (L.x n).1)
    {j : ℕ} {d : S05.PinchDisk S05.D} (hj : T.piece ω j = some d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : LevelRing L n, r.index = L.step j n →
      d.positive = true ∧
      |(bluePerimeter (ST1.representative (H n).cap.sample.1) (r.loop hL (H n)) : ℝ) /
        L.size n - d.perimeter| < ε ∧
      |(redPerimeter (ST1.representative (H n).cap.sample.1) (r.loop hL (H n)) : ℝ) /
        L.size n - d.perimeter| < ε := by
  filter_upwards [fixed_face_numbers hL hj hε] with n hn r hr
  obtain ⟨hp,hl,hs⟩ := hn r.side r.runs (hr ▸ r.word)
  have hp' := centralLoop_perimeters (r.step hL).joined (r.embedding hL) (H n) (r.step hL).zero
  rw [(runWord_count r.side r.runs).1,(runWord_count r.side r.runs).2] at hp'
  change (_ = _ ∧ _ = _) ∨ (_ = _ ∧ _ = _) at hp'
  rcases hp' with ⟨hb,hr⟩ | ⟨hb,hr⟩
  · exact ⟨hp,by simpa only [LevelRing.loop,hb] using hl,by simpa only [LevelRing.loop,hr] using hs⟩
  · exact ⟨hp,by simpa only [LevelRing.loop,hb] using hs,by simpa only [LevelRing.loop,hr] using hl⟩

lemma fixed_negative_no_ring (hL : Level T ω L) {j : ℕ} {d : S05.PinchDisk S05.D}
    (hj : T.piece ω j = some d) (hp : d.positive ≠ true) :
    ∀ᶠ n in atTop, ∀ r : LevelRing L n, r.index ≠ L.step j n := by
  filter_upwards [fixed_face_numbers hL hj one_pos] with n hn r he
  exact hp (hn r.side r.runs (he ▸ r.word)).1

lemma fixed_positive_ring (hL : Level T ω L) {j : ℕ} {d : S05.PinchDisk S05.D}
    (hj : T.piece ω j = some d) (hp : d.positive = true) :
    ∀ᶠ n in atTop, ∃ r : LevelRing L n, r.index = L.step j n := by
  filter_upwards [jump_positive_face hL hj hp] with n ⟨s,r,hr⟩
  exact ⟨⟨L.step j n,s,r,hr⟩,rfl⟩

end CriticalFK.P491

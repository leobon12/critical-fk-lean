import CriticalFK.P491LevelRings

/-! Selecting points on rings without requiring a ring at every index of a sequence. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P491
open S03 S08 S48 F14 I01 ST3

lemma ultra {Q : ℕ → Prop} (h : ¬ ∀ᶠ n in atTop, Q n) :
    ∃ 𝒱 : Ultrafilter ℕ, (𝒱 : Filter ℕ) ≤ atTop ∧ ∀ᶠ n in 𝒱, ¬ Q n := by
  have h1 : ∃ᶠ n in atTop, n ∈ {n | ¬ Q n} := not_eventually.1 h
  have h2 := frequently_mem_iff_neBot.1 h1
  exact ⟨Ultrafilter.of _, (Ultrafilter.of_le _).trans inf_le_left,
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)⟩

lemma pick_dep {α : ℕ → Type*} (ha : ∀ n, Nonempty (α n)) {𝒱 : Filter ℕ}
    {Q : ∀ n, α n → Prop} (hQ : ∀ᶠ n in 𝒱, ∃ a, Q n a) :
    ∃ a : ∀ n, α n, ∀ᶠ n in 𝒱, Q n (a n) := by
  refine ⟨fun n => if h : ∃ a, Q n a then h.choose else (ha n).some,?_⟩
  filter_upwards [hQ] with n hn
  simp only [hn,dite_true]
  exact hn.choose_spec

structure RingProbe (L : LevelData) (n : ℕ) where
  index : ℕ
  side : Side
  runs : List ℕ
  k : Fin (runWord side runs).length
  bit : Bool
  s : unitInterval
  point : Sphere
  dart : DiskDart (L.x n).1.2

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

namespace RingProbe
variable {n : ℕ}

def ofRing (hL : Level T ω L) (H : Frame (L.x n).1) (r : LevelRing L n)
    (k : Fin (runWord r.side r.runs).length) (b : Bool) (s : unitInterval) : RingProbe L n :=
  ⟨r.index,r.side,r.runs,k,b,s,r.segment hL H k b s,r.dart hL H k⟩

def Valid (hL : Level T ω L) (H : Frame (L.x n).1) (q : RingProbe L n) : Prop :=
  ∃ (r : LevelRing L n) (k : Fin (runWord r.side r.runs).length) (b : Bool) (s : unitInterval),
    q = ofRing hL H r k b s

lemma nonempty (hL : Level T ω L) (n : ℕ) : Nonempty (RingProbe L n) :=
  ⟨⟨0,.left,[0],⟨0,by decide⟩,false,0,OnePoint.some 0,
    (R.bd_exists (L.x n).1.2 (size_pos hL n) 0).choose⟩⟩

def parameter (q : RingProbe L n) : ℝ :=
  ((q.k.val : ℝ) + (ringParameter q.bit q.s).val) / (runWord q.side q.runs).length

def rank (q : RingProbe L n) : ℝ :=
  (R.ct (runWord q.side q.runs) true (q.k.val+1) : ℝ) / q.runs.length

def occurrence (hL : Level T ω L) (q : RingProbe L n) : F14.Occurrence :=
  R.outOcc (levelLengths hL n q.index) q.runs.length
    (R.ct (runWord q.side q.runs) true (q.k.val+1)-1) q.side

variable {hL : Level T ω L} {H : Frame (L.x n).1} {q : RingProbe L n}

lemma Valid.word (hq : q.Valid hL H) : (L.word n)[q.index]? = some (.face q.side q.runs) := by
  obtain ⟨r,k,b,s,rfl⟩ := hq
  exact r.word

lemma Valid.positive (hq : q.Valid hL H) : 0 < q.runs.length := by
  obtain ⟨r,k,b,s,rfl⟩ := hq
  exact (r.step hL).positive

lemma Valid.counts (hq : q.Valid hL H) :
    1 ≤ R.ct (runWord q.side q.runs) true (q.k.val+1) ∧
    R.ct (runWord q.side q.runs) true (q.k.val+1) ≤ q.runs.length ∧
    R.ct (runWord q.side q.runs) false (q.k.val+1) ≤ q.runs.sum := by
  obtain ⟨r,k,b,s,rfl⟩ := hq
  exact r.counts hL k

lemma Valid.rank (hq : q.Valid hL H) : q.rank ∈ Icc (0 : ℝ) 1 := by
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast hq.positive)).mpr (by exact_mod_cast hq.counts.2.1)⟩

lemma Valid.occ (hq : q.Valid hL H) :
    OccAt (L.x n) (L.split n) (L.word n) (q.index+1) (q.occurrence hL) q.dart := by
  obtain ⟨r,k,b,s,rfl⟩ := hq
  exact r.dart_occ hL H k

lemma Valid.lens (hq : q.Valid hL H) :
    beforeLengths (L.split n) (asSequence (L.word n)) q.index = some (levelLengths hL n q.index) :=
  (levelTrack hL n).lens (List.getElem?_eq_some_iff.mp hq.word).1.le

lemma Valid.height (hq : q.Valid hL H) :
    (levelLengths hL n q.index).get (q.occurrence hL).side ≤ (q.occurrence hL).height :=
  R.outOcc_ge _ (by have := hq.counts; omega) _

end RingProbe

lemma probe_vertex_limit (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {𝒱 : Ultrafilter ℕ} (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop)
    (q : ∀ n, RingProbe L n) (hq : ∀ᶠ n in 𝒱, (q n).Valid hL (H n)) :
    Tendsto (fun n => dist (q n).point (OnePoint.some (G n (origin (H n).cap (q n).dart)))) 𝒱 (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hq,h𝒱 (level_ring_segment_small hcap hL F H G hG hH (show 0 < ε/2 by positivity)),
    h𝒱 (hH (ε/2) (by positivity))] with n hn hn' hnH
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  obtain ⟨r,k,b,s,he⟩ := hn
  rw [he]
  dsimp only [RingProbe.ofRing]
  have hs := ((hcap _ (size_pos hL n)).2 (H n).cap (H n).exact).2.1
    (r.dart hL (H n) k) (origin_cell _ _)
  exact (dist_triangle _ ((H n).place (origin (H n).cap (r.dart hL (H n) k))) _).trans_lt
    (by linarith [hn' r k b s,hnH _ hs])

end CriticalFK.P491

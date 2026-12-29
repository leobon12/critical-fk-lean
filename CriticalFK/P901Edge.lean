import CriticalFK.P897
import CriticalFK.P898
import CriticalFK.P70FlagHausdorff

/-! P901: one primal edge of the flag sphere as a curve (injective up to its two ends, disjoint
from the other edges and from the vertices inside), and a real-variable lemma: an injective
curve which stays inside an open arc between two times at the ends runs through the arc once. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P901
open I01 P502

variable {k : ℕ} (c : ST1.F (ST4.size k))

theorem edgeTriangle_val {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (edgeTriangle t).val = (t, 0) := by
  simp [edgeTriangle, h0, h1]

theorem half_eq {d d' : DartCode} {t t' : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h0' : 0 ≤ t')
    (h1' : t' ≤ 1) (h : P897.half c d t = P897.half c d' t') :
    t = t' ∧ (t ≠ 0 → (dartOf k d).1 = (dartOf k d').1) ∧
      (t ≠ 0 → t ≠ 1 → dartOf k d = dartOf k d') := by
  have hc := P368.chain_of_eq _ h
  have ht : t = t' := by
    have := congrArg (fun p : ST1.Triangle => p.val.1) hc.1
    simpa [edgeTriangle_val h0 h1, edgeTriangle_val h0' h1'] using this
  have b0 : ST1.barycentric (edgeTriangle t) 0 = 1 - t := by
    simp [ST1.barycentric, edgeTriangle_val h0 h1]
  have b1 : ST1.barycentric (edgeTriangle t) 1 = t := by
    simp [ST1.barycentric, edgeTriangle_val h0 h1]
  refine ⟨ht, fun hz => ?_, fun hz ho => ?_⟩
  · rcases P368.vertex_or_same_edge _ (P897.edgeTriangle_side t) h with h' | h'
    · have := (P368.chain_of_eq _ h').1
      rw [this] at b1
      simp [ST1.barycentric, ST1.triangleCorner] at b1
      exact absurd b1.symm hz
    · exact h'
  · have key : ∀ s s' : ST1.Flag (ST4.size k),
        P368.Chain (ST1.representative c).1.val (edgeTriangle t) s s' → s.1 = s'.1 := by
      intro s s' hs
      induction hs with
      | rel s s' hs =>
        obtain ⟨i, hi, rfl⟩ := hs
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases hi' with rfl | rfl | rfl
        · rw [b0] at hi
          exact absurd (by linarith) ho
        · rw [b1] at hi
          exact absurd hi hz
        · simp [ST1.across]
      | refl s => rfl
      | symm s s' _ ih => exact ih.symm
      | trans s s' s'' _ _ h1 h2 => exact h1.trans h2
    exact key _ _ hc.2

theorem dart_ne_flip (d : DartCode) : dartOf k d ≠ dartOf k (flipCode d) := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [dartOf, flipCode]

theorem liftVertex_half (d : DartCode) : liftVertex c d = P897.half c d 0 := by
  rw [← liftEdge_zero, P897.liftEdge_half]
  norm_num

/-- A point of an edge which is a vertex is an end of the edge. -/
theorem edge_vertex {d d' : DartCode} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (h : liftEdge c d s = liftVertex c d') : s = 0 ∨ s = 1 := by
  rw [P897.liftEdge_half, liftVertex_half] at h
  split_ifs at h with hs
  · have := (half_eq c (by linarith) (by linarith) le_rfl zero_le_one h).1
    left; linarith
  · have := (half_eq c (by linarith) (by linarith) le_rfl zero_le_one h).1
    right; linarith

/-- The curve of an edge is injective inside, also for a loop. -/
theorem edge_inj {d : DartCode} {s s' : ℝ} (h0 : 0 < s) (h1 : s < 1) (h0' : 0 ≤ s') (h1' : s' ≤ 1)
    (h : liftEdge c d s = liftEdge c d s') : s = s' := by
  rw [P897.liftEdge_half, P897.liftEdge_half] at h
  split_ifs at h with hs hs' hs'
  · have := (half_eq c (by linarith) (by linarith) (by linarith) (by linarith) h).1
    linarith
  · have hh := half_eq c (by linarith) (by linarith) (by linarith) (by linarith) h
    have h1 := hh.1
    exact absurd (hh.2.2 (by linarith) (fun h2 => hs' (by linarith))) (dart_ne_flip d)
  · have hh := half_eq c (by linarith) (by linarith) (by linarith) (by linarith) h
    have h1 := hh.1
    exact absurd (hh.2.2 (by linarith) (fun h2 => hs (by linarith))).symm (dart_ne_flip d)
  · have := (half_eq c (by linarith) (by linarith) (by linarith) (by linarith) h).1
    linarith

/-- An inner point of an edge lies on no other edge. -/
theorem edge_common {d d' : DartCode} {s s' : ℝ} (h0 : 0 < s) (h1 : s < 1) (h0' : 0 ≤ s')
    (h1' : s' ≤ 1) (h : liftEdge c d s = liftEdge c d' s') :
    (dartOf k d).1 = (dartOf k d').1 := by
  rw [P897.liftEdge_half, P897.liftEdge_half] at h
  split_ifs at h with hs hs' hs'
  all_goals
    exact (half_eq c (by linarith) (by linarith) (by linarith) (by linarith) h).2.1 (by linarith)

/-! ### Real variable -/

section real
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem coord_continuous {g h : ℝ → X} (hg : Continuous g) (hh : Continuous h) {S : Set ℝ}
    {σ : ℝ → ℝ} (hσ : ∀ t ∈ S, σ t ∈ Ioo (0:ℝ) 1) (hgσ : ∀ t ∈ S, g t = h (σ t))
    (hinj : ∀ s ∈ Ioo (0:ℝ) 1, ∀ s' ∈ Icc (0:ℝ) 1, h s = h s' → s = s') :
    ContinuousOn σ S := by
  rw [continuousOn_iff_isClosed]
  intro F hF
  refine ⟨g ⁻¹' (h '' (Icc 0 1 ∩ F)),
    ((isCompact_Icc.inter_right hF).image hh).isClosed.preimage hg, ?_⟩
  ext t
  constructor
  · rintro ⟨ht, hS⟩
    exact ⟨⟨σ t, ⟨Ioo_subset_Icc_self (hσ t hS), ht⟩, (hgσ t hS).symm⟩, hS⟩
  · rintro ⟨⟨f, ⟨hf, hfF⟩, hft⟩, hS⟩
    refine ⟨?_, hS⟩
    have := hinj _ (hσ t hS) f hf ((hgσ t hS).symm.trans hft.symm)
    change σ t ∈ F
    rwa [this]

theorem pass_mono {g h : ℝ → X} (hg : Continuous g) (hh : Continuous h) {a b : ℝ} (hab : a < b)
    {σ : ℝ → ℝ} (hσ : ∀ t ∈ Ioo a b, σ t ∈ Ioo (0:ℝ) 1) (hgσ : ∀ t ∈ Ioo a b, g t = h (σ t))
    (hc : ContinuousOn σ (Ioo a b)) (hm : StrictMonoOn σ (Ioo a b))
    (ha : ∀ s ∈ Icc (0:ℝ) 1, h s = g a → s = 0 ∨ s = 1)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, h s = g b → s = 0 ∨ s = 1) :
    h 0 = g a ∧ h 1 = g b ∧ ∀ s ∈ Ioo (0:ℝ) 1, ∃ r ∈ Ioo a b, h s = g r := by
  have hne : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
  have hbb : BddBelow (σ '' Ioo a b) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hσ t ht).1.le⟩
  have hba : BddAbove (σ '' Ioo a b) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hσ t ht).2.le⟩
  obtain ⟨m, hmm⟩ := hne
  have hL := hm.monotoneOn.tendsto_nhdsWithin_Ioo_right ⟨m, hmm⟩ hbb
  have hR := hm.monotoneOn.tendsto_nhdsWithin_Ioo_left ⟨m, hmm⟩ hba
  set L := sInf (σ '' Ioo a b)
  set R := sSup (σ '' Ioo a b)
  have hLm : L ≤ σ m := csInf_le hbb ⟨m, hmm, rfl⟩
  have hmR : σ m ≤ R := le_csSup hba ⟨m, hmm, rfl⟩
  have hL0 : 0 ≤ L := le_csInf ⟨_, m, hmm, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact (hσ t ht).1.le)
  have hR1 : R ≤ 1 := csSup_le ⟨_, m, hmm, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact (hσ t ht).2.le)
  have hσm := hσ m hmm
  have eL : h L = g a := by
    have : Ioo a b ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
    refine tendsto_nhds_unique ((hh.tendsto L).comp hL) ?_
    refine (hg.continuousWithinAt (s := Ioi a) (x := a)).tendsto.congr' ?_
    filter_upwards [this] with t ht using hgσ t ht
  have eR : h R = g b := by
    have : Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
    refine tendsto_nhds_unique ((hh.tendsto R).comp hR) ?_
    refine (hg.continuousWithinAt (s := Iio b) (x := b)).tendsto.congr' ?_
    filter_upwards [this] with t ht using hgσ t ht
  have L0 : L = 0 := (ha L ⟨hL0, by linarith [hσm.2]⟩ eL).resolve_right (by linarith [hσm.2])
  have R1 : R = 1 := (hb R ⟨by linarith [hσm.1], hR1⟩ eR).resolve_left (by linarith [hσm.1])
  refine ⟨L0 ▸ eL, R1 ▸ eR, fun s hs => ?_⟩
  obtain ⟨_, ⟨r1, hr1, rfl⟩, h1⟩ := exists_lt_of_csInf_lt (s := σ '' Ioo a b) ⟨_, m, hmm, rfl⟩
    (L0.trans_lt hs.1)
  obtain ⟨_, ⟨r2, hr2, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (s := σ '' Ioo a b) ⟨_, m, hmm, rfl⟩
    (hs.2.trans_eq R1.symm)
  obtain ⟨r, hr, hrs⟩ := isPreconnected_Ioo.intermediate_value hr1 hr2 hc ⟨h1.le, h2.le⟩
  exact ⟨r, hr, by rw [hgσ r hr, hrs]⟩

theorem pass {g h : ℝ → X} (hg : Continuous g) (hh : Continuous h) {a b : ℝ} (hab : a < b)
    (hgi : InjOn g (Ioo a b)) (hgh : ∀ t ∈ Ioo a b, ∃ s ∈ Ioo (0:ℝ) 1, g t = h s)
    (hinj : ∀ s ∈ Ioo (0:ℝ) 1, ∀ s' ∈ Icc (0:ℝ) 1, h s = h s' → s = s')
    (ha : ∀ s ∈ Icc (0:ℝ) 1, h s = g a → s = 0 ∨ s = 1)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, h s = g b → s = 0 ∨ s = 1) :
    (h 0 = g a ∧ h 1 = g b ∨ h 1 = g a ∧ h 0 = g b) ∧
      ∀ s ∈ Ioo (0:ℝ) 1, ∃ r ∈ Ioo a b, h s = g r := by
  choose! σ hσ hgσ using hgh
  have hc := coord_continuous hg hh hσ hgσ hinj
  have hi : InjOn σ (Ioo a b) := fun s hs t ht hst =>
    hgi hs ht (by rw [hgσ s hs, hgσ t ht, hst])
  rcases hc.strictMonoOn_of_injOn_Ioo hab hi with hm | hm
  · obtain ⟨h1, h2, h3⟩ := pass_mono hg hh hab hσ hgσ hc hm ha hb
    exact ⟨.inl ⟨h1, h2⟩, h3⟩
  · have flip : ∀ s ∈ Icc (0:ℝ) 1, 1 - s ∈ Icc (0:ℝ) 1 := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨h1, h2, h3⟩ := pass_mono (h := fun s => h (1-s)) (σ := fun t => 1 - σ t) hg
      (hh.comp (continuous_const.sub continuous_id)) hab
      (fun t ht => ⟨by linarith [(hσ t ht).2], by linarith [(hσ t ht).1]⟩)
      (fun t ht => by simpa using hgσ t ht) (continuousOn_const.sub hc)
      (fun s hs t ht hst => by have := hm hs ht hst; change 1 - σ s < 1 - σ t; linarith)
      (fun s hs h => by rcases ha _ (flip s hs) h with h | h <;> [right; left] <;> linarith)
      (fun s hs h => by rcases hb _ (flip s hs) h with h | h <;> [right; left] <;> linarith)
    refine ⟨.inr ⟨by simpa using h1, by simpa using h2⟩, fun s hs => ?_⟩
    simpa using h3 (1-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- A closed curve does not fit injectively into an open arc. -/
theorem no_loop {g h : ℝ → X} (hg : Continuous g) (hh : Continuous h)
    (h01 : g 0 = g 1) (hgi : InjOn g (Ico 0 1))
    (hgh : ∀ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Ioo (0:ℝ) 1, g t = h s)
    (hinj : ∀ s ∈ Ioo (0:ℝ) 1, ∀ s' ∈ Icc (0:ℝ) 1, h s = h s' → s = s') : False := by
  choose! σ hσ hgσ using hgh
  have hc := coord_continuous hg hh hσ hgσ hinj
  have hi : InjOn σ (Ico 0 1) := fun s hs t ht hst =>
    hgi hs ht (by rw [hgσ s (Ico_subset_Icc_self hs), hgσ t (Ico_subset_Icc_self ht), hst])
  have h1 : σ 1 = σ 0 := hinj _ (hσ 1 (by simp)) _ (Ioo_subset_Icc_self (hσ 0 (by simp)))
    (by rw [← hgσ 1 (by simp), ← hgσ 0 (by simp), h01])
  have hne : σ 0 ≠ σ (1/2) := fun h => by
    have := hi (by simp) (by norm_num) h
    norm_num at this
  have c1 : ContinuousOn σ (uIcc 0 (1/2)) := hc.mono (by
    rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right (by norm_num))
  have c2 : ContinuousOn σ (uIcc 1 (1/2)) := hc.mono (by
    rw [uIcc_of_ge (by norm_num)]; exact Icc_subset_Icc_left (by norm_num))
  let y := (σ 0 + σ (1/2)) / 2
  have hy : y ∈ uIcc (σ 0) (σ (1/2)) := by
    rw [mem_uIcc]
    rcases le_total (σ 0) (σ (1/2)) with h | h
    · left; constructor <;> simp only [y] <;> linarith
    · right; constructor <;> simp only [y] <;> linarith
  have y0 : y ≠ σ 0 := fun h => hne (by simp only [y] at h; linarith)
  have y1 : y ≠ σ (1/2) := fun h => hne (by simp only [y] at h; linarith)
  obtain ⟨r, hr, hry⟩ := intermediate_value_uIcc c1 hy
  obtain ⟨r', hr', hry'⟩ := intermediate_value_uIcc c2 (h1.symm ▸ hy)
  rw [uIcc_of_le (by norm_num)] at hr
  rw [uIcc_of_ge (by norm_num)] at hr'
  have r1 : r' ≠ 1 := fun h => y0 (by rw [← hry', h, h1])
  have r2 : r ≠ 1/2 := fun h => y1 (by rw [← hry, h])
  have := hi ⟨hr.1, by linarith [hr.2]⟩ ⟨by linarith [hr'.1], lt_of_le_of_ne hr'.2 r1⟩
    (hry.trans hry'.symm)
  exact r2 (le_antisymm hr.2 (this ▸ hr'.1))

end real
end CriticalFK.P901

import CriticalFK.S48DefsFan
import CriticalFK.P492NearMono

/-! P914: nearness passes from one array of seeds to another one with the same finite readout,
with a slightly larger tolerance. The frame is never changed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P914
open S48

theorem pathNearLate_mono {ε δ : ℝ} (hεδ : ε ≤ δ) {k : ℕ} {b w v}
    (h : PathNearLate ε k b w v) : PathNearLate δ k b w v := by
  obtain ⟨⟨t, h1, h2, h3, l, h4, h5⟩, h6⟩ := h
  exact ⟨⟨t, h1, h2.trans_le hεδ, h3.trans_le hεδ, l,
    fun s hs => ⟨(h4 s hs).1.trans_le hεδ, (h4 s hs).2.trans_le hεδ⟩,
    fun i c hi hc => (h5 i c hi hc).trans_le (mul_le_mul_of_nonneg_right hεδ (Nat.cast_nonneg k))⟩,
    h6.trans_le hεδ⟩

/-- The two arrays give the same finite readout of the caller `c`, and numbers within `η`. -/
def SameNumbers {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (u u' : I01.Seeds) (N : ℕ) (η : ℝ)
    (c : I01.FanCaller (ST1.representative J.sample.1)) : Prop :=
  I01.callerDirection (seeded J u) c = I01.callerDirection (seeded J u') c ∧
  |I01.sourceSeed u c.disk.key - I01.sourceSeed u' c.disk.key| ≤ η ∧
  (∀ j < N, |I01.targetSeed u c.poolKey j - I01.targetSeed u' c.poolKey j| ≤ η) ∧
  (∀ j < N, c.targetAt (seeded J u) j = c.targetAt (seeded J u') j) ∧
  callerSplit (seeded J u) c = callerSplit (seeded J u') c ∧
  callerSteps (seeded J u) c = callerSteps (seeded J u') c

/-- The same callers at all addresses of length `≤ d` with labels `< N`. -/
def Agree {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (u u' : I01.Seeds) (w : Option (ℕ × ℕ))
    (d N : ℕ) (η : ℝ) : Prop :=
  ∀ a : List ℕ, a.length ≤ d → (∀ i ∈ a, i < N) → fanFrom J u w a = fanFrom J u' w a ∧
    ∀ c, fanFrom J u w a = some c → SameNumbers J u u' N η c

theorem SameNumbers.symm {D : S08.Filling} {J : I01.JoinedDisk D.1 D.2} {u u' : I01.Seeds} {N : ℕ} {η : ℝ}
    {c : I01.FanCaller (ST1.representative J.sample.1)} (h : SameNumbers J u u' N η c) : SameNumbers J u' u N η c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1.symm, by rwa [abs_sub_comm], fun j hj => by rw [abs_sub_comm]; exact h3 j hj,
    fun j hj => (h4 j hj).symm, h5.symm, h6.symm⟩

theorem Agree.symm {D : S08.Filling} {J : I01.JoinedDisk D.1 D.2} {u u' : I01.Seeds} {w} {d N : ℕ} {η : ℝ}
    (h : Agree J u u' w d N η) : Agree J u' u w d N η := fun a ha hl =>
  ⟨(h a ha hl).1.symm, fun c hc => ((h a ha hl).2 c ((h a ha hl).1.trans hc)).symm⟩

theorem agree_self {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (u : I01.Seeds) (w) (d N : ℕ) :
    Agree J u u w d N 0 := fun _ _ _ => ⟨rfl, fun _ _ => ⟨rfl, by simp, by simp, fun _ _ => rfl, rfl, rfl⟩⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem close {ε η δ s t m : ℝ} (h : |s - m| < ε) (h' : |s - t| ≤ η) (hd : ε + η ≤ δ) : |t - m| < δ := by
  have h1 : |t - m| ≤ |s - t| + |s - m| := by
    have := abs_sub_le t s m
    rwa [abs_sub_comm t s] at this
  linarith

theorem callerNear_transfer {D : S08.Filling} {J : I01.JoinedDisk D.1 D.2} {u u' : I01.Seeds} {N : ℕ}
    {ε η δ P unit r : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) (hd : ε + η ≤ δ) (hN : 1 / ε ≤ N)
    {place : ST1.FlagSphere (ST1.representative J.sample.1).1.val → ST3.Sphere} {emb : ℂ → ST3.Sphere}
    {c : I01.FanCaller (ST1.representative J.sample.1)} {z : Z} {a : List ℕ} {p q : Prop} (hqp : q → p)
    (hs : SameNumbers J u u' N η c)
    (h : CallerNear Φ ε P unit r (seeded J u) place emb c z a p) :
    CallerNear Φ δ P unit r (seeded J u') place emb c z a q := by
  have hεδ : ε ≤ δ := by linarith
  have hj : ∀ j : ℕ, (j : ℝ) < 1 / δ → (j : ℝ) < 1 / ε :=
    fun j hj => hj.trans_le (one_div_le_one_div_of_le hε hεδ)
  have hjN : ∀ j : ℕ, (j : ℝ) < 1 / δ → j < N := fun j h => by exact_mod_cast (hj j h).trans_le hN
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1.trans_le hεδ, h2.trans_le hεδ, fun x hx => ?_, h4, h5, fun ha => s1.symm.trans (h6 ha),
    close h7 s2 hd, fun j h => close (h8 j (hj j h)) (s3 j (hjN j h)) hd, fun j h hb => ?_, fun hq => ?_⟩
  · obtain ⟨v, hv, h⟩ := h3 x hx
    exact ⟨v, hv, h.trans_le hεδ⟩
  · obtain ⟨t, ht, h'⟩ := h9 j (hj j h) hb
    refine ⟨t, (s4 j (hjN j h)).symm.trans ht, ?_⟩
    split_ifs at h' ⊢ with hi
    · exact ⟨h'.1, h'.2.trans_le hεδ⟩
    · exact h'
  · rw [← s5, ← s6]
    exact pathNearLate_mono hεδ (h10 (hqp hq))

theorem callersNear_transfer {D : S08.Filling} {u u' : I01.Seeds} {w : Option (ℕ × ℕ)} {d e N : ℕ} {ε η δ : ℝ}
    (hε : 0 < ε) (hη : 0 ≤ η) (hd : ε + η ≤ δ) (hN : 1 / ε ≤ N) (hed : e ≤ d) {F : Frame D} {z : Z}
    (hs : Agree F.cap u u' w e N η) (h : CallersNear Φ w d ε (D, u) F z) : CallersNear Φ w e δ (D, u') F z := by
  have hεδ : ε ≤ δ := by linarith
  intro a ha hl
  have hl' : ∀ i ∈ a, (i : ℝ) < 1 / ε := fun i hi => (hl i hi).trans_le (one_div_le_one_div_of_le hε hεδ)
  obtain ⟨c, hc, hn⟩ := h a (ha.trans hed) hl'
  obtain ⟨g1, g2⟩ := hs a ha fun i hi => by exact_mod_cast (hl' i hi).trans_le hN
  exact ⟨c, g1.symm.trans hc, callerNear_transfer hε hη hd hN (fun h => h.trans_le hed) (g2 c hc) hn⟩

theorem spatialNear_family {D : S08.Filling} {F : Frame D} {y : LoopDisk} {ε : ℝ} {K K' : Set (Set ℂ)}
    (hK : ∀ S, InsideOne ε K S → InsideOne ε K' S) (h : SpatialNear ε K F y) : SpatialNear ε K' F y := by
  obtain ⟨h1, h2, A, B, e, h3, h4, h5, h6⟩ := h
  exact ⟨h1, fun t => (h2 t).imp id (hK _), A, B, e, h3, h4, fun i hi hc => (h5 i hi hc).imp id (hK _),
    fun j hj => (h6 j hj).imp id (hK _)⟩

theorem areaNear_mono {D : S08.Filling} {F : Frame D} {y : LoopDisk} {ε δ : ℝ} (hεδ : ε ≤ δ)
    (h : AreaNear ε ∅ F y) : AreaNear δ ∅ F y := by
  intro S hS
  have := h S hS
  simp only [image_empty, Metric.thickening_empty, sdiff_empty] at this ⊢
  exact this.trans (add_le_add (measure_mono (Metric.thickening_mono hεδ S)) (ENNReal.ofReal_le_ofReal hεδ))

theorem fanNear_transfer {D : S08.Filling} {u u' : I01.Seeds} {w : Option (ℕ × ℕ)} {d N : ℕ} {ε η δ : ℝ}
    (hε : 0 < ε) (hη : 0 ≤ η) (hd : ε + η ≤ δ) (hN : 1 / ε ≤ N) {z : Z}
    (hs : ∀ J, I01.joinedDisk D.2 = some J → Agree J u u' w d N η) (h : FanNear Φ w d ε (D, u) z) :
    FanNear Φ w d δ (D, u') z := by
  obtain ⟨F, hF, h1, h2⟩ := h
  exact ⟨F, hF, P492.spatialNear_mono (by linarith) h1, callersNear_transfer hε hη hd hN le_rfl (hs _ hF) h2⟩

theorem fanFull_transfer {D : S08.Filling} {u u' : I01.Seeds} {d N : ℕ} {ε η δ : ℝ}
    (hε : 0 < ε) (hη : 0 ≤ η) (hd : ε + η ≤ δ) (hN : 1 / ε ≤ N) {z : Z}
    (hs : ∀ J, I01.joinedDisk D.2 = some J → Agree J u u' none d N η) (h : FanFull Φ d ε (D, u) z) :
    FanFull Φ d δ (D, u') z := by
  obtain ⟨F, hF, h1, h2, h3⟩ := h
  exact ⟨F, hF, P492.spatialNear_mono (by linarith) h1, areaNear_mono (by linarith) h2,
    callersNear_transfer hε hη hd hN le_rfl (hs _ hF) h3⟩

#print axioms fanNear_transfer
#print axioms fanFull_transfer
end CriticalFK.P914

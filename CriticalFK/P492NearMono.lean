import CriticalFK.P492Geometry

/-! Increasing the tolerance and decreasing the observed depth. The tolerance
lemma uses the actual jump perimeters from `StepGeometry`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P492
open S48

theorem insideOne_mono {ε δ : ℝ} (hεδ : ε ≤ δ)
    {K : Set (Set ℂ)} {S : Set ST3.Sphere} (h : InsideOne ε K S) : InsideOne δ K S := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun z hz => (h z hz).imp fun _ hu => ⟨hu.1, hu.2.trans_le hεδ⟩⟩

theorem spatialNear_mono {D : S08.Filling} {F : Frame D} {y : LoopDisk}
    {ε δ : ℝ} {K : Set (Set ℂ)} (hεδ : ε ≤ δ)
    (h : SpatialNear ε K F y) : SpatialNear δ K F y := by
  refine ⟨fun i s t ht p hp => (h.1 i s t ht p hp).trans_le hεδ, ?_, ?_⟩
  · intro t
    rcases h.2.1 t with ht | ht
    · exact .inl (fun p q hp hq => (ht p q hp hq).trans_le hεδ)
    · exact .inr (insideOne_mono hεδ ht)
  · obtain ⟨A, B, e, h0, h1, h2, h3⟩ := h.2.2
    exact ⟨A, B, e, h0,
      fun i => ⟨(h1 i).1.trans_le hεδ, (h1 i).2.1.trans_le hεδ,
        (h1 i).2.2.trans_le hεδ⟩,
      fun i hi hs => (h2 i hi hs).imp (fun h => h.trans_le hεδ) (insideOne_mono hεδ),
      fun j hj => (h3 j hj).imp (fun h => h.trans_le hεδ) (insideOne_mono hεδ)⟩

theorem pathNear_mono {ε δ : ℝ} (hεδ : ε ≤ δ) {k b w v}
    (h : PathNear ε k b w v) : PathNear δ k b w v := by
  obtain ⟨t, ht, h1, h2, l, h3⟩ := h
  exact ⟨t, ht, h1.trans_le hεδ, h2.trans_le hεδ, l,
    fun s hs => ⟨(h3 s hs).1.trans_le hεδ, (h3 s hs).2.trans_le hεδ⟩⟩

theorem jumpNear_mono {ε δ : ℝ} (hεδ : ε ≤ δ) {k b w i v t a}
    (h : JumpNear ε k b w i v t a) : JumpNear δ k b w i v t a := by
  obtain ⟨s, c, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨s, c, h0, h1, h2, h3, h4.trans_le hεδ, h5.trans_le hεδ,
    h6.trans_le hεδ, h7.trans_le hεδ, ?_⟩
  cases s with
  | bridge a i => trivial
  | face a r =>
    rintro ⟨i, hi, hd⟩
    exact h8 ⟨i, hi, hεδ.trans_lt hd⟩

theorem run_child_perimeter {D : S08.Filling} {E : Piece D} {b w l}
    (hr : Run D E b w l) {i : ℕ} {s : F14.Step} {P : Piece D}
    (hw : w[i]? = some s) (hP : l[i]? = some P) : P.filling.1 = s.child := by
  induction hr generalizing i with
  | stop E b hb => simp at hw
  | step U b c a w l C E hU hc hC ha hr ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hw hP
      subst s; subst P; exact hC
    | succ i =>
      simp only [List.getElem?_cons_succ] at hw hP
      exact ih hw hP

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

theorem treeNear_mono {ε δ : ℝ} (hεδ : ε ≤ δ) {d : ℕ} {x : FDisk}
    {cell : S03.DiskDart x.1.2 → Set ST3.Sphere} {ω : Ω} {view : ℂ → ℂ}
    (hG : Her T d ω) (h : TreeNear T ε d x cell ω view) :
    TreeNear T δ d x cell ω view := by
  induction d generalizing x ω view with
  | zero =>
    exact ⟨h.1.trans_le hεδ, fun a z hz => (h.2 a z hz).imp
      fun u hu => ⟨hu.1, hu.2.trans_le hεδ⟩⟩
  | succ d ih =>
    obtain ⟨hroot, b, w, l, he, hpath, m, hm, hj, hsmall, hchild⟩ := h
    let inc : {j : ℕ // ∃ c, T.piece ω j = some c ∧ δ ≤ c.perimeter} →
        {j : ℕ // ∃ c, T.piece ω j = some c ∧ ε ≤ c.perimeter} :=
      fun j => ⟨j.val, j.property.imp fun c hc => ⟨hc.1, hεδ.trans hc.2⟩⟩
    have hi : Function.Injective inc := fun a b h => Subtype.ext (show a.val = b.val from congrArg (fun z => z.val) h)
    refine ⟨⟨hroot.1.trans_le hεδ, fun a z hz => (hroot.2 a z hz).imp
      fun u hu => ⟨hu.1, hu.2.trans_le hεδ⟩⟩,
      b, w, l, he, pathNear_mono hεδ hpath, m ∘ inc, hm.comp hi,
      fun j c hc => (hj (inc j) c hc).imp fun a ha =>
        ⟨ha.1, jumpNear_mono hεδ ha.2⟩, ?_, ?_⟩
    · intro i P hP hmiss
      by_cases hh : ∃ j, m j = i
      · obtain ⟨j, rfl⟩ := hh
        obtain ⟨c, hc, hp⟩ := j.property
        have hlt : c.perimeter < δ := by
          by_contra! hδ
          exact hmiss ⟨j.val, c, hc, hδ⟩ (congrArg m (Subtype.ext rfl))
        obtain ⟨a, ha, s, before, hs, hb, hside, hsign, ht, hinc, hper, hrest⟩ := hj j c hc
        have hsize := run_child_perimeter he.2.2.1 hs hP
        have hper' := (abs_lt.1 hper).2
        rw [← hsize, ← piece_side_perimeter hG.1 hc ha] at hper'
        linarith
      · exact (hsmall i P hP (by simpa using hh)).trans_le (by linarith)
    · intro j
      obtain ⟨P, hP, hPnear⟩ := hchild (inc j)
      exact ⟨P, hP, fun c hc => (hPnear.1 c hc).trans_le hεδ, ih (hG.2 j.val) hPnear.2⟩

theorem near_mono {ε δ : ℝ} (hεδ : ε ≤ δ) {d : ℕ} {x : FDisk} {ω : Ω}
    (hG : Her T d ω) (h : Near T d ε x ω) : Near T d δ x ω := by
  obtain ⟨F, hs, ht⟩ := h
  exact ⟨F, spatialNear_mono hεδ hs, treeNear_mono hεδ hG ht⟩

theorem treeNear_depth {ε : ℝ} {d e : ℕ} (hed : e ≤ d) {x : FDisk}
    {cell : S03.DiskDart x.1.2 → Set ST3.Sphere} {ω : Ω} {view : ℂ → ℂ}
    (h : TreeNear T ε d x cell ω view) : TreeNear T ε e x cell ω view := by
  induction d generalizing e x ω view with
  | zero =>
    have : e = 0 := by omega
    subst e
    exact h
  | succ d ih =>
    cases e with
    | zero => exact h.1
    | succ e =>
      obtain ⟨h0, b, w, l, he, hp, m, hm, hj, hs, hk⟩ := h
      refine ⟨h0, b, w, l, he, hp, m, hm, hj, hs, fun j => ?_⟩
      obtain ⟨P, hP, hnear⟩ := hk j
      exact ⟨P, hP, hnear.1, ih (e := e) (by omega) hnear.2⟩

#print axioms treeNear_mono
end CriticalFK.P492

import CriticalFK.P1315Decode
import CriticalFK.P552Plan

/-! P1315: the finite extremal-length decoder (`P552.Gap5`), from the continuity of extremal length along
increasing families of curves. -/
noncomputable section
open Set Topology Filter MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1315
open ST1

/-- Ziemer's continuity, in the form of `P535.extremalLength_iUnion`. -/
def Increasing : Prop := ∀ Γ : ℕ → Set (S15.Curve ST1.Sphere), Monotone Γ →
  S15.extremalLength S15.roundArea (⋃ n, Γ n) = ⨅ n, S15.extremalLength S15.roundArea (Γ n)

/-- `C r` is the coordinate change of the realization `r` for some conformal uniformization. -/
def Coordinates (C : I01.ChartRealization → ST1.Sphere ≃ₜ ST1.Sphere) : Prop :=
  ∀ r : I01.ChartRealization, ∃ u : FlagSphere (mp r).1.val ≃ₜ ST1.Sphere,
    IsConformalUniformization (mp r).1.val u ∧ ∀ y, (C r).symm y = r.placement (u.symm y)

/-- `I01.buffered` with the coordinate change as a parameter. -/
def bufferedBy (C : I01.ChartRealization → ST1.Sphere ≃ₜ ST1.Sphere)
    (K : Set ST1.Sphere) (r : I01.ChartRealization) (k : ℕ) : ℝ≥0∞ :=
  let t := I01.tests k.unpair.1 k.unpair.2.unpair.1
  if closure t.confinement ⊆ K then
    if k.unpair.2.unpair.2 = 0 then
      ⨅ w : {w : I01.WalkCode // w.Valid r.sample.2.1 ∧
        t.Reads (fun s => r.placement (I01.walkSpherePoint r.sample.2.1 w s))},
        (w.val.steps.length : ℝ≥0∞)
    else S15.extremalLength S15.roundArea
      {γ | t.Accepts (S12.curveRead ((⟨(C r).symm, (C r).symm.continuous⟩ :
        C(ST1.Sphere,ST1.Sphere)).comp γ))}
  else 0

/-- The text of `P552.Gap5` with the coordinate change as a parameter. -/
def Gap5For (C : I01.ChartRealization → ST1.Sphere ≃ₜ ST1.Sphere) : Prop :=
  ∀ B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
    ∀ c : I01.FiniteChartCode, c.Compilable →
      ∃ read : P552.Decoder c, Measurable read ∧
        ∀ r : I01.ChartRealization, c.Realized r.sample r.scale r.marks →
          P552.InnerCovered c (I01.chartBuffers buffers c).inner r →
          ∀ b k, ¬ P552.primalIndex k →
            read (P552.decoderInput c r) b k =
              bufferedBy C ((I01.chartBuffers buffers c).inner b) r k

theorem buffered_eq : I01.buffered = bufferedBy I01.ChartRealization.coordinate := rfl

theorem Gap5For_coordinate : Gap5For I01.ChartRealization.coordinate = P552.Gap5 := rfl

variable (c : I01.FiniteChartCode) (b : Fin c.blocks)

theorem covered {K : Fin c.blocks → Set ST1.Sphere} {r : I01.ChartRealization}
    (hr : P552.InnerCovered c K r) {U : Set ST1.Sphere} (hU : U ⊆ K b)
    (f : ST1.Flag (ST4.size r.sample.1))
    (hf : (range (flagInclusion (mp r).1.val f) ∩ r.placement ⁻¹' U).Nonempty) :
    ∃ j : Pos, pres b (P552.decoderInput c r) j = true ∧ flg c b r j = f := by
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hf
  obtain ⟨i, hi, piece, hpiece, a, ha, hfa⟩ := hr b f ⟨_, ⟨p, rfl⟩, hU hp⟩
  obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.1 hi
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 ha
  have hL : lists c b r i0 = piece.sides := by unfold lists; simp only [hi0, hpiece]
  have hpr : ∀ s, pres b (P552.decoderInput c r) (i0, l, s) = true := fun s =>
    (pres_iff c b r _).2 (by
      change l < (lists c b r i0).length
      rw [hL]; exact (List.getElem?_eq_some_iff.1 hl).1)
  have hfl : ∀ s, flg c b r (i0, l, s) = I01.sideFlag (mp r) s a := fun s => by
    unfold flg; simp only [hL, hl]
  rcases hfa with h | h
  · exact ⟨(i0, l, false), hpr _, (hfl _).trans h.symm⟩
  · exact ⟨(i0, l, true), hpr _, (hfl _).trans h.symm⟩

/-- One test: a Borel reader. -/
theorem read_one (hz : Increasing) {C : I01.ChartRealization → ST1.Sphere ≃ₜ ST1.Sphere}
    (hC : Coordinates C) (K : Fin c.blocks → Set ST1.Sphere) (q k : ℕ)
    (hK : closure (I01.tests q k).confinement ⊆ K b) :
    ∃ g : P552.DecoderInput c → ℝ≥0∞, Measurable g ∧ ∀ r, P552.InnerCovered c K r →
      g (P552.decoderInput c r) = S15.extremalLength S15.roundArea
        {γ | (I01.tests q k).Accepts (S12.curveRead ((⟨(C r).symm, (C r).symm.continuous⟩ :
          C(ST1.Sphere,ST1.Sphere)).comp γ))} := by
  set t := I01.tests q k with ht
  have hto := P502.tests_open q k
  let V := {r : I01.ChartRealization // P552.InnerCovered c K r}
  let D : V → P552.DecoderInput c := fun r => P552.decoderInput c r.1
  let val : V → ℝ≥0∞ := fun r => S15.extremalLength S15.roundArea
    {γ | t.Accepts (S12.curveRead ((⟨(C r.1).symm, (C r.1).symm.continuous⟩ :
      C(ST1.Sphere,ST1.Sphere)).comp γ))}
  suffices h : Measurable[MeasurableSpace.comap D inferInstance] val by
    obtain ⟨g, hg, he⟩ := h.exists_eq_measurable_comp
    exact ⟨g, hg, fun r hr => (congrFun he ⟨r, hr⟩).symm⟩
  let _ : MeasurableSpace V := MeasurableSpace.comap D inferInstance
  have hD : Measurable D := comap_measurable D
  have hkD : Measurable fun v => key b (D v) := (measurable_key c b).comp hD
  -- the value on one class of incidences
  have hone : ∀ ρ : V, ∃ G : {v : V // key b (D v) = key b (D ρ)} → ℝ≥0∞, Measurable G ∧
      ∀ v, G v = val v.1 := by
    intro ρ
    let J := {j : Pos // pres b (D ρ) j = true}
    have : Finite J := (pres_finite c b ρ.1).to_subtype
    let T := {v : V // key b (D v) = key b (D ρ)}
    have hpr : ∀ v : T, ∀ j : J, pres b (D v.1) j.1 = true := fun v j =>
      (congrFun (congrArg Prod.fst v.2) j.1).trans j.2
    let Ψ : T → C(J × ST1.Triangle, ST1.Sphere) := fun v =>
      places (fun j : J => flg c b v.1.1 j.1) v.1.1.placement
    have hΨ : Measurable Ψ := by
      rw [ContinuousMap.measurable_iff_eval]
      rintro ⟨j, p⟩
      have : (fun v : T => Ψ v (j, p)) = fun v => place b (D v.1) j.1 p := by
        funext v; exact (place_eq c b v.1.1 j.1 (hpr v j) p).symm
      rw [this]
      exact (measurable_place c b j.1 p).comp (hD.comp measurable_subtype_coe)
    obtain ⟨u', hu', -⟩ := hC ρ.1
    let pl := places (fun j : J => flg c b ρ.1 j.1) u'
    let R := u' '' region (mp ρ.1).1.val (fun j : J => flg c b ρ.1 j.1)
    have hcap : Measurable fun Φ : C(J × ST1.Triangle, ST1.Sphere) =>
        S15.extremalLength S15.roundArea (Fam t pl R Φ) :=
      capacity_measurable (fun _ _ h => P30.extremalLength_anti _ h) hz
        (fam_open t hto.1 hto.2.1 hto.2.2 pl.continuous R)
    refine ⟨fun v => S15.extremalLength S15.roundArea (Fam t pl R (Ψ v)), hcap.comp hΨ, fun v => ?_⟩
    obtain ⟨u, hu, huc⟩ := hC v.1.1
    have e := value_eq (keeps_of_key c b v.2 (fun j : J => j.1) (hpr v))
      (keeps_of_key c b v.2.symm (fun j : J => j.1) fun j => j.2) u hu u' hu' v.1.1.placement t hto.2.1
      fun f hf => by
        obtain ⟨j, hj, hjf⟩ := covered c b v.1.2 (subset_closure.trans hK) f hf
        exact ⟨⟨j, by rw [← hj]; exact (congrFun (congrArg Prod.fst v.2) j).symm⟩, hjf⟩
    refine e.symm.trans ?_
    change _ = S15.extremalLength S15.roundArea _
    congr 1
    ext γ
    have : (fun s => v.1.1.placement (u.symm (S12.curveRead γ s))) =
        S12.curveRead ((⟨(C v.1.1).symm, (C v.1.1).symm.continuous⟩ :
          C(ST1.Sphere,ST1.Sphere)).comp γ) := by
      funext s
      exact (curveRead_comp (f := fun y => v.1.1.placement (u.symm y)) (fun s => huc (γ s)) s).symm
    rw [mem_ofPred_eq, mem_ofPred_eq, this]
  intro S hS
  have hcount : (range fun v => key b (D v)).Countable := (key_countable c b).mono (by
    rintro _ ⟨v, rfl⟩; exact ⟨v.1, rfl⟩)
  have hu : val ⁻¹' S = ⋃ y ∈ range fun v => key b (D v), {v | key b (D v) = y} ∩ val ⁻¹' S := by
    ext v; constructor
    · exact fun h => mem_iUnion₂.2 ⟨_, ⟨v, rfl⟩, rfl, h⟩
    · intro h; obtain ⟨_, _, h1⟩ := mem_iUnion₂.1 h; exact h1.2
  rw [hu]
  refine MeasurableSet.biUnion hcount ?_
  rintro _ ⟨ρ, rfl⟩
  obtain ⟨G, hG, hGv⟩ := hone ρ
  have hm : MeasurableSet {v : V | key b (D v) = key b (D ρ)} := hkD (measurableSet_singleton _)
  have : {v | key b (D v) = key b (D ρ)} ∩ val ⁻¹' S = Subtype.val '' (G ⁻¹' S) := by
    ext v; constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨v, h1⟩, by rw [mem_preimage, hGv]; exact h2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, by rw [mem_preimage, hGv] at hw; exact hw⟩
  rw [this]
  exact hm.subtype_image (hG hS)

theorem Gap5For_of (hz : Increasing) {C : I01.ChartRealization → ST1.Sphere ≃ₜ ST1.Sphere}
    (hC : Coordinates C) : Gap5For C := by
  intro B buffers _ c _
  set K := (I01.chartBuffers buffers c).inner
  have h : ∀ (b : Fin c.blocks) (k : ℕ), ∃ g : P552.DecoderInput c → ℝ≥0∞, Measurable g ∧
      ∀ r, P552.InnerCovered c K r → ¬ P552.primalIndex k →
        g (P552.decoderInput c r) = bufferedBy C (K b) r k := by
    intro b k
    by_cases hK : closure (I01.tests k.unpair.1 k.unpair.2.unpair.1).confinement ⊆ K b
    · obtain ⟨g, hg, he⟩ := read_one c b hz hC K _ _ hK
      refine ⟨g, hg, fun r hr hk => (he r hr).trans ?_⟩
      unfold bufferedBy
      dsimp only
      rw [ite_eq_left hK]; exact (ite_eq_right hk).symm
    · refine ⟨fun _ => 0, measurable_const, fun r _ _ => ?_⟩
      unfold bufferedBy
      dsimp only
      rw [ite_eq_right hK]
  choose g hg he using h
  exact ⟨fun x b k => g b k x, Measurable.of_eval fun b => Measurable.of_eval fun k => hg b k,
    fun r _ hr b k hk => he b k r hr hk⟩

end CriticalFK.P1315

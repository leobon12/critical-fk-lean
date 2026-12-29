import CriticalFK.P2008Carry
import CriticalFK.P2043Moved

/-! P2008, part 7: **the moved exploration w** has `Spots` for its visited callers, because its partner in r has (`spots_moved`). `Kin`: all branches of the two callers are the same up to one
homeomorphism f of the sphere and one factor b for times and lengths; `Kin.spots` carries `Spots` over; `kin_moved` proves `Kin` from `run_scaled`. Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2008
open P1552 P1553
open K13 (Data Met caller quantum source target branchOf)
open P1853 (baseOf)
open P1897 (bk af)
open P1991 (move move_coe move_apply)
open P1998 (Partner)
open P1993 (Moved)
open P701 (affineSphere)
open P231 (GoodNode mv)
open P230 (fac fac_pos)
open S04 (autMap)
open S10 (heightGap)

/-- The caller n of E is the caller k of D seen through f, with times and lengths multiplied by b. -/
structure Kin (f : Sph ≃ₜ Sph) (b : ℝ≥0) (D : Data) (k : ℕ) (E : Data) (n : ℕ) : Prop where
  pos : 0 < b
  life : ∀ j (u : ℝ≥0), ((b * u : ℝ≥0) : ℝ≥0∞) < life E n j ↔ (u : ℝ≥0∞) < P1552.life D k j
  track : ∀ j u, f (track E n j (b * u)) = P1552.track D k j u
  side : ∀ j σ u, side E n j σ (b * u) = b * P1552.side D k j σ u
  jump : ∀ j σ u, jump E n j σ (b * u) ≠ 0 ↔ P1552.jump D k j σ u ≠ 0
  piece : ∀ j σ (u : ℝ≥0), 0 < u → (u : ℝ≥0∞) < P1552.life D k j → P1552.jump D k j σ u ≠ 0 → f '' piece E n j σ (b * u) = P1552.piece D k j σ u
  height : ∀ j σ i, height E n j σ i = b * P1553.height D k j σ i
  aim : ∀ i, f (aim E n i) = P1553.aim D k i

section Transfer
open scoped Pointwise
variable {f : Sph ≃ₜ Sph} {b : ℝ≥0} {D E : Data} {k n : ℕ} (K : Kin f b D k E n)
include K

theorem Kin.remnant (j : ℕ) (u : ℝ≥0) : f '' remnant E n j (b * u) = P1553.remnant D k j u := by
  unfold P1553.remnant
  rw [f.image_closure]
  congr 1
  ext x
  simp only [mem_image, mem_iUnion]
  constructor
  · rintro ⟨y,⟨e,he,hy⟩,rfl⟩
    obtain ⟨v,hv⟩ : ∃ v, e.1 = b * v := ⟨b⁻¹ * e.1,(mul_inv_cancel_left₀ K.pos.ne' _).symm⟩
    obtain ⟨e1,σ⟩ := e
    obtain rfl : e1 = b * v := hv
    obtain ⟨h1,h2,h3⟩ := he
    have h1' : u < v := lt_of_mul_lt_mul_left h1 zero_le
    have h2' := (K.life j v).1 h2
    have h3' := (K.jump j σ v).1 h3
    exact ⟨(v,σ),⟨h1',h2',h3'⟩,by rw [← K.piece j σ v (pos_of_gt h1') h2' h3']; exact mem_image_of_mem _ hy⟩
  · rintro ⟨⟨v,σ⟩,⟨h1,h2,h3⟩,hy⟩
    rw [← K.piece j σ v (pos_of_gt h1) h2 h3] at hy
    obtain ⟨y,hy,rfl⟩ := hy
    exact ⟨y,⟨(b * v,σ),⟨mul_lt_mul_of_pos_left h1 K.pos,(K.life j v).2 h2,(K.jump j σ v).2 h3⟩,hy⟩,rfl⟩

theorem Kin.rim (j i : ℕ) (u : ℝ≥0) : rimSpot E n j (b * u) i = (rimSpot D k j u i).map ((b : ℝ) * ·) := by
  have hb : (0 : ℝ) < b := K.pos
  have e : ∀ σ, sInf (P1552.side E n j σ '' Iic (b * u)) = b * sInf (P1552.side D k j σ '' Iic u) := fun σ => by
    have : P1552.side E n j σ '' Iic (b * u) = (b : ℝ) • (P1552.side D k j σ '' Iic u) := by
      ext x
      simp only [mem_image, mem_smul_set, mem_Iic]
      constructor
      · rintro ⟨v,hv,rfl⟩
        refine ⟨_,⟨b⁻¹ * v,(inv_mul_le_iff₀ K.pos).2 hv,rfl⟩,?_⟩
        rw [smul_eq_mul, ← K.side, mul_inv_cancel_left₀ K.pos.ne']
      · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
        exact ⟨b * v,mul_le_mul_right hv b,K.side j σ v⟩
    rw [this, Real.sInf_smul_of_nonneg hb.le, smul_eq_mul]
  unfold rimSpot
  simp only [e, K.height, mul_lt_mul_iff_right₀ hb]
  split_ifs
  · rfl
  · simp
  · rfl

/-- **One caller, in another frame and unit.** -/
theorem Kin.spots (S : Spots D k) : Spots E n := by
  have key : ∀ (P : ℝ≥0 → Prop), (∀ u, P (b * u)) → ∀ u, P u := fun P h u => by
    have := h (b⁻¹ * u); rwa [mul_inv_cancel_left₀ K.pos.ne'] at this
  have on : ∀ j i u, rimSpot E n j (b * u) i ≠ none ↔ rimSpot D k j u i ≠ none := fun j i u => by
    rw [K.rim]; simp
  refine ⟨fun j i => key _ fun u hu h => ?_,fun j i => key _ fun u hu h => ?_,fun j i => key _ fun u hu h => ?_,fun j i => key _ fun u hu h => ?_,fun i l h => ?_,fun j i => key _ fun u hu h => ?_⟩
  · exact (K.life i u).2 (S.life j i u ((K.life j u).1 hu) ((on j i u).1 h))
  · refine f.injective.image_injective ?_
    rw [K.remnant, K.remnant]
    exact S.rest j i u ((K.life j u).1 hu) ((on j i u).1 h)
  · rw [K.rim, S.spot j i u ((K.life j u).1 hu) ((on j i u).1 h), K.side, K.side]
    simp [mul_sub]
  · refine (on j i u).2 (S.conv j i u ((K.life j u).1 hu) ?_)
    rw [← K.remnant, ← K.aim]; exact mem_image_of_mem _ h
  · exact S.inj i l (by rw [← K.aim, ← K.aim, h])
  · obtain ⟨H,h1,h2⟩ := S.near j i u ((K.life j u).1 hu) ((on j i u).1 h)
    refine ⟨b * H,mul_pos K.pos h1,key _ fun x hx => f.injective ?_⟩
    rw [← mul_add, K.track, K.track]
    exact h2 x (lt_of_mul_lt_mul_left hx zero_le)
end Transfer

variable {z a : ℂ} {t : ℝ} {r r' w : Full}

/-- Two callers in two charts: the automorphism A between them carries fields and marks. -/
structure Charts (z a : ℂ) (l : ℝ) (D : Data) (k : ℕ) (E : Data) (n : ℕ) (A : S04.DiskAut) : Prop where
  scalar : S11.unitScalar K13.depth (baseOf E) 0 n = mv A (S11.unitScalar K13.depth (baseOf D) 0 k)
  real : S05.unitField 2 (quantum E.1 n).disk = shift (MoT.chg 2 dWin (autMap A) (S05.unitField 2 (quantum D.1 k).disk)) l
  emb : ∀ v, ‖v‖ ≤ 1 → affineSphere z a ((quantum E.1 n).embed v) = (quantum D.1 k).embed (autMap A v)
  mean : (caller E.1 n).node.mean = (caller D.1 k).node.mean
  src : autMap A (source E.1 n) = source D.1 k
  tgt : ∀ i, autMap A (target E.1 n i) = target D.1 k i

/-- **The caller n of w and its partner k in r.** The proof is that of `P2042.soft_moved`. -/
theorem charts_moved (ha : a ≠ 0) (h : P1991.Able (r.1.1,r.2)) (S : P1991.Sweeps z a (r.1.1,r.2))
    (hw : S10.SameSystem (P1018.mapSystem (move z a ha).symm (S10.walls false (P1864.signs (r.1.1,r.2)))) (S10.walls false (P1915.pull z a (P1864.signs (r.1.1,r.2)))))
    (h' : P2056.Second z a (r'.1.1,r'.2)) (o : P1853.Over (w.1.1,w.2) (r'.1.1,r'.2)) (M : Moved t z a r w)
    {n : ℕ} (hn : Met w.2.1 n) : ∃ k A, Met r.2.1 k ∧ Charts z a (-Real.log t) r.2 k w.2 n A ∧ ∀ i, affineSphere z a (aim w.2 n i) = aim r.2 k i := by
  have v := M.sharp.charts n hn
  obtain ⟨k,hk,hp,hkd,hD⟩ := P2042.mate ha h.known h' o M hn
  have ec : caller r'.2.1 n = caller w.2.1 n := (P1853.caller_over o n).symm
  have hn' : Met r'.2.1 n := (P1853.met_over o n).1 hn
  have E := P2042.base_of M o
  obtain ⟨g,R⟩ := P1991.node_moved ha h.known h'.known S (P1991.matched_base ha E hw) E.field hk hn' hkd hD
  replace R : P1897.Rel z a 0 g (caller r.2.1 k).node (caller w.2.1 n).node := by rw [← ec]; exact R
  -- the charts
  have f := h.known.facts.fits k hk
  have f' := P1864.fits_of v
  have fm := P1897.mvC_fits z ha (quantum r.2.1 k).disk f
  rw [R.dom] at f'
  obtain ⟨A,hA⟩ := P231.exists_relative f' fm
  -- the scalar field
  have hJ : S11.unitScalar K13.depth (baseOf w.2) 0 n = mv A (S11.unitScalar K13.depth (baseOf r.2) 0 k) := by
    have p := (h.known.facts.read k hk).1
    have p' := M.sharp.reads n hn
    rw [R.fld, ← P231.Q_nil] at p
    have e0 : P1897.mvP z a 0 g = MoT.S03F1.comp ⊤ (af z a) g := by unfold P1897.mvP; rw [zero_mul, P1897.shift_nil]
    rw [R.fld', e0, ← P231.Q_nil] at p'
    have p1 := P1897.mvC_pulls z ha (quantum r.2.1 k).disk f 0 0 ((P1897.pulls_res f 0).1 p)
    have p1' := (P1897.pulls_res (P1864.fits_of v) 0).1 p'
    rw [P231.Q_nil, zero_mul, zero_add, P1897.shift_nil, P1897.shift_nil, ← P231.Q_nil] at p1
    have e := P231.reading_eq fm f' hA 0 le_top le_top (c := 0) p1 p1' (by rw [P1897.shift_nil])
    rw [e, P1897.shift_nil]
    unfold MoT.chg; rw [P231.corr_zero]
  -- the real field
  have hu : S05.unitField 2 (quantum w.2.1 n).disk = shift (MoT.chg 2 dWin (autMap A) (S05.unitField 2 (quantum r.2.1 k).disk)) (-Real.log t) := by
    have p : (quantum r.2.1 k).Pulls 2 r.2.1.1.2.1 (S05.unitField 2 (quantum r.2.1 k).disk) := (h.known.shown.charts k hk).2.2
    have p' : (quantum w.2.1 n).Pulls 2 w.2.1.1.2.1 (S05.unitField 2 (quantum w.2.1 n).disk) := v.2.2
    rw [← P231.Q_two] at p p'
    have p1 := P1897.mvC_pulls z ha (quantum r.2.1 k).disk f 2 (-Real.log t) p
    have e0 : w.2.1.1.2.1 = shift (MoT.S03F1.comp ⊤ (af z a) r.2.1.1.2.1) (MoT.Q 2 * Real.log ‖a‖ + -Real.log t) := by
      rw [M.real, P231.Q_two]
      show shift (shift _ (2 * Real.log ‖a‖ + 0)) _ = _
      rw [P130.shift_shift, add_zero]; rfl
    rw [e0] at p'
    have e := P231.reading_eq fm f' hA 2 le_top le_top (c := 0) p1 p' (by rw [P1897.shift_nil])
    rw [P1897.shift_nil, MoT.S08J.chg_shift (P88.conf_aut A), P231.Q_two] at e
    exact e
  -- the marks
  have mk : ∀ {x y : ℂ}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → affineSphere z a ((quantum w.2.1 n).embed y) = (quantum r.2.1 k).embed x → autMap A y = x := fun {x y} hx hy e =>
    P231.mark_eq hA fm.2 hx hy (by
      refine (move z a ha).injective ?_
      rw [move_apply ha ((quantum w.2.1 n).embed y), e]
      exact (move z a ha).apply_symm_apply _)
  -- the two charts on the closed disk
  have emb : ∀ v, ‖v‖ ≤ 1 → affineSphere z a ((quantum w.2.1 n).embed v) = (quantum r.2.1 k).embed (autMap A v) := fun v hv => by
    rw [hA.2.2 v (mem_closedBall_zero_iff.2 hv), ← move_apply ha]
    exact (move z a ha).apply_symm_apply _
  obtain ⟨e1,e2⟩ := M.ends k n hk hp
  have cm : (caller w.2.1 n).node.mean = (caller r.2.1 k).node.mean := by have := R.mean; rwa [add_zero] at this
  have tg : ∀ i, autMap A (target w.2.1 n i) = target r.2.1 k i := fun i =>
    mk (le_of_eq (h.node hk i).marks.2.1) (le_of_eq (M.sharp.nodes n i hn (M.sharp.ends n hn i)).marks.2.1) (e2 i)
  have G := h.node hk 0
  have G' := M.sharp.nodes n 0 hn (M.sharp.ends n hn 0)
  exact ⟨k,A,hk,⟨hJ,hu,emb,cm,mk (le_of_eq G.marks.1) (le_of_eq G'.marks.1) e1,tg⟩,e2⟩

section Kin
variable {l : ℝ} {D E : Data} {k n : ℕ} {A : S04.DiskAut} (C : Charts z a l D k E n A)
  (G : ∀ j, GoodNode ((caller D.1 k).node.mean * heightGap) (((quantum D.1 k).disk,source D.1 k),target D.1 k j) (S11.unitScalar K13.depth (baseOf D) 0 k))
  (G' : ∀ j, GoodNode ((caller E.1 n).node.mean * heightGap) (((quantum E.1 n).disk,source E.1 n),target E.1 n j) (S11.unitScalar K13.depth (baseOf E) 0 n))
include C G G'

theorem branch_scaled (hF : ∀ j, P2042.Firm (branchOf D.1 k j)) (j : ℕ) :
    P230.Rescaled (fac l) (S07.branchPath (branchOf D.1 k j)) (S07.branchPath (branchOf E.1 n j)) ∧
    (∀ t, ‖(branchOf E.1 n j).exploration.geometry.trunk (fac l * t)‖ ≤ 1 ∧ autMap A ((branchOf E.1 n j).exploration.geometry.trunk (fac l * t)) = (branchOf D.1 k j).exploration.geometry.trunk t) ∧
    ∀ t σ, S07.IsJump (S07.branchPath (branchOf E.1 n j)) (fac l * t,σ) → ∃ x x', S07.jumpComponent (branchOf D.1 k j) t σ = some x ∧
      S07.jumpComponent (branchOf E.1 n j) (fac l * t) σ = some x' ∧ (∀ v ∈ x'.chart '' Metric.ball 0 1, ‖v‖ ≤ 1) ∧
        autMap A '' (x'.chart '' Metric.ball 0 1) = x.chart '' Metric.ball 0 1 := by
  have G₂ : GoodNode ((caller D.1 k).node.mean * heightGap) (((quantum E.1 n).disk,source E.1 n),target E.1 n j) (S11.unitScalar K13.depth (baseOf E) 0 n) := by rw [← C.mean]; exact G' j
  have e1 : branchOf D.1 k j = S44.branchInField (((quantum D.1 k).disk,source D.1 k),target D.1 k j) ((caller D.1 k).node.mean * heightGap) (S11.unitScalar K13.depth (baseOf D) 0 k) := rfl
  have e2 : branchOf E.1 n j = S44.branchInField (((quantum E.1 n).disk,source E.1 n),target E.1 n j) ((caller D.1 k).node.mean * heightGap) (S11.unitScalar K13.depth (baseOf E) 0 n) := by
    rw [← C.mean]; rfl
  have F := hF j
  rw [e1] at F
  rw [e1, e2]
  exact run_scaled (G j) G₂ F C.real C.scalar C.src (C.tgt j)

theorem kin_of (ha : a ≠ 0) (hF : ∀ j, P2042.Firm (branchOf D.1 k j)) (g : P1863.GoodDisk (quantum D.1 k).disk) (g' : P1863.GoodDisk (quantum E.1 n).disk)
    (e2 : ∀ i, affineSphere z a (aim E n i) = aim D k i) : Kin (move z a ha) (fac l) D k E n := by
  have key := branch_scaled C G G' hF
  have hb := fac_pos l
  have jm : ∀ j σ u, jump E n j σ (fac l * u) = fac l * jump D k j σ u := fun j σ u => (key j).1.jump hb σ u
  have lf : ∀ j (u : ℝ≥0), ((fac l * u : ℝ≥0) : ℝ≥0∞) < life E n j ↔ (u : ℝ≥0∞) < life D k j := fun j u => (key j).1.lt_life hb u
  refine ⟨hb,lf,fun j u => ?_,fun j σ u => (key j).1.side σ u,fun j σ u => ?_,fun j σ u h0 hu' hj => ?_,fun j σ i => ?_,fun i => ?_⟩
  · obtain ⟨g1,g2⟩ := (key j).2.1 u
    rw [move_apply]
    exact (C.emb _ g1).trans (congrArg _ g2)
  · rw [jm]
    exact mul_ne_zero_iff_left (NNReal.coe_ne_zero.2 hb.ne')
  · obtain ⟨x,x',g1,g2,g3,g4⟩ := (key j).2.2 u σ ⟨mul_pos hb h0,(lf j u).2 hu',by
      show jump E n j σ (fac l * u) ≠ 0
      rw [jm]; exact mul_ne_zero (NNReal.coe_ne_zero.2 hb.ne') hj⟩
    have p1 : piece D k j σ u = (quantum D.1 k).embed '' (x.chart '' Metric.ball 0 1) := by unfold P1552.piece; rw [g1]
    have p2 : piece E n j σ (fac l * u) = (quantum E.1 n).embed '' (x'.chart '' Metric.ball 0 1) := by unfold P1552.piece; rw [g2]
    rw [p1, p2, ← g4, move_coe]
    generalize x'.chart '' Metric.ball 0 1 = X at g3 ⊢
    rw [image_image, image_image]
    exact image_congr fun v hv => C.emb v (g3 v hv)
  · have arcs : ∀ i m, K13.arc (K13.rim E.1 n) (target E.1 n i) (target E.1 n m) = fac l * K13.arc (K13.rim D.1 k) (target D.1 k i) (target D.1 k m) := fun i m =>
      arc_scaled g g' C.real (G' i).marks.2.1 (G' m).marks.2.1 (C.tgt i) (C.tgt m)
    cases σ
    · exact arcs i j
    · exact arcs j i
  · rw [move_apply]; exact e2 i
end Kin

end CriticalFK.P2008
#print axioms CriticalFK.P2008.charts_moved
#print axioms CriticalFK.P2008.kin_of

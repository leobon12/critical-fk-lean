import CriticalFK.P1963Half
import CriticalFK.P1963Show
import CriticalFK.P1942Plan

/-! P1963: the code (coin, fields on the sides) of coin and two free fields in charts; it is injective, and its law is that of the reader. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P1963
open S08 S10 S11 S48 P223 P1942 P705
open S44 (levelLaw)
open ST3 (Loop LoopCollection)

abbrev Key := (Loop × Bool) × (Bool → SphereClosureMap)
/-- Loop, side and chart number b. -/
def sideKey (b : Bool) (x : Key) : (Loop × Bool) × SphereClosureMap := ((x.1.1,xor x.1.2 b),x.2 b)

theorem sideKey_measurable (b : Bool) : Measurable (sideKey b) := by
  have m : Measurable fun x : Key => (x.1.1,xor x.1.2 b) :=
    measurable_fst.fst.prodMk ((measurable_of_countable fun c : Bool => xor c b).comp measurable_fst.snd)
  exact m.prodMk ((measurable_pi_apply b).comp measurable_snd)

/-- One Borel reading of a field in the charts of one side, for almost all keys. -/
theorem read_side {ν : Measure Key} [SFinite ν] (b : Bool) (h : ∀ᵐ x ∂ν, Charted (sideKey b x)) :
    ∃ r : ((Loop × Bool) × SphereClosureMap) × Fld dWin → Parts, Measurable r ∧ ∀ᵐ x ∂ν, ∀ k (T : Fld (sideWin (sideKey b x).1.1 (sideKey b x).1.2)),
      Shows (sideKey b x).2 T k → r (sideKey b x,k) = parts (sideKey b x).1 0 T := by
  have : PolishSpace Loop := ST3.loop_polish
  have m := sideKey_measurable b
  have hs : SigmaFinite (ν.toFinite.map (sideKey b)) := by
    have : IsFiniteMeasure (ν.toFinite.map (sideKey b)) := Measure.isFiniteMeasure_map _ _
    infer_instance
  have h' : ∀ᵐ x ∂ν.toFinite, Charted (sideKey b x) := by rw [ae_toFinite]; exact h
  have : Nonempty Key := ⟨((ST3.loopOf (ContinuousMap.const _ pole),false),fun _ => ⟨fun _ => pole,continuous_const⟩)⟩
  have h1 := ae_down m hs h'
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have hE : ∀ z ∈ Nᶜ, Charted z := fun z hz => by by_contra hc; exact hz (hN hc)
  choose r mr hr using exists_read mN.compl hE
  refine ⟨fun p F => r F p, measurable_pi_iff.2 mr, ?_⟩
  have h2 : ∀ᵐ x ∂ν.toFinite, sideKey b x ∉ N := ae_of_ae_map m.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h0)
  have h3 : ∀ᵐ x ∂ν, sideKey b x ∉ N := by rw [ae_toFinite] at h2; exact h2
  refine h3.mono fun x hx k T hT => funext fun F => ?_
  obtain ⟨a1, a2⟩ := hr F _ hx k
  unfold parts
  split_ifs with ha
  · refine (a2 ha T hT).trans ?_
    refine DFunLike.ext _ _ fun φ => ?_
    rw [P02.shift_apply]; ring
  · exact a1 ha

theorem halfLaw_prob : IsProbabilityMeasure halfLaw := by
  have : IsProbabilityMeasure fairBit := P170.fairSide_prob
  have : IsProbabilityMeasure (levelLaw 0) := P202.prob_gff S10.round_isDirichletDomain 0
  unfold halfLaw; infer_instance

/-- The law of the reading of two free fields. -/
theorem read_law {x : Key} {r : Bool → ((Loop × Bool) × SphereClosureMap) × Fld dWin → Parts} (mr : ∀ b, Measurable (r b))
    (hc : ∀ b, Charted (sideKey b x))
    (hr : ∀ b k (T : Fld (sideWin (sideKey b x).1.1 (sideKey b x).1.2)), Shows (sideKey b x).2 T k → r b (sideKey b x,k) = parts (sideKey b x).1 0 T) :
    halfLaw.map (fun v => (v.1,fun b => r b (sideKey b x,v.2 b))) = fairBit.prod (Measure.pi fun b => partLaw (x.1.1,xor x.1.2 b)) := by
  have : IsProbabilityMeasure fairBit := P170.fairSide_prob
  have : IsProbabilityMeasure (levelLaw 0) := P202.prob_gff S10.round_isDirichletDomain 0
  have m1 : ∀ b, Measurable fun k : Fld dWin => r b (sideKey b x,k) := fun b => (mr b).comp measurable_prodMk_left
  have e1 : ∀ b, (levelLaw 0).map (fun k => r b (sideKey b x,k)) = partLaw (x.1.1,xor x.1.2 b) := fun b => by
    obtain ⟨Φ, mΦ, h1, h2⟩ := exists_push (hc b).tame
    have e : (fun k => r b (sideKey b x,k)) = parts (sideKey b x).1 0 ∘ Φ := funext fun k => hr b k (Φ k) (h2 k)
    rw [e, ← Measure.map_map (parts_measurable _ _ _ fun F hF => adm_le (hc b).simple (hc b).planar hF) mΦ, h1 0]
    rfl
  have i : ∀ b, IsProbabilityMeasure ((levelLaw 0).map fun k => r b (sideKey b x,k)) := fun b =>
    (Measure.isProbabilityMeasure_map_iff (m1 b).aemeasurable).2 inferInstance
  have m2 : Measurable fun (k : Bool → Fld dWin) b => r b (sideKey b x,k b) := measurable_pi_iff.2 fun b => (m1 b).comp (measurable_pi_apply b)
  have e2 : (Measure.pi fun _ : Bool => levelLaw 0).map (fun k b => r b (sideKey b x,k b)) = Measure.pi fun b => partLaw (x.1.1,xor x.1.2 b) := by
    rw [Measure.pi_map_pi fun b => (m1 b).aemeasurable]
    congr 1; funext b; exact e1 b
  have e3 := Measure.map_prod_map fairBit (Measure.pi fun _ : Bool => levelLaw 0) measurable_id m2
  rw [Measure.map_id, e2] at e3
  exact e3.symm

/-! ### Codes of coin and fields -/

variable {r : Bool → ((Loop × Bool) × SphereClosureMap) × Fld dWin → Parts}

/-- The code of v: its coin, and its fields on the sides, on finite unions of rational balls. -/
def code (r : Bool → ((Loop × Bool) × SphereClosureMap) × Fld dWin → Parts) (p : Key × (Bool × (Bool → Fld dWin))) : Bool × (Bool → Parts) :=
  (p.2.1,fun b => r b (sideKey b p.1,p.2.2 b))

theorem code_measurable (mr : ∀ b, Measurable (r b)) : Measurable (code r) :=
  measurable_snd.fst.prodMk (measurable_pi_iff.2 fun b =>
    (mr b).comp (((sideKey_measurable b).comp measurable_fst).prodMk ((measurable_pi_apply b).comp measurable_snd.snd)))

/-- Charts of sides, fields without a part at a point, which are read from fields of the sides. -/
def Codable (r : Bool → ((Loop × Bool) × SphereClosureMap) × Fld dWin → Parts) (p : Key × (Bool × (Bool → Fld dWin))) : Prop :=
  ∀ b, Charted (sideKey b p.1) ∧ (∀ z, NoPointPart (p.2.2 b) z) ∧
    ∃ T : Fld (sideWin (sideKey b p.1).1.1 (sideKey b p.1).1.2), Shows (sideKey b p.1).2 T (p.2.2 b) ∧ r b (sideKey b p.1,p.2.2 b) = parts (sideKey b p.1).1 0 T

theorem codable_ae {ν : Measure Key} [SFinite ν] (hc : ∀ᵐ x ∂ν, ∀ b, Charted (sideKey b x))
    (hr : ∀ᵐ x ∂ν, ∀ b, ∀ k (T : Fld (sideWin (sideKey b x).1.1 (sideKey b x).1.2)), Shows (sideKey b x).2 T k → r b (sideKey b x,k) = parts (sideKey b x).1 0 T) :
    ∀ᵐ p ∂ν.prod halfLaw, Codable r p := by
  have ihp := halfLaw_prob
  have ilv : IsProbabilityMeasure (levelLaw 0) := P202.prob_gff S10.round_isDirichletDomain 0
  have ifb : IsProbabilityMeasure fairBit := P170.fairSide_prob
  have hv : ∀ᵐ v ∂halfLaw, ∀ b z, NoPointPart (v.2 b) z := by
    refine ae_all_iff.2 fun b => ?_
    have a1 := (measurePreserving_eval (fun _ : Bool => levelLaw 0) b).quasiMeasurePreserving.ae (npp_ae 0)
    exact (Measure.quasiMeasurePreserving_snd (μ := fairBit) (ν := Measure.pi fun _ : Bool => levelLaw 0)).ae a1
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := halfLaw)).ae hc, (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := halfLaw)).ae hr,
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := halfLaw)).ae hv] with p a1 a2 a3 b
  obtain ⟨Φ, -, -, h2⟩ := exists_push (a1 b).tame
  exact ⟨a1 b, a3 b, Φ (p.2.2 b), h2 _, a2 b _ _ (h2 _)⟩

theorem parts_inj {l : Loop × Bool} (hs : l.1.IsSimple) (hp : pole ∉ l.1.trace) {T T' : Fld (sideWin l.1 l.2)} (e : parts l 0 T = parts l 0 T') : T = T' := by
  refine ext_fb fun F hF => ?_
  have a := congrFun e F
  have ha : l ∈ Adm F := (adm_iff hs hp _).2 hF
  unfold parts at a
  rw [ite_eq_left ha, ite_eq_left ha] at a
  refine DFunLike.ext _ _ fun φ => ?_
  have a' := congrArg (fun S : Fld (P202.fb F) => S φ) a
  simp only [P02.shift_apply] at a'
  linarith

/-- **The code fixes v.** -/
theorem code_inj {x : Key} {v v' : Bool × (Bool → Fld dWin)} (h : Codable r (x,v)) (h' : Codable r (x,v')) (e : code r (x,v) = code r (x,v')) : v = v' := by
  have e0 : v.1 = v'.1 := congrArg (fun q : Bool × (Bool → Parts) => q.1) e
  refine Prod.ext e0 (funext fun b => ?_)
  obtain ⟨c1, c2, T, c3, c4⟩ := h b
  obtain ⟨-, c2', T', c3', c4'⟩ := h' b
  have e1 : r b (sideKey b x,v.2 b) = r b (sideKey b x,v'.2 b) := congrFun (congrArg Prod.snd e) b
  have e2 : T = T' := parts_inj c1.simple c1.planar (c4.symm.trans (e1.trans c4'))
  subst e2
  exact P231.ext_offPole c1.tame.fits.2 (c3.trans c3'.symm) (fun z _ => c2 z) fun z _ => c2' z

theorem parts_zero {l : Loop × Bool} {F : Finset (ℕ × ℕ)} (h : l ∈ Adm F) (T : Fld (sideWin l.1 l.2)) : parts l 0 T F = restrictField (P202.fb F) T := by
  unfold parts
  rw [ite_eq_left h]
  refine DFunLike.ext _ _ fun φ => ?_
  rw [P02.shift_apply]; simp

theorem reads_code {Lf : LiftFamily} {x : Key} {J : AuxiliaryField} {v : Bool × (Bool → Fld dWin)} (h : Seen Lf x.1 J) (hs : x.1.1.IsSimple)
    (hp : pole ∉ x.1.1.trace) (he : SideCharts x.1.1 x.1.2 x.2) (b1 : Codable r (x,v)) (b2 : code r (x,v) = rdr Lf x.1 J) : ReadsAt J x.1.1 x.2 v := by
  refine reads_of h hs hp he (congrArg Prod.fst b2) fun b => ?_
  obtain ⟨c1, c2, T, c3, c4⟩ := b1 b
  refine ⟨c2, T, c3, fun Fs hF => ?_⟩
  have c5 := congrFun (congrFun (congrArg Prod.snd b2) b) Fs
  refine Eq.trans ?_ c5
  refine Eq.trans ?_ (congrFun c4 Fs).symm
  exact (parts_zero (l := (sideKey b x).1) hF T).symm

/-! ### The clause `free` -/

theorem code_law {ν : Measure Key} [SFinite ν] {κ : Kernel Key AuxiliaryField} [IsMarkovKernel κ] {R : Key × AuxiliaryField → Bool × (Bool → Parts)} (mR : Measurable R)
    (mr : ∀ b, Measurable (r b)) (hP : ∀ᵐ p ∂ν.prod halfLaw, Codable r p)
    (law : ∀ᵐ x ∂ν, (κ x).map (fun J => R (x,J)) = halfLaw.map fun v => code r (x,v)) :
    ∃ F : Key × AuxiliaryField → Bool × (Bool → Fld dWin), Measurable F ∧ (ν ⊗ₘ κ).map (fun y => (y.1,F y)) = ν.prod halfLaw ∧
      ∀ᵐ y ∂ν ⊗ₘ κ, Codable r (y.1,F y) ∧ code r (y.1,F y) = R y := by
  have : PolishSpace Loop := ST3.loop_polish
  have std : ∀ U : Window, StandardBorelSpace (Fld U) := fun U => LQGMetric.standardBorelSpace_distOn U
  have ihp := halfLaw_prob
  exact exists_reading (P := Codable r) (code_measurable mr) mR law hP fun _ _ _ => code_inj

end CriticalFK.P1963

import CriticalFK.P908Joint
import CriticalFK.P908Landing
import CriticalFK.P908Stable
import CriticalFK.P908Read

/-! P908: almost every sample of a fan is typical: no jump lands at an end of a window, and an entry which was not read is no end of a window. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P908
open S48 S07 P660

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The jump `n` of the side `s` does not change the height of its side by `c` since the start. -/
def Land (s : Side) (c : ℝ) (v : CornerPath) : Prop :=
  ∀ n, (jumpEnumeration v n).isSome → (jumpAt v n).2 = s → sidePath v s (jumpAt v n).1 - sidePath v s 0 ≠ c

theorem measurableSet_land (s : Side) : MeasurableSet {q : ℝ × CornerPath | Land s q.1 q.2} := by
  have : {q : ℝ × CornerPath | Land s q.1 q.2} = ⋂ n : ℕ, ({q | (jumpEnumeration q.2 n).isSome} ∩ ({q | (jumpAt q.2 n).2 = s} ∩
      {q | sidePath q.2 s (jumpAt q.2 n).1 - sidePath q.2 s 0 = q.1}))ᶜ := by
    ext q
    simp only [Land, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_inter_iff, not_and, ne_eq]
  rw [this]
  refine .iInter fun n => MeasurableSet.compl ?_
  have hj : Measurable fun q : ℝ × CornerPath => jumpAt q.2 n := (measurable_jumpAt n).comp measurable_snd
  refine (measurable_snd (measurableSet_some n)).inter ((hj.snd (measurableSet_singleton s)).inter (measurableSet_eq_fun ?_ measurable_fst))
  exact ((P142.measurable_side_joint s).comp (measurable_snd.prodMk hj.fst)).sub ((P142.measurable_side s 0).comp measurable_snd)

theorem split_land (s : Side) (c : ℝ) : ∀ᵐ v ∂uniformSplitLaw 1, Land s c v := by
  have hm : MeasurableSet {v | Land s c v} := measurable_prodMk_left (measurableSet_land s)
  have h : uniformSplitLaw 1 {v | Land s c v}ᶜ = 0 := by
    have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) :=
      (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
    rw [uniformSplitLaw, Measure.bind_apply hm.compl hk.aemeasurable]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_).trans lintegral_zero
    have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := by
      constructor
      · simpa using hu.1
      · simpa using hu.2
    have hC := (P149.L5_1_of.2 _ hz).1
    have h1 : {v | Land s c v} ∈ ae (cornerLaw (1 * u, 1 * (1 - u))) := by
      filter_upwards [corner_noLand P149.L5_1_of.1 hC s (c + coordinate s (1 * u, 1 * (1 - u))), hC.2.2.1] with v hv h0 n hn hs he
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hn
      have hJ := ((P142.isJumpEnumeration.2 v).1 j).2 ⟨_, hj⟩
      have ej : jumpAt v n = j := by simp [jumpAt, hj]
      rw [ej] at hs he
      subst hs
      refine hv j.1 hJ ?_
      have e0 : sidePath v j.2 0 = coordinate j.2 (1 * u, 1 * (1 - u)) := by unfold sidePath; rw [h0.1]
      rw [← e0]; linarith
    exact mem_ae_iff.1 h1
  exact h

/-- The rim at `a`, read from the paths along the ray. -/
def rayRim (c0 : Coord) (a : List ℕ) (p : Vec) : Coord := rimM (fun b => p b.length) [] c0 a

theorem measurable_rayRim (c0 : Coord) (a : List ℕ) : Measurable (rayRim c0 a) :=
  (measurable_rimM a []).comp (measurable_const.prodMk (Measurable.of_eval fun _ => measurable_pi_apply _))

theorem rayRim_eq {Φ : FanSpace T Z} {z : Z} (hp : ∀ a, Plain (Φ.path z a)) (a : List ℕ) (ω0 : Ω) :
    rayRim (toCoord (startRim Φ.start)) a (above Φ a ω0 a.length z) = toCoord (Φ.rim z a) := by
  refine Eq.trans ?_ (rimM_eq hp a [] _)
  refine rimM_congr a [] _ fun c hc hc' => ?_
  have hl : c.length < a.length := hc.length_le.lt_of_ne fun h => hc' (hc.eq_of_length h)
  simp only [List.nil_append, above, past, hl, ite_true]
  rw [← List.prefix_iff_eq_take.1 hc]
  rfl

/-- At every address: no jump changes the height by a given function of the paths above. -/
theorem land_ae {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (ω0 : Ω) (s : Side) {g : Vec → ℝ} (hg : Measurable g) :
    ∀ᵐ z ∂Φ.law, Land s (g (above Φ a ω0 a.length z)) (Φ.path z a) := by
  have hT := h.1
  have hS : MeasurableSet {q : Vec × Ω | ¬ Land s (g q.1) (T.path q.2)} :=
    (((hg.comp measurable_fst).prodMk (hT.2.2.1.comp measurable_snd)) (measurableSet_land s)).compl
  have h1 := joint h a ω0 a.length le_rfl _ hS fun p => by
    have h2 := split_land s (g p)
    rw [← (P488.path_law hT).map_eq] at h2
    exact ae_iff.1 (ae_of_ae_map hT.2.2.1.aemeasurable h2)
  filter_upwards [h1] with z hz
  have hz := not_not.1 hz
  rw [List.take_length] at hz
  exact hz

theorem free_ae {Φ : FanSpace T Z} (h : IsFan Φ) (hp : ∀ᵐ z ∂Φ.law, ∀ a, Plain (Φ.path z a)) (a : List ℕ) :
    ∀ᵐ z ∂Φ.law, Free (Φ.rim z a) (Φ.path z a) := by
  have := h.1.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have hr := measurable_rayRim (toCoord (startRim Φ.start)) a
  have h1 := land_ae h a ω0 .left (g := fun p => -(((rayRim (toCoord (startRim Φ.start)) a p).2.1 -
    (rayRim (toCoord (startRim Φ.start)) a p).2.2.2.1) * (rayRim (toCoord (startRim Φ.start)) a p).2.2.2.2)) (by fun_prop)
  have h2 := land_ae h a ω0 .right (g := fun p => ((rayRim (toCoord (startRim Φ.start)) a p).2.2.1 -
    (rayRim (toCoord (startRim Φ.start)) a p).2.2.2.1) * (rayRim (toCoord (startRim Φ.start)) a p).2.2.2.2 - 1) (by fun_prop)
  filter_upwards [h1, h2, hp, fan_good h] with z g1 g2 g3 g4 n j hj
  rw [rayRim_eq g3] at g1 g2
  have hs : (jumpEnumeration (Φ.path z a) n).isSome := by rw [hj]; rfl
  have ej : jumpAt (Φ.path z a) n = j := by simp [jumpAt, hj]
  have hper : sidePath (Φ.path z a) .left 0 + sidePath (Φ.path z a) .right 0 = 1 := (g4 a).1.2.2.2.2.2.2.2.1
  constructor
  · intro hs' he
    refine g1 n hs (by rw [ej]; exact hs') ?_
    rw [ej]
    change _ = -((Φ.rim z a).own (Φ.rim z a).lo)
    rw [he]; ring
  · intro hs' he
    refine g2 n hs (by rw [ej]; exact hs') ?_
    rw [ej]
    change _ = (Φ.rim z a).own (Φ.rim z a).hi - 1
    rw [he]; linarith

theorem pair_null (x y : ℝ) : I01.seedLaw {t | t = x ∨ t = y} = 0 := by
  have h : ({x, y} : Set ℝ).Finite := toFinite _
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans (h.measure_zero volume).le) bot_le

theorem ends_ae {Φ : FanSpace T Z} (h : IsFan Φ) (hp : ∀ᵐ z ∂Φ.law, ∀ a, Plain (Φ.path z a)) (a : List ℕ) :
    ∀ᵐ z ∂Φ.law, ∀ k, (∀ c, c <+: a → c ≠ a → (Φ.rim z c).birth = (Φ.rim z a).birth →
      firstIndex (Φ.rim z c) (list (Φ.marks z) (Φ.rim z c)) ≠ k) →
      list (Φ.marks z) (Φ.rim z a) k ≠ (Φ.rim z a).lo ∧ list (Φ.marks z) (Φ.rim z a) k ≠ (Φ.rim z a).hi := by
  have hT := h.1
  have := hT.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have hac : ∀ j < a.length, Φ.law.map (fun z => Φ.node z (a.take j)) ≪ T.law := fun j _ => node_law h _
  let R : (ℕ → Ω) → Coord := fun V => rayRim (toCoord (startRim Φ.start)) a fun i => T.path (V i)
  have hR : Measurable R := (measurable_rayRim _ a).comp (measurable_paths hT)
  let S : List Line × ℕ → Set (Past Ω) := fun q =>
    {x | x.2.2 (ofList q.1 a.length).2.2.1 (q.2 + 1) = (R x.1).2.1 ∨ x.2.2 (ofList q.1 a.length).2.2.1 (q.2 + 1) = (R x.1).2.2.1}
  have hSm : ∀ q, MeasurableSet (S q) := fun q => by
    have h1 : Measurable fun x : Past Ω => R x.1 := hR.comp measurable_fst
    exact (measurableSet_eq_fun (measurable_mark _ _) h1.snd.fst).union (measurableSet_eq_fun (measurable_mark _ _) h1.snd.snd.fst)
  have h3 : ∀ᵐ z ∂Φ.law, ∀ q : List Line × ℕ, (∀ j < a.length, ¬ Reads a (ofList q.1) j ((ofList q.1 a.length).2.2.1, q.2 + 1)) →
      Follows Φ a ω0 (ofList q.1) a.length z → past Φ a ω0 a.length z ∉ S q := by
    rw [ae_all_iff]; intro q
    by_cases hr : ∀ j < a.length, ¬ Reads a (ofList q.1) j ((ofList q.1 a.length).2.2.1, q.2 + 1)
    · filter_upwards [unread_null h a ω0 (ofList q.1) a.length le_rfl hac hr _ (hSm q) fun V y m => by
        refine le_antisymm ((measure_mono fun t ht => ?_).trans (pair_null (R V).2.1 (R V).2.2.1).le) bot_le
        change put m _ t _ _ = _ ∨ put m _ t _ _ = _ at ht
        have e := put_same m ((ofList q.1 a.length).2.2.1, q.2 + 1) t
        dsimp only at e
        rwa [e] at ht] with z hz _ using hz
    · exact Filter.Eventually.of_forall fun z h => absurd h hr
  filter_upwards [h3, ray_ae h a a.length hac, hp] with z h5 ⟨h6, h7, h8⟩ h9 k hk
  obtain ⟨l, hl⟩ := exists_list (scriptOf Φ a z) a.length
  have hb : (ofList l a.length).2.2.1 = (Φ.rim z a).birth := by
    rw [hl _ le_rfl]; change (Φ.rim z (a.take a.length)).birth = _; rw [List.take_length]
  have h10 := h5 (l, k) (fun j hj hr => ?_) (fun j hj => ?_)
  · have hRz : R (past Φ a ω0 a.length z).1 = toCoord (Φ.rim z a) := rayRim_eq h9 a ω0
    have h11 : ¬ (Φ.marks z (ofList l a.length).2.2.1 (k + 1) = (R (past Φ a ω0 a.length z).1).2.1 ∨
      Φ.marks z (ofList l a.length).2.2.1 (k + 1) = (R (past Φ a ω0 a.length z).1).2.2.1) := h10
    rw [hRz, hb, not_or] at h11
    exact h11
  · rcases hr with hr | ⟨-, hr⟩
    · rw [hl j hj.le] at hr
      have e1 := congrArg Prod.fst hr
      have e2 := congrArg Prod.snd hr
      dsimp only at e1 e2
      rw [hb] at e1
      refine hk (a.take j) (List.take_prefix j a) (fun h => ?_) e1.symm (Nat.succ_injective e2).symm
      have := congrArg List.length h
      rw [List.length_take] at this; omega
    · exact absurd (congrArg Prod.snd hr) (by simp)
  · rw [script_ask h.2.2.1 le_rfl h6 h7 h8 ω0 hj.le hj.le]
    exact (askOf_script T a j (fun i hi => hl i (by omega)) _).symm

theorem typical_ae {Φ : FanSpace T Z} (h : IsFan Φ) :
    ∀ᵐ z ∂Φ.law, Typical (Φ.path z) (Φ.marks z) (startRim Φ.start) ∧ (∀ a, Plain (Φ.path z a)) ∧ Aims Φ z ∧ Gives Φ z := by
  have hp : ∀ᵐ z ∂Φ.law, ∀ a, Plain (Φ.path z a) := paths_ae h
  filter_upwards [fan_good h, hp, ae_all_iff.2 (free_ae h hp), ae_all_iff.2 (ends_ae h hp), h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1]
    with z h1 h2 h3 h4 h5 h6
  refine ⟨⟨fun a => (h1 a).2.1, fun a => (h1 a).2.2, fun a => ?_, h3, h4⟩, h2, h6, h5⟩
  have := aim (Φ := Φ) (z := z) h6 a a.length
  simp only [scriptOf, List.take_length] at this
  exact this

end CriticalFK.P908
#print axioms CriticalFK.P908.typical_ae

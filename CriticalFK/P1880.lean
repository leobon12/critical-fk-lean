import CriticalFK.P1880Edge
import CriticalFK.P1825Plan

/-! P1880: `P1825.Gap3`, the regularity of the tree of an entry which continues a list. Below the root every node is a node of the primary
limit tree (`H21.below_ae`), where labels, order and start are those of the fan (`lab_ae`), and the route is positive before and small near its
end; the children are the ranked jumps (`kids_ae`, root included); a label outside of the entry stays outside (`root_out`, then
`P560.LabelFine.up`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1880
open S08 S48 I01 P559 P1785 P1295 P1825
open P1294 (nodePath nodeLife nodeLabels nodeMarks)
open P1786 (Zero)
open P560 (labelAt Present Inherits)

/-- A node without the code of its address. -/
theorem lab_code {n n' : ℕ} {u} (h : Lab (n, u)) : Lab (n', u) := ⟨h.real, h.pos, h.flank, h.order, h.start⟩

theorem bare_inr {A : Unit ⊕ S12.PrimaryNode} {v : S12.PrimaryNode} (h : H21.bare (.inr v) = H21.bare A) : ∃ n, A = .inr (n, v.2) := by
  rcases A with a | ⟨n, u⟩
  · cases h
  · have := congrArg (fun q : S12.PrimaryNode × Unit => q.1.2) (Sum.inr.inj h)
    exact ⟨n, by rw [show v.2 = u from this]⟩

theorem bare_label {A B : Unit ⊕ S12.PrimaryNode} (h : H21.bare A = H21.bare B) (m : ℕ) :
    (A.elim (fun _ => 1) fun v => (v.2.2.2.2.2.2.2.1 m).elim (fun _ => 1) id : ℝ) =
      B.elim (fun _ => 1) fun v => (v.2.2.2.2.2.2.2.1 m).elim (fun _ => 1) id := by
  rcases A with a | ⟨n, u⟩ <;> rcases B with b | ⟨n', u'⟩
  · rfl
  · cases h
  · cases h
  · have : u = u' := congrArg (fun q : S12.PrimaryNode × Unit => q.1.2) (Sum.inr.inj h)
    subst this; rfl

theorem Zero.last {T : S12.PrimaryInput} {b : S12.Address} (h : Zero T b) : I01.nodeSource (T b) = 0 := by
  have := h b.length le_rfl
  rwa [List.take_length] at this

theorem Zero.init {T : S12.PrimaryInput} {b : S12.Address} {k : ℕ} (h : Zero T (b ++ [k])) : Zero T b := fun i hi => by
  have := h i (by simp; omega)
  rwa [List.take_append_of_le_length hi] at this

theorem child_under {e : S12.Address} (he : e ≠ []) (k : ℕ) : P1665.under e [k] = childAddress e k := by
  cases e with
  | nil => exact absurd rfl he
  | cons a l => simp [P1665.under, P873.child, childAddress]

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}

/-- Below an absent node there is no node. -/
theorem absent_ae (hp : IsBlockExtraction p F L) (hc : c.Separable) (b : Fin c.blocks) (i : ℕ) :
    ∀ᵐ x ∂jointEnvelope p L c, ∀ (a : S12.Address) (k : ℕ), continuation c b i x a = .inl () → continuation c b i x (a ++ [k]) = .inl () := by
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun k => ?_
  have hC : IsClosed {y : BlockJoint c | continuation c b i y a = .inl () → continuation c b i y (a ++ [k]) = .inl ()} := by
    have h1 : IsClosed {y : BlockJoint c | continuation c b i y a ≠ .inl ()} := by
      have h2 : IsClosed (range (Sum.inr : S12.PrimaryNode → Unit ⊕ S12.PrimaryNode)) := isClosed_range_inr
      convert h2.preimage (continuous_cont (c := c) (b := b) (i := i) (a := a)) using 1
      ext y
      simp only [mem_ofPred_eq, mem_preimage, mem_range]
      rcases continuation c b i y a with ⟨⟩ | v <;> simp
    convert h1.union (absent_closed (c := c) (b := b) (i := i) (a ++ [k])) using 1
    ext y
    exact imp_iff_not_or
  refine (joint_limit hp hc (fun _ => hC) monotone_const fun bound => .of_forall fun z => ⟨0, .of_forall fun j h => ?_⟩).mono fun x hx => hx.choose_spec
  rw [finite_continuation] at h ⊢
  cases hd : finiteEntry p c b j i z with
  | none => rfl
  | some d =>
    rw [hd] at h
    simp only [Option.map_some, Option.getD_some, callerTree] at h ⊢
    cases h1 : descendCaller (p.finite j z.1).2.1 d a with
    | none => rw [P910.descend_append, h1]; rfl
    | some d' => rw [h1] at h; cases h

/-- Facts on the primary tree of the joint record. -/
theorem primary_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsBlockExtraction p F L) :
    ∀ᵐ x ∂jointEnvelope p L c, (∀ a v, x.1 a = .inr v → v.2.2.2.1 = 0 → Lab v) ∧
      (∀ a v, x.1 a = .inr v → P1291.Up v ∧ Down v) ∧ P560.Fine x.1 := by
  obtain ⟨B, mB, hB, aB⟩ := P1469.good_set (κ := .free) h1 h3 hp.1
  have pS : IsProbabilityMeasure seedsLaw := P657.seeds_probability
  have sM : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have all : ∀ {Q : S12.PrimaryNode → Prop}, MeasurableSet {v | Q v} → MeasurableSet {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Q v} := fun {Q} hQ => by
    have e : {t : S12.PrimaryInput | ∀ a v, t a = .inr v → Q v} = ⋂ a, {t | ∀ v, t a = .inr v → Q v} := by
      ext t; simp only [mem_ofPred_eq, mem_iInter]
    rw [e]; exact .iInter fun a => P1291.inr_measurable hQ a
  let S : Set S12.PrimaryInput := {t | ∀ a v, t a = .inr v → (v.2.2.2.1 = 0 → Lab v)} ∩ ({t | ∀ a v, t a = .inr v → P1291.Up v ∧ Down v} ∩ B)
  have mS : MeasurableSet S := (all lab_measurable).inter ((all (P1291.up_measurable.inter down_measurable)).inter mB)
  have hup : ∀ᵐ ω ∂p.law, ∀ a v, (p.limit ω).tree a = .inr v → P1291.Up v := P1291.transfer h1 h3
    (fun μ _ => (all P1291.up_measurable).nullMeasurableSet) (fun w hw _ L hL v e1 e2 => P1291.up_scaled hw hL e1 e2) hp.1
  have hS : ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ S := by
    filter_upwards [lab_ae h1 h3 hp.1, hup, falling_ae h1 h3 hp.1, aB] with ω a1 a2 a3 a4
    exact ⟨a1, fun a v hv => ⟨a2 a v hv, a3 a v hv⟩, a4⟩
  refine Measure.ae_sum_iff.2 fun bound => ?_
  have h2 : ∀ᵐ x ∂limitChartJoint p L c bound, x.1 ∈ S :=
    (ae_map_iff (measurable_limitJointAt p F L hp c).aemeasurable (mS.preimage measurable_fst)).2
      (ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hS))
  exact h2.mono fun x hx => ⟨hx.1, hx.2.1, (hB _ hx.2.2).2.1⟩

/-- **`P1825.Gap3`.** -/
theorem Gap3_of : CriticalFK.P1825.Gap3 := by
  intro h1 h3 Ω _ p F L hp c hc b i
  filter_upwards [kids_ae h1 h3 hp hc b i, root_out h1 h3 hp hc b i, H21.below_ae h1 h3 hp c hc b i, primary_ae h1 h3 hp,
    absent_ae hp hc b i,
    P1786.root_marks P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of hp c hc b i] with x hk ho hb ⟨hL, hU, hF⟩ hab hr hmode
  set T := continuation c b i x with hT
  -- the node of the primary tree
  have node : ∀ b', b' ≠ [] → ∀ v, T b' = .inr v → ∃ e n, e ≠ [] ∧ H21.Below T x.1 b' e ∧ x.1 e = .inr (n, v.2) := fun b' hb' v hv => by
    rcases hb b' hb' with h | ⟨e, he, h⟩
    · exact absurd (hv.symm.trans h) (by simp)
    · have h5 := h []
      rw [List.append_nil, hv] at h5
      obtain ⟨n, hn⟩ := bare_inr h5
      exact ⟨e, n, he, h, hn⟩
  have lab : ∀ b', b' ≠ [] → Zero T b' → ∀ v, T b' = .inr v → Lab v := fun b' hb' hz v hv => by
    obtain ⟨e, n, he, -, hn⟩ := node b' hb' v hv
    have hs := Zero.last hz
    rw [hv] at hs
    exact lab_code (hL e _ hn hs)
  refine ⟨fun b' _ v k v' => hk hmode b' v k v', fun b' hb' hz v hv m hm => ?_, fun b' hb' hz v hv => (lab b' hb' hz v hv).order,
    fun b' hb' hz v hv => ?_⟩
  · obtain ⟨v0, h0, h0', -⟩ := hr hmode
    have hroot : labelAt T [] m = 1 := by
      unfold labelAt
      rw [h0]
      change (nodeLabels v0 m).elim (fun _ => 1) id = _
      rw [h0', hm]; rfl
    have key : ∀ l, l ≠ [] → Zero T l → (∃ w, T l = .inr w) → labelAt T l m = 1 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => exact fun h => absurd rfl h
      | append_singleton l k ih =>
        rintro - hz ⟨w, hw⟩
        have hs := Zero.last hz
        rw [hw] at hs
        by_cases hl : l = []
        · subst hl
          exact ho hmode k w hw hs m hroot
        · rcases hb l hl with h | ⟨e, he, h⟩
          · exact absurd ((hab l k h).symm.trans hw) (by simp)
          · have e1 : labelAt T l m = labelAt x.1 e m := by
              have := h []
              rw [List.append_nil] at this
              exact bare_label this m
            have h8 := h [k]
            rw [child_under he] at h8
            have e2 : labelAt T (l ++ [k]) m = labelAt x.1 (childAddress e k) m := bare_label h8 m
            rw [hw] at h8
            obtain ⟨n, hn⟩ := bare_inr h8
            have hin : Inherits x.1 (childAddress e k) := by
              unfold P560.Inherits; rw [hn]; exact ⟨rfl, hs⟩
            have hw' : ∃ w, T l = .inr w := by
              cases h9 : T l with
              | inl u => exact absurd ((hab l k h9).symm.trans hw) (by simp)
              | inr w' => exact ⟨w', rfl⟩
            have h10 := ih hl (Zero.init hz) hw'
            rw [e1] at h10
            have h11 : ¬ Present x.1 (childAddress e k) m := fun h => absurd (hF.extra.labels.up e k m hin h) (by
              unfold Present; rw [h10]; exact lt_irrefl _)
            have h12 := (hL _ _ hn hs).pos m
            have h13 : labelAt x.1 (childAddress e k) m = lb (n, w.2) m := by unfold labelAt; rw [hn]; rfl
            rw [e2]
            refine le_antisymm (by rw [h13]; exact h12.2) (not_lt.1 h11)
    have h9 := key b' hb' hz ⟨v, hv⟩
    rw [(lab b' hb' hz v hv).real m]
    unfold labelAt at h9
    rw [hv] at h9
    exact congrArg Sum.inr h9
  · obtain ⟨e, n, -, -, hn⟩ := node b' hb' v hv
    obtain ⟨u1, u2⟩ := hU e _ hn
    exact ⟨(lab b' hb' hz v hv).first, fun t ht => P1291.Up.held (v := (n, v.2)) u1 ht, fun ε hε => Down.low (v := (n, v.2)) u2 hε⟩

end CriticalFK.P1880
#print axioms CriticalFK.P1880.Gap3_of

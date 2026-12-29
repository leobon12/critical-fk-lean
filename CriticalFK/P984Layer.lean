import CriticalFK.P609Plan
import CriticalFK.P460Cells

/-! P984: the final cells of the tree are the two-valued layer at every
zero-boundary node. The outline has three steps: coupling, cells, freshness. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P984
open P25 P25.Tr P609

/-- The layer read directly from the final regions of the tree. -/
def layer (k : Kn) (ω : Om) : S10.Layer :=
  mkL dWin P460.dsk 0 (Rk k one ω) (Fk k one ω)

/-- Equality of the traces and of all genuine cell labels. -/
structure Match (k : Kn) (ω : Om) (u : HField) : Prop where
  trace : (layer k ω).trace = (S44.loopLayer u).trace
  label : ∀ n, S10.CellIndex dWin (layer k ω) n →
    (layer k ω).label n = (S44.loopLayer u).label n

def CouplingStep : Prop := S43.U6_1a → ∀ k : Kn, k.Vk → k.val = (0, 0) →
  ∀ N : Kernel Om HField, Ker k one N →
    ∀ᵐ q ∂(TK k one).P ⊗ₘ N, Match k q.1 q.2

def CellsStep : Prop := ∀ k : Kn, k.Vk → ∀ ω u, Match k ω u → Mt k ω u

def FreshStep : Prop :=
  (∀ k : Kn, k.Vk → k.val = (0, 0) → ∀ N : Kernel Om HField, Ker k one N →
    ∀ᵐ q ∂(TK k one).P ⊗ₘ N, Mt k q.1 q.2) → TreeLayer

theorem Gap1_outline (hC : CouplingStep) (hM : CellsStep) (hF : FreshStep) :
    P609.Gap1 := by
  intro h
  apply hF
  intro k hk h0 N hN
  filter_upwards [hC h k hk h0 N hN] with q hq using hM k hk q.1 q.2 hq

open S10
variable {k : Kn}

/-- Distinct final regions are disjoint, including on exceptional samples. -/
theorem final_disjoint (hk : k.Vk) {ω : Om} {ν μ : Nd}
    (hν : (TK k one).bd (Nn k) ω ν) (hμ : (TK k one).bd (Nn k) ω μ)
    (hne : ν ≠ μ) : Disjoint (V ((TK k one).ch ν ω)) (V ((TK k one).ch μ ω)) :=
  disjoint_left.2 fun _ hz hz' => hne ((ok1 hk).bd_eq hν hμ hz hz')

/-- The connected components of the union are exactly its final regions. -/
theorem component_eq (hk : k.Vk) {ω : Om} {ν : Nd}
    (hν : (TK k one).bd (Nn k) ω ν) {x : ℂ}
    (hx : x ∈ P460.dsk '' V ((TK k one).ch ν ω)) :
    connectedComponentIn (P460.dsk '' Rk k one ω) x =
      P460.dsk '' V ((TK k one).ch ν ω) := by
  have h := ok1 hk
  have hs : ∀ μ, V ((TK k one).ch μ ω) ⊆ H := fun μ => (h.gd μ ω).V_sub
  have ho : ∀ {D : Set ℂ}, IsOpen D → D ⊆ H → IsOpen (P460.dsk '' D) :=
    fun hD hDH => image_open P460.hdsk hD hDH
  let W : Set ℂ := ⋃ μ, ⋃ _ : (TK k one).bd (Nn k) ω μ ∧ μ ≠ ν,
    V ((TK k one).ch μ ω)
  have hWs : W ⊆ H := iUnion_subset fun μ => iUnion_subset fun _ => hs μ
  have hWo : IsOpen W := isOpen_iUnion fun μ => isOpen_iUnion fun _ => (h.gd μ ω).V_open
  have hsub : V ((TK k one).ch ν ω) ⊆ Rk k one ω :=
    fun z hz => mem_iUnion₂.2 ⟨ν, hν, hz⟩
  have hd : Disjoint (P460.dsk '' V ((TK k one).ch ν ω)) (P460.dsk '' W) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    have : b = a := P460.hdsk.2.injOn (hWs hb) (hs ν ha) e
    subst b
    obtain ⟨μ, hμ, hb'⟩ := mem_iUnion₂.1 hb
    exact disjoint_left.1 (final_disjoint hk hν hμ.1 (Ne.symm hμ.2)) ha hb'
  refine Subset.antisymm ?_ ?_
  · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (ho (h.gd ν ω).V_open (hs ν)) (ho hWo hWs) hd ?_
      ⟨x, mem_connectedComponentIn (image_mono hsub hx), hx⟩
    refine (connectedComponentIn_subset _ _).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨μ, hμ, hz'⟩ := mem_iUnion₂.1 hz
    by_cases e : μ = ν
    · left; exact ⟨z, e ▸ hz', rfl⟩
    · right; exact ⟨z, mem_iUnion₂.2 ⟨μ, ⟨hμ, e⟩, hz'⟩, rfl⟩
  · exact ((P460.V_conn (h.gd ν ω)).image _
      (P460.hdsk.1.continuousOn.mono (hs ν))).subset_connectedComponentIn hx (image_mono hsub)

theorem layer_off (hk : k.Vk) (ω : Om) :
    points dWin \ (layer k ω).trace = P460.dsk '' Rk k one ω :=
  mkL_off P460.hdsk ((ok1 hk).rg_open _ ω) ((ok1 hk).rg_sub _ ω)

/-- Every genuine indexed cell comes from a final node, with the same label. -/
theorem cell_node (hk : k.Vk) {ω : Om} {u : HField} (hm : Match k ω u)
    {n : ℕ} (hn : CellIndex dWin (S44.loopLayer u) n) :
    ∃ ν, (TK k one).bd (Nn k) ω ν ∧
      points (cell dWin (S44.loopLayer u) n) = P460.dsk '' V ((TK k one).ch ν ω) ∧
      (S44.loopLayer u).label n = (sta k ν).val.1 := by
  have h := ok1 hk
  have hn' : CellIndex dWin (layer k ω) n := (P460.index_congr hm.trace n).2 hn
  have h1 := index_mem P460.hdsk (h.rg_open _ ω) (h.rg_sub _ ω) hn'
  obtain ⟨⟨z, hz, e⟩, -⟩ := h1
  obtain ⟨ν, hν, hz'⟩ := mem_iUnion₂.1 hz
  refine ⟨ν, hν, ?_, ?_⟩
  · rw [P460.raw_cell hn, ← hm.trace, layer_off hk]
    exact component_eq hk hν ⟨z, hz', e⟩
  · rw [← hm.label n hn', show (layer k ω).label n =
        0 + Fk k one ω (ig P460.dsk (rationalPoint n)) from
        mkL_label P460.hdsk (h.rg_open _ ω) (h.rg_sub _ ω) n hn',
      ← e, ig_left P460.hdsk ((h.gd ν ω).V_sub hz'), zero_add,
      show Fk k one ω z = ((TK k one).vl ν).1 from
        h.vf_eq (by rw [cl_eq hν]; exact hz'), TK_vl]

/-- Every final region contains a rationally indexed cell. -/
theorem node_cell (hk : k.Vk) {ω : Om} {u : HField} (hm : Match k ω u)
    {ν : Nd} (hν : (TK k one).bd (Nn k) ω ν) :
    ∃ n, CellIndex dWin (S44.loopLayer u) n ∧
      points (cell dWin (S44.loopLayer u) n) = P460.dsk '' V ((TK k one).ch ν ω) := by
  have hz : localCoord ((TK k one).ch ν ω) Complex.I ∈ V ((TK k one).ch ν ω) :=
    ⟨_, show 0 < Complex.I.im by simp, rfl⟩
  have hx : P460.dsk (localCoord ((TK k one).ch ν ω) Complex.I) ∈ P460.dsk '' Rk k one ω :=
    ⟨_, mem_iUnion₂.2 ⟨ν, hν, hz⟩, rfl⟩
  rw [← layer_off hk, hm.trace] at hx
  obtain ⟨n, hn⟩ := P202.exists_cell hx
  have hi := P202.index_of_mem hn
  refine ⟨n, hi, ?_⟩
  have h1 := P460.raw_cell hi
  rw [h1] at hn
  rw [h1, connectedComponentIn_eq hn, ← hm.trace, layer_off hk]
  exact component_eq hk hν ⟨_, hz, rfl⟩

/-- Deterministic reading of the matched layer. -/
theorem cells_step : CellsStep := by
  intro k hk ω u hm
  constructor
  · intro ν hν
    obtain ⟨n, hn, he⟩ := node_cell hk hm hν
    obtain ⟨μ, hμ, he', hl⟩ := cell_node hk hm hn
    have hz : localCoord ((TK k one).ch ν ω) Complex.I ∈ V ((TK k one).ch ν ω) :=
      ⟨_, show 0 < Complex.I.im by simp, rfl⟩
    have hx : P460.dsk (localCoord ((TK k one).ch ν ω) Complex.I) ∈
        P460.dsk '' V ((TK k one).ch μ ω) :=
      (he'.symm.trans he).symm ▸ mem_image_of_mem _ hz
    obtain ⟨z, hz', e⟩ := hx
    have ez : z = localCoord ((TK k one).ch ν ω) Complex.I :=
      P460.hdsk.2.injOn (((ok1 hk).gd μ ω).V_sub hz') (((ok1 hk).gd ν ω).V_sub hz) e
    have en : ν = μ := (ok1 hk).bd_eq hν hμ hz (ez ▸ hz')
    exact ⟨n, hn, he, en.symm ▸ hl⟩
  · intro n hn
    obtain ⟨ν, hν, he, -⟩ := cell_node hk hm hn
    exact ⟨ν, hν, he⟩

/-- Uniqueness applies to the prescribed kernel, not merely to a chosen coupling. -/
theorem coupling_step : CouplingStep := by
  intro h k hk h0 N hN
  have := hN.mar
  have := (ok1 hk).prob
  have hR := rgn_k hk one_pos' h0
  have hU := P201.bd_dWin
  have hC := P460.coupling_of P460.hdsk hU hR 0 hN.mar hN.ch
  have hf : Measurable fun q : Om × HField => (fU P460.hdsk 0 q.2, layer k q.1) :=
    ((measurable_fU P460.hdsk 0).comp measurable_snd).prodMk
      ((hR.measL P460.hdsk 0).comp measurable_fst)
  have hg := P201.gap_pos
  have hM := ae_of_ae_map hf.aemeasurable
    ((h.2.1 dWin (Or.inl hU) 0 (2 * heightGap) (2 * heightGap)
      (by positivity) (by positivity) (by linarith)).2 _ hC)
  filter_upwards [hM] with q hq
  constructor
  · have ht := hq.1
    rw [P460.fU_eq] at ht
    exact ht
  · have hl := hq.2
    rw [P460.fU_eq] at hl
    exact hl

/-- Pull back the full-measure event through the fresh-subtree law.
Only the node index is intersected countably; no measurability of `Mt` is needed. -/
theorem fresh_step : FreshStep := by
  intro h N hN
  have hk : Kn.Vk .root := trivial
  have ho := ok1 hk
  have := ho.prob
  have := hN.mar
  refine ae_all_iff.2 fun ν => ?_
  by_cases h0 : (sta .root ν).val = (0, 0)
  · obtain ⟨N', hN', he⟩ := fresh N hN ν
    have := hN'.mar
    have := (ok1 (sta_vk hk ν)).prob
    have hM := h (sta .root ν) (sta_vk hk ν) h0 N' hN'
    have hprod : ∀ᵐ q ∂((Tr0.P.restrict (Tr0.ex ν)).map (cut ν)).prod
        ((TK (sta .root ν) one).P ⊗ₘ N'), Mt (sta .root ν) q.2.1 q.2.2 :=
      Measure.quasiMeasurePreserving_snd.ae hM
    rw [← he] at hprod
    have hp : Measurable fun q : Om × HField => pr (Tr0.ch ν q.1) q.2 :=
      P468.measurable_nodeField ho ν
    have hm : Measurable fun q : Om × HField =>
        (cut ν q.1, (P201.sb ν q.1, pr (Tr0.ch ν q.1) q.2)) :=
      ((meas_cut ν).comp measurable_fst).prodMk
        (((P201.meas_sb ν).comp measurable_fst).prodMk hp)
    have hres := ae_of_ae_map hm.aemeasurable hprod
    have hE : MeasurableSet {q : Om × HField | q.1 ∈ Tr0.ex ν} :=
      measurable_fst (ho.mex ν)
    have hall := (ae_restrict_iff' hE).1 hres
    filter_upwards [hall] with q hq _ hmem using hq hmem
  · exact ae_of_all _ fun _ hzero => (h0 hzero).elim

/-- The layer at every zero-valued node of the tree. -/
theorem Gap1_of : P609.Gap1 := Gap1_outline coupling_step cells_step fresh_step

end CriticalFK.P984

#print axioms CriticalFK.P984.Gap1_of

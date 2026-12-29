import CriticalFK.P1028Geo
import CriticalFK.P1028Addr
import CriticalFK.P987Plan
import CriticalFK.P988Law

/-! P1028: `P987.Gap3`: the loops in the closed region of a node of value zero are the loops of its fresh field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1028
open CriticalFK.P25 CriticalFK.P25.Tr CriticalFK.P201 CriticalFK.P609
open ST3 (LoopCollection Loop Occurrence occurrenceLoop mapCollection)

/-! ## The events of one tree with its field -/

/-- What is needed of a tree with zero boundary values and its field. -/
structure Good (k : Kn) (ω : Om) (u : HField) : Prop where
  sd : (L u).IsSimpleDisjoint
  half : ∀ i : Occurrence (L u), (occurrenceLoop i).trace ⊆ IGBlueprint.half
  cov : Cov u
  cells : Mt k ω u → ∀ ν : Nd, (TK k one).bd (Nn k) ω ν →
    Seen ((TK k one).ch ν ω) (L u) (S49.withEdge (L (shift (pr ((TK k one).ch ν ω) u) (-(sta k ν).val.1))))

theorem ae_good (h : S43.U6_1a) (hf : P987.FinalCells) {k : Kn} (hk : k.Vk) (h0 : k.val = (0, 0)) {N : Kernel Om HField}
    (hN : Ker k one N) : ∀ᵐ q ∂(TK k one).P ⊗ₘ N, Good k q.1 q.2 := by
  have hm : ((TK k one).P ⊗ₘ N).map Prod.snd = P460.zeroLaw := P988.marginal hk hN h0
  have tr : ∀ {p : HField → Prop}, (∀ᵐ u ∂P460.zeroLaw, p u) → ∀ᵐ q ∂(TK k one).P ⊗ₘ N, p q.2 := fun hp => by
    rw [← hm] at hp; exact ae_of_ae_map measurable_snd.aemeasurable hp
  filter_upwards [tr (L_sd h), tr (L_in h), tr (ae_cov h), hf k hk h0 N hN] with q a b c d using ⟨a, b, c, d⟩

/-- Every loop is in the closed region of a final node. -/
theorem Good.node {k : Kn} (hk : k.Vk) {ω : Om} {u : HField} (hg : Good k ω u) (hm : Mt k ω u) (i : Occurrence (L u)) :
    ∃ κ, (TK k one).bd (Nn k) ω κ ∧ (occurrenceLoop i).trace ⊆ closure ((TK k one).ch κ ω '' IGBlueprint.half) := by
  obtain ⟨n, hn, h1⟩ := hg.cov i
  obtain ⟨κ, hκ, e⟩ := hm.2 n hn
  have hG := (ok1 hk).gd κ ω
  rw [e, P460.toHalf_image hG.V_sub, ← img_V hG] at h1
  exact ⟨κ, hκ, h1⟩

/-- **Matching**: the loops of the field in the closed region of a node of value zero are the loops of the field of the node. -/
theorem match_zero {k : Kn} (hk : k.Vk) {ν : Nd} (h0 : (sta k ν).val = (0, 0)) {ω : Om} {u : HField} (hx : ω ∈ (TK k one).ex ν)
    (hg : Good k ω u) (hm : Mt k ω u) (hg' : Good (sta k ν) (sb ν ω) (pr ((TK k one).ch ν ω) u))
    (hm' : Mt (sta k ν) (sb ν ω) (pr ((TK k one).ch ν ω) u)) : Seen ((TK k one).ch ν ω) (L u) (L (pr ((TK k one).ch ν ω) u)) := by
  have hl := zero_nonfinal h0
  have hv := sta_vk hk ν
  have hG := (ok1 hk).gd ν ω
  -- the same loops in the chart of a final node below `ν`
  have two : ∀ κ : Nd, (TK (sta k ν) one).bd (Nn (sta k ν)) (sb ν ω) κ → ∃ Δ : LoopCollection,
      Seen ((TK k one).ch ν ω ∘ (TK (sta k ν) one).ch κ (sb ν ω)) (L u) Δ ∧
        Seen ((TK (sta k ν) one).ch κ (sb ν ω)) (L (pr ((TK k one).ch ν ω) u)) Δ := fun κ hκ => by
    have h1 := hg.cells hm (κ ++ ν) ((bd_below hl hx κ).2 hκ)
    have h2 := hg'.cells hm' κ hκ
    rw [ch_app, sta_app, pr_comp hG ((ok1 hv).gd κ _)] at h1
    exact ⟨_, h1, h2⟩
  refine seen_of hG hg.sd hg'.sd (fun j => (hg'.half j).trans subset_closure) (fun j => ?_) fun i hi => ?_
  · obtain ⟨κ, hκ, hj⟩ := hg'.node hv hm' j
    obtain ⟨Δ, ⟨b, hb⟩, ⟨d, hd⟩⟩ := two κ hκ
    obtain ⟨l, hl⟩ := d.surjective ⟨j, hj⟩
    refine ⟨(b l).1, ?_⟩
    have h3 := (hd l).2.2
    rw [hl] at h3
    rw [(hb l).2.2, h3, image_comp]
  · obtain ⟨μ, hμ, h1⟩ := hg.node hk hm i
    rcases below_or hk hl hx hμ with ⟨κ, rfl⟩ | hd
    · have hκ := (bd_below hl hx κ).1 hμ
      obtain ⟨Δ, ⟨b, hb⟩, ⟨d, hd⟩⟩ := two κ hκ
      rw [ch_app] at h1
      obtain ⟨l, hl⟩ := b.surjective ⟨i, h1⟩
      refine ⟨(d l).1, ?_⟩
      have h3 := (hb l).2.2
      rw [hl] at h3
      rw [(hd l).2.2, h3, image_comp]
    · exact (no_common ((ok1 hk).gd μ ω) hG hd (hg.sd.1 i) h1 hi).elim

/-- **`P987.Gap3`.** -/
theorem Gap3_of : CriticalFK.P987.Gap3 := by
  intro h ht hf N hN
  have hk : Kn.Vk .root := trivial
  filter_upwards [ae_good h hf hk rfl hN, ae_below hk (R := Good) (fun k hk h0 N hN => ae_good h hf hk h0 hN) hN,
    P987.root_mate ht hN, ht N hN] with q h1 h2 h3 h4 ν h0 hx
  exact match_zero hk h0 hx h1 h3 (h2 ν h0 hx) (h4 ν h0 hx)

end CriticalFK.P1028

#print axioms CriticalFK.P1028.Gap3_of

import CriticalFK.P1864LayerAe
import CriticalFK.P1862Transfer
import CriticalFK.P211Read

/-! P1901, from the layer of a node to the cells of its disk. A connected open part of the region of a caller which misses the full layer of the node
lies in one cell of the full layer of the disk, also if it contains the pole (`in_cell`); the layer with the outside is connected (`conn_ae`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1901
open S10 S11 P223 P227 P1864

theorem pre_connected {q : QuantumChart} {D : Window} (h : Fits q D) {I : Set Sph} (hI : I ⊆ q.embed '' IGBlueprint.D) (hc : IsPreconnected I) :
    IsPreconnected {z ∈ IGBlueprint.D | q.embed z ∈ I} := by
  have hK : IsCompact cB := by rw [cB_eq]; exact isCompact_closedBall _ _
  have := isCompact_iff_compactSpace.1 hK
  let g : cB → Sph := fun z => q.embed z
  have hg : Continuous g := q.continuous_embed.comp continuous_subtype_val
  have hi : Function.Injective g := fun a b e => Subtype.ext (h.2 a.2 b.2 e)
  have h1 : IsPreconnected (g ⁻¹' I) := hc.preimage_of_isClosedMap hi hg.isClosedMap fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hI hx
    exact ⟨⟨z, D_cB hz⟩, rfl⟩
  have e : {z ∈ IGBlueprint.D | q.embed z ∈ I} = Subtype.val '' (g ⁻¹' I) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨z, D_cB h1⟩, h2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, hw⟩
      obtain ⟨y, hy, e⟩ := hI hw
      have : y = w.1 := h.2 (D_cB hy) w.2 e
      exact this ▸ hy
  rw [e]; exact h1.image _ continuous_subtype_val.continuousOn

/-- **Back to the disk.** -/
theorem in_cell {q : QuantumChart} {D : Window} (h : Fits q D) {A B : Layer} (hF : FullIn q D A B) (hA : IsConnected (A.trace ∪ (points dWin)ᶜ))
    {I : Set Sph} (hI : I ⊆ q.embed '' IGBlueprint.D) (ho : IsOpen I) (hc : IsConnected I) (hB : ∀ z : ℂ, pt z ∈ I → z ∉ B.trace) :
    ∃ i, CellIndex dWin A i ∧ I ⊆ q.embed '' points (cell dWin A i) := by
  set E := {z ∈ IGBlueprint.D | q.embed z ∈ I} with hE
  have hEo : IsOpen E := isOpen_ball.inter (ho.preimage q.continuous_embed)
  have hoff : ∀ z ∈ E, q.embed z ≠ pole → z ∉ A.trace := fun z hz hp ht => by
    have h1 : z ∈ points (offPole q) := mem_offPole.2 ⟨hz.1, hp⟩
    refine hB (q.coord z) ?_ (((hF z h1).1).1 ht)
    have h3 : pt (q.coord z) = q.embed z := by
      rw [points_offPole, poles_closed] at h1
      exact IGBlueprint.Lib.N17_2Chart.pt_value h1.2
    rw [h3]; exact hz.2
  have hall : ∀ z ∈ E, z ∉ A.trace := fun z hz ht => by
    have hp : q.embed z = pole := by_contra fun hp => hoff z hz hp ht
    obtain ⟨y, hy, hy1, hy2⟩ := hA.isPreconnected E {z}ᶜ hEo isOpen_compl_singleton (fun y _ => (em (y = z)).elim (fun e => Or.inl (e ▸ hz)) Or.inr)
      ⟨z, Or.inl ht, hz⟩ ⟨2, Or.inr (by rw [P212.pD]; exact fun h => by have := mem_D.1 h; norm_num at this), fun e => by
        have := mem_D.1 hz.1; rw [← (e : (2 : ℂ) = z)] at this; norm_num at this⟩
    rcases hy with hy | hy
    · refine hoff y hy1 (fun e => hy2 ?_) hy
      exact h.2 (D_cB hy1.1) (D_cB hz.1) (e.trans hp.symm)
    · exact hy (by rw [P212.pD]; exact hy1.1)
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨z, hz, rfl⟩ := hI hx
  obtain ⟨n, hn, hs⟩ := P211.conn_in_cell (V := dWin) (A := A) (E := E) ⟨z, hz, hx⟩ (pre_connected h hI hc.isPreconnected)
    fun y hy => ⟨by rw [P212.pD]; exact hy.1, hall y hy⟩
  refine ⟨n, hn, fun x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hI hx
  exact ⟨z, hs ⟨hz, hx⟩, rfl⟩

open K13 P1832 P1853

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

theorem mean_int_ae (hC : S02.CLE4SphereLaw) (h6 : P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → ∃ z : ℤ, (caller r.2.1 n).node.mean = z := by
  filter_upwards [field_ae hC h6 (P231.ae_fair P201.U6_1a_new h6.1 h6.2.1) hΛ hq] with r f n hn
  obtain ⟨m, t, a', V, hC, e⟩ := P231.slot_at hn.1
  have hp := hC.present
  unfold caller
  rw [e]
  rw [P231.caller_node hC.wall] at hp ⊢
  exact P231.present_int f (P231.occurs_of f hC.wall hC.parity) t a' hp

/-- **The layers of the disks are connected to the rim.** -/
theorem conn_ae (hC : S02.CLE4SphereLaw) (h6 : P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → IsConnected ((diskLayer r n).trace ∪ (points dWin)ᶜ) := by
  have hg := heightGap_pos
  have hQ : P1862.OnFresh fun _ c h => IsConnected ((fullLayer dWin c h).trace ∪ (points dWin)ᶜ) := fun P hP c => by
    have := hP.1
    have hT : TwoValuedMap dWin (c * heightGap) (2 * heightGap) (2 * heightGap) (fullLayer dWin c) :=
      P201.U6_1a_new.1.1 dWin P212.dir_disk (c * heightGap) _ _ (by linarith) (by linarith) (by linarith)
    exact Measure.quasiMeasurePreserving_snd.ae ((P212.map_spec hT).1.mono fun T h => h.2.2.1)
  filter_upwards [P1862.transfer P158.l44 hQ Λ q inferInstance hΛ hq, mean_int_ae hC h6 hΛ hq] with r a b n hn
  obtain ⟨z, hz⟩ := b n hn
  exact a n hn z hz

end CriticalFK.P1901

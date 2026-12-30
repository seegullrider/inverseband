import BlochApprox.ND.SecondOrder
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The penalized observable on a product with the scalar parameter. -/

open Set Filter
open scoped Topology

noncomputable section
namespace BlochApprox.ND

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def score (A D : E → ℝ) (K : ℝ) (p : ℝ × E) := D p.2 - K * (A p.2 - p.1)^2

variable {A D : E → ℝ} {K : ℝ}

theorem score_smooth (hA : ContDiffAt ℝ 2 A 0) (hD : ContDiffAt ℝ 2 D 0) :
    ContDiffAt ℝ 2 (score A D K) 0 := by
  have ha : ContDiffAt ℝ 2 (fun p : ℝ × E => A p.2) 0 := hA.comp (0 : ℝ × E) contDiffAt_snd
  have hd : ContDiffAt ℝ 2 (fun p : ℝ × E => D p.2) 0 := hD.comp (0 : ℝ × E) contDiffAt_snd
  exact hd.sub (contDiffAt_const.mul ((ha.sub contDiffAt_fst).pow 2))

theorem bend_smul (J : E → ℝ) (x z : E) (s : ℝ) :
    bend J x (s • z) = s^2 * bend J x z := by
  simp only [bend, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, sq, mul_assoc]

theorem score_bend (hA : ContDiffAt ℝ 2 A 0) (hD : ContDiffAt ℝ 2 D 0)
    (ha : A 0 = 0) (z : E) (hz : fderiv ℝ A 0 z = 0) :
    bend (score A D K) 0 (0,z) = bend D 0 z := by
  let f (s : ℝ) := A (s • z)
  let g (s : ℝ) := fderiv ℝ A (s • z) z
  let h (s : ℝ) := fderiv ℝ D (s • z) z
  let J := score A D K
  have hs : ContDiffAt ℝ 2 J 0 := score_smooth hA hD
  have eq : (fun s : ℝ => fderiv ℝ J (s • ((0,z) : ℝ × E)) (0,z)) =ᶠ[𝓝 0]
      fun s => h s - K * (2 * f s * g s) := by
    have near (v : E) : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 (0:E)) := by
      simpa using ((continuous_id.smul continuous_const : Continuous
        (fun s : ℝ => s • v)).tendsto 0)
    have near' : Tendsto (fun s : ℝ => s • ((0,z) : ℝ × E)) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.smul continuous_const : Continuous
        (fun s : ℝ => s • ((0,z) : ℝ × E))).tendsto 0)
    filter_upwards [(near z).eventually (hA.eventually (by norm_num)),
      (near z).eventually (hD.eventually (by norm_num)), near'.eventually (hs.eventually (by norm_num))]
      with s ha' hd' hj'
    have df : HasDerivAt f (g s) s := along_first (ha'.differentiableAt (by norm_num))
    have dd : HasDerivAt (fun t : ℝ => D (t • z)) (h s) s :=
      along_first (hd'.differentiableAt (by norm_num))
    apply (along_first (hj'.differentiableAt (by norm_num))).unique
    simpa [J,score,f] using dd.sub ((df.pow 2).const_mul K)
  have df : HasDerivAt f (g 0) 0 := along_first (by simpa using hA.differentiableAt (by norm_num))
  have dg : HasDerivAt g (bend A 0 z) 0 := by
    simpa [g] using along_second (z := z) (s := 0) (J := A) (by simpa using hA)
  have dh : HasDerivAt h (bend D 0 z) 0 := by
    simpa [h] using along_second (z := z) (s := 0) (J := D) (by simpa using hD)
  have dj := along_second (z := ((0,z) : ℝ × E)) (s := 0) (J := J) (by simpa using hs)
  rw [zero_smul] at dj
  apply dj.unique
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  simpa [f,g,ha,hz] using dh.sub (((df.const_mul 2).mul dg).const_mul K)

/-- On a compact family of normalized fields, a large second variation of D
forces a positive second variation of the score in a feasible direction. -/
theorem uniform_score {I : Type*} {S : Set (E × (I → E))} (hS : IsCompact S)
    (hA : ContDiffAt ℝ 2 A 0) (hD : ContDiffAt ℝ 2 D 0) (ha : A 0 = 0)
    (hd : D 0 = 0) (hd' : fderiv ℝ D 0 = 0)
    (dir : ∀ x ∈ S, 0 < bend D 0 x.1 →
      ∃ i, 0 < bend D 0 (x.2 i) ∧ fderiv ℝ A 0 (x.2 i) = 0) {b : ℝ} (hb : 0 < b) :
    ∃ δ > 0, ∀ x ∈ S, ∀ t m : ℝ, 0 < t → t < δ → 0 < m → m ≤ 2*t →
      b*t^2 ≤ D (m • x.1) →
      ContDiffAt ℝ 2 (score A D K) (t,m • x.1) ∧
      ∃ i, 0 < bend (score A D K) (t,m • x.1) (0,m • x.2 i) := by
  let J := score A D K
  have hj : ContDiffAt ℝ 2 J 0 := score_smooth hA hD
  let P := fun (u : ℝ × ℝ × ℝ) (x : E × (I → E)) =>
    ContDiffAt ℝ 2 D (u.2.2 • x.1) ∧ ContDiffAt ℝ 2 J (u.1,u.2.1 • x.1) ∧
      (b/2 ≤ bend D (u.2.2 • x.1) x.1 → ∃ i, 0 < bend J (u.1,u.2.1 • x.1) (0,x.2 i))
  have near : ∀ᶠ u in 𝓝 ((0,0,0) : ℝ × ℝ × ℝ), ∀ x ∈ S, P u x := by
    apply hS.eventually_forall_of_forall_eventually
    intro x hx
    let p := (((0,0,0) : ℝ × ℝ × ℝ), x)
    have tD : Tendsto (fun z : (ℝ × ℝ × ℝ) × E × (I → E) => z.1.2.2 • z.2.1)
        (𝓝 p) (𝓝 0) := by
      have c : Continuous (fun z : (ℝ × ℝ × ℝ) × E × (I → E) => z.1.2.2 • z.2.1) := by fun_prop
      simpa [p] using c.tendsto p
    have tJ : Tendsto (fun z : (ℝ × ℝ × ℝ) × E × (I → E) => (z.1.1,z.1.2.1 • z.2.1))
        (𝓝 p) (𝓝 0) := by
      have c : Continuous (fun z : (ℝ × ℝ × ℝ) × E × (I → E) => (z.1.1,z.1.2.1 • z.2.1)) := by fun_prop
      simpa [p] using c.tendsto p
    refine (tD.eventually (hD.eventually (by norm_num))).and
      ((tJ.eventually (hj.eventually (by norm_num))).and ?_)
    rcases lt_or_ge (bend D 0 x.1) (b/2) with h|h
    · have hlim := tD.prodMk_nhds ((continuous_fst.comp continuous_snd).tendsto p)
      filter_upwards [hlim.eventually ((bend_continuous hD x.1).eventually (gt_mem_nhds h))]
        with z hz hz'
      exact False.elim (not_le.mpr hz hz')
    obtain ⟨i,hi,he⟩ := dir _ hx (lt_of_lt_of_le (by positivity) h)
    have hp : 0 < bend J 0 (0,x.2 i) := by
      unfold J
      rwa [score_bend hA hD ha _ he]
    have c : Continuous (fun z : (ℝ × ℝ × ℝ) × E × (I → E) => ((0,z.2.2 i) : ℝ × E)) := by fun_prop
    have hlim := tJ.prodMk_nhds (c.tendsto p)
    filter_upwards [hlim.eventually ((bend_continuous hj (0,x.2 i)).eventually (lt_mem_nhds hp))]
      with z hz _
    exact ⟨i,hz⟩
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨r/2,by positivity,fun x hx t m ht htr hm hmt hDlo => ?_⟩
  have hh (u : ℝ) (hu : u ∈ Icc (0 : ℝ) m) : P (t,m,u) x := by
    apply H (y := (t,m,u)) _ x hx
    simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos ht,abs_of_pos hm,
      abs_of_nonneg hu.1]
    exact ⟨by linarith, by linarith, by linarith [hu.2]⟩
  obtain ⟨u,hu,eq⟩ := quadratic_ray hd hd' hm (w := x.1) fun u hu => (hh u hu).1
  obtain ⟨_,hsm,hdz⟩ := hh u (Ioo_subset_Icc_self hu)
  have hm' := pow_le_pow_left₀ hm.le hmt 2
  have high : b/2 ≤ bend D (u • x.1) x.1 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
    linarith only [eq,hDlo,mul_le_mul_of_nonneg_left hm' hb.le]
  obtain ⟨i,hi⟩ := hdz high
  refine ⟨hsm,i,?_⟩
  rw [show ((0,m • x.2 i) : ℝ × E) = m • ((0,x.2 i) : ℝ × E) by simp [Prod.smul_mk],
    bend_smul]
  exact mul_pos (sq_pos_of_pos hm) hi

end BlochApprox.ND

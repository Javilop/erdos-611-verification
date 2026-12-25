import JSP496.R03_Closure

/-!
Verification of both parts of problem 611. A corollary for variable c
characterizes when the threshold is sublinear. The parameter c can tend
to either endpoint and need not be monotone.
-/
open JSP496 Filter SimpleGraph
open scoped Asymptotics
namespace Review611

theorem first :
    ¬ (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ)) :=
  R01_neg

def answer (_ : ℝ) (n : ℕ) : ℝ := n

theorem second :
    ∀ c : ℝ, 0 < c → c < 1 →
      (fun n ↦ (cliqueThreshold c n : ℝ)) =Θ[atTop] answer c :=
  R02_theta

/-- Abbreviate the defining property, keeping the strict inequality. -/
def sufficient (c : ℝ) (n k : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), AllMaximalCliquesAtLeast G (k : ℝ) →
    (G.cliqueTransversalNumber : ℝ) < (1 - c) * (n : ℝ)

theorem attains (c : ℝ) (n : ℕ) : sufficient c n (cliqueThreshold c n) := by
  have hn : {k | sufficient c n k}.Nonempty := by
    refine ⟨n+1, ?_⟩
    intro G hG
    obtain ⟨k, hk, hkn⟩ := exists_clique_size G
    have hh := hG k hk
    have hh' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    push_cast at hh
    linarith
  exact Nat.sInf_mem hn

theorem monotone (n : ℕ) : Monotone (fun c : ℝ => cliqueThreshold c n) := by
  intro a b hab
  apply Nat.sInf_le
  intro G hG
  exact (attains b n G hG).trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub_left hab 1) (Nat.cast_nonneg _))

/-- The complement of any set of size floor(c*n)+1 meets all cliques
of size at least floor(c*n)+2. -/
theorem upper (c : ℝ) (n : ℕ) :
    cliqueThreshold c n ≤ ⌊c * (n : ℝ)⌋₊ + 2 := by
  classical
  apply Nat.sInf_le
  intro G hG
  let m := ⌊c * (n : ℝ)⌋₊ + 1
  obtain ⟨k,hk,hkn⟩ := exists_clique_size G
  have hmk : m+1 ≤ k := by exact_mod_cast hG k hk
  have hm : m ≤ n := by omega
  obtain ⟨T,_,ht⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := m) (by simpa using hm)
  have htau : G.IsCliqueTransversal Tᶜ := by
    intro s hs
    by_contra! h
    have hsub : s ⊆ T := fun i hi => by simpa using h i hi
    have hsle := Finset.card_le_card hsub
    have hsge : m+1 ≤ s.card := by
      exact_mod_cast hG s.card ⟨s,hs.1,rfl⟩
    omega
  have hct := (transversal_number_spec G).2 _ htau
  rw [Finset.card_compl, Fintype.card_fin, ht] at hct
  have hreal : (G.cliqueTransversalNumber : ℝ) ≤ (n:ℝ) - (m:ℝ) := by
    rw [← Nat.cast_sub hm]
    exact_mod_cast hct
  have hfloor : c * n < (m:ℝ) := by
    simpa [m] using Nat.lt_floor_add_one (c * (n:ℝ))
  linarith

theorem uniform_lower (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, a ≤ c →
      δ * n < (cliqueThreshold c n : ℝ) := by
  obtain ⟨δ, hδ, he⟩ := T07_threshold_witness O04_linear_all_c a ha ha1
  have hw : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (δ * n) ∧ (1-a) * n < (G.cliqueTransversalNumber : ℝ) := by
    filter_upwards [he] with n hn
    obtain ⟨G, hmis, h2, ht⟩ := hn
    obtain ⟨h1, _, h3⟩ := B02_complement_bridge G h2
    exact ⟨Gᶜ, (h1 _).mp hmis, (h3 _).mp ht⟩
  refine ⟨δ,hδ,?_⟩
  filter_upwards [R02_threshold_bounds_from_witness a δ ha ha1 hδ hw] with n hn c hc
  exact hn.1.trans_le (by exact_mod_cast monotone n hc)

/-- With a varying parameter the threshold is sublinear exactly when
the parameter goes to zero. -/
theorem sublinear (c : ℕ → ℝ) (hc : ∀ n, 0 < c n ∧ c n < 1) :
    Tendsto (fun n => (cliqueThreshold (c n) n : ℝ) / n) atTop (nhds 0) ↔
      Tendsto c atTop (nhds 0) := by
  constructor
  · intro ht
    apply tendsto_order.mpr
    constructor
    · exact fun a ha => Eventually.of_forall fun n => ha.trans (hc n).1
    intro b hb
    by_cases h : b < 1
    · obtain ⟨δ,hd,hev⟩ := uniform_lower b hb h
      filter_upwards [hev, (tendsto_order.mp ht).2 δ hd,
          eventually_gt_atTop (0:ℕ)] with n hn hsmall hpos
      by_contra! hbc
      have hh := hn (c n) hbc
      have hnr : 0 < (n:ℝ) := by exact_mod_cast hpos
      exact hh.not_ge ((div_lt_iff₀ hnr).mp hsmall).le
    · exact Eventually.of_forall fun n => (hc n).2.trans_le (le_of_not_gt h)
  · intro ht
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans_le (by positivity)
    intro b hb
    have hh : ∀ᶠ n : ℕ in atTop, 4/b < (n:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4/b))
    filter_upwards [(tendsto_order.mp ht).2 (b/2) (by linarith), hh,
      eventually_gt_atTop (0:ℕ)] with n he hn hpos
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hpos
    have hu : (cliqueThreshold (c n) n : ℝ) ≤ (⌊c n * (n:ℝ)⌋₊:ℝ) + 2 := by
      exact_mod_cast upper (c n) n
    have hfloor := Nat.floor_le (mul_nonneg (hc n).1.le hnr.le)
    apply (div_lt_iff₀ hnr).mpr
    linarith [mul_lt_mul_of_pos_right he hnr, (div_lt_iff₀ hb).mp hn]

end Review611

#print axioms JSP496.transversal_number_spec
#print axioms JSP496.B02_complement_bridge
#print axioms JSP496.O04_linear_all_c
#print axioms JSP496.T04_incidence
#print axioms JSP496.T07_threshold_witness
#print axioms JSP496.R01_strong
#print axioms JSP496.R01_neg
#print axioms JSP496.R02_theta
#print axioms JSP496.erdos_611_all_targets
#print axioms JSP496.partI_matches_upstream
#print axioms JSP496.partII_matches_upstream
#print axioms Review611.first
#print axioms Review611.second
#print axioms Review611.attains
#print axioms Review611.monotone
#print axioms Review611.upper
#print axioms Review611.uniform_lower
#print axioms Review611.sublinear

-- Each changed type must itself elaborate.
example : True := by
  let _target : Prop := ∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ)
  fail_if_success
    have _changed : _target := Review611.first
  let _target : Prop := ¬ (∀ c ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ))
  fail_if_success
    have _changed : _target := Review611.first
  let _target : Prop := ¬ (∀ c > (0 : ℝ), ∀ ε ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ))
  fail_if_success
    have _changed : _target := Review611.first
  let _target : Prop := ¬ (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ))
  fail_if_success
    have _changed : _target := Review611.first
  let _target : Prop := ¬ (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (ε * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ))
  fail_if_success
    have _changed : _target := Review611.first
  let _target : Prop := ¬ (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) < ε * (n : ℝ))
  fail_if_success
    have _changed : _target := Review611.first
  let _target : Prop := ¬ (∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G (c * (n : ℝ)) →
        (G.cliqueTransversalNumber : ℝ) ≤ c * (n : ℝ))
  fail_if_success
    have _changed : _target := Review611.first
  let _target : Prop := ∀ c : ℝ, 0 ≤ c → c < 1 →
      (fun n ↦ (cliqueThreshold c n : ℝ)) =Θ[atTop] Review611.answer c
  fail_if_success
    have _changed : _target := Review611.second
  let _target : Prop := ∀ c : ℝ, 0 < c → c ≤ 1 →
      (fun n ↦ (cliqueThreshold c n : ℝ)) =Θ[atTop] Review611.answer c
  fail_if_success
    have _changed : _target := Review611.second
  let _target : Prop := ∀ c : ℝ, 0 < c → c < 1 →
      (fun n ↦ (cliqueThreshold (c/2) n : ℝ)) =Θ[atTop] Review611.answer c
  fail_if_success
    have _changed : _target := Review611.second
  let _target : Prop := ∀ c : ℝ, 0 < c → c < 1 →
      (fun n ↦ (cliqueThreshold c n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)^2)
  fail_if_success
    have _changed : _target := Review611.second
  trivial

example (c : ℕ → ℝ) (_hc : ∀ n, 0 < c n ∧ c n < 1) : True := by
  let _target : Prop := Tendsto (fun n => (cliqueThreshold (c n) n : ℝ)) atTop (nhds 0) ↔
      Tendsto c atTop (nhds 0)
  fail_if_success
    have _changed : _target := Review611.sublinear c _hc
  let _target : Prop := Tendsto (fun n => (cliqueThreshold (c n) n : ℝ) / n) atTop (nhds 1) ↔
      Tendsto c atTop (nhds 0)
  fail_if_success
    have _changed : _target := Review611.sublinear c _hc
  let _target : Prop := Tendsto (fun n => (cliqueThreshold (c n) n : ℝ) / n) atTop (nhds 0) ↔
      Tendsto (fun n => c n + 1) atTop (nhds 0)
  fail_if_success
    have _changed : _target := Review611.sublinear c _hc
  trivial

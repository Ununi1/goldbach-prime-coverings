import Mathlib.Data.Nat.Prime.Basic

/-!
# Two exact odd-prime covering thresholds
Problem and weighted counting method: Math Discoveries, Goldbach residue coverings
(https://mathdiscoveries.org/walkthroughs/goldbach-residue-coverings).
Independent definitions and proof. The search is untrusted. All certificate
inequalities, prime bounds and witnesses below are recomputed by the kernel.
-/
namespace PrimeCover

/-- A single residue per odd prime d ≤ y. In the strict case d ≠ p is required. -/
def Covers (y z : ℕ) (a : ℕ → ℕ) (strict : Bool) : Prop :=
  ∀ p : ℕ, 3 ≤ p → p ≤ z → p.Prime →
    ∃ d : ℕ, 3 ≤ d ∧ d ≤ y ∧ d.Prime ∧ p % d = a d % d ∧ (strict = true → d ≠ p)

/-- The maximum is taken over odd *prime* endpoints. -/
def Exact (y z : ℕ) (strict : Bool) : Prop :=
  3 ≤ z ∧ z.Prime ∧ (∃ a, Covers y z a strict) ∧
  ∀ t : ℕ, 3 ≤ t → t.Prime → (∃ a, Covers y t a strict) → t ≤ z

abbrev Rows := List (ℕ × ℕ)

def mass : Rows → ℕ
  | [] => 0
  | (_,w) :: rest => w + mass rest

def score (d r : ℕ) : Rows → ℕ
  | [] => 0
  | (p,w) :: rest => (if p % d = r then w else 0) + score d r rest

def hits (a : ℕ → ℕ) (p w : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => (if p % d = a d % d then w else 0) + hits a p w ds

def received (a : ℕ → ℕ) (ws : Rows) : List ℕ → ℕ
  | [] => 0
  | d :: ds => score d (a d % d) ws + received a ws ds

theorem hit_bound {a : ℕ → ℕ} {p w d : ℕ} {ds : List ℕ}
    (hd : d ∈ ds) (he : p % d = a d % d) : w ≤ hits a p w ds := by
  induction ds with
  | nil => simp at hd
  | cons x xs ih =>
    rcases List.mem_cons.mp hd with rfl|h
    · simp [hits,he]
    · have := ih h
      rw [hits]
      omega

theorem distribute (a : ℕ → ℕ) (p w : ℕ) (rest : Rows) (ds : List ℕ) :
    received a ((p,w)::rest) ds = hits a p w ds + received a rest ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [received, score, ih, hits, received]
    omega

theorem count_bound {a : ℕ → ℕ} {ws : Rows} {ds : List ℕ}
    (h : ∀ e ∈ ws, ∃ d ∈ ds, e.1 % d = a d % d) : mass ws ≤ received a ws ds := by
  induction ws with
  | nil => exact Nat.zero_le _
  | cons e ws ih =>
    obtain ⟨p,w⟩ := e
    obtain ⟨d,hd,he⟩ := h (p,w) (by simp)
    rw [mass,distribute]
    exact Nat.add_le_add (hit_bound hd he) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

def peak (ws : Rows) (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => max (score d r ws) (peak ws d r)

theorem le_peak {r n : ℕ} (ws : Rows) (d : ℕ) (hr : r < n) :
    score d r ws ≤ peak ws d n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [peak]
    by_cases h : r = n
    · subst r
      exact le_max_left _ _
    · exact le_trans (ih (by omega)) (le_max_right _ _)

def capacity (ws : Rows) : List ℕ → ℕ
  | [] => 0
  | d :: ds => peak ws d d + capacity ws ds

theorem cap_bound (a : ℕ → ℕ) (ws : Rows) (ds : List ℕ) (hp : ∀ d ∈ ds, 0 < d) :
    received a ws ds ≤ capacity ws ds := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    rw [received,capacity]
    exact Nat.add_le_add (le_peak ws d (Nat.mod_lt _ (hp d (by simp))))
      (ih fun b hb => hp b (List.mem_cons_of_mem _ hb))

/-- A branch fixes a few residues. Its weighted targets all escape those
residues, and even the sum of the individual maxima is too small. -/
def Valid (y t : ℕ) (fixed : Rows) (ds : List ℕ) (ws : Rows) : Prop :=
  (∀ e ∈ ws, 3 ≤ e.1 ∧ e.1 ≤ t ∧ e.1.Prime ∧ ∀ b ∈ fixed, e.1 % b.1 ≠ b.2) ∧
  (∀ d ∈ List.range (y+1), 3 ≤ d → d.Prime → d ∈ (ds ++ fixed.map Prod.fst)) ∧
  (∀ d ∈ ds, 0 < d) ∧ capacity ws ds < mass ws

instance (y t : ℕ) (fixed : Rows) (ds : List ℕ) (ws : Rows) :
    Decidable (Valid y t fixed ds ws) := by unfold Valid; infer_instance

theorem block {y t : ℕ} {fixed : Rows} {ds : List ℕ} {ws : Rows}
    (cert : Valid y t fixed ds ws) {a : ℕ → ℕ}
    (hc : Covers y t a false) (ha : ∀ b ∈ fixed, a b.1 % b.1 = b.2) : False := by
  obtain ⟨hp,hd,hn,hlt⟩ := cert
  apply Nat.not_le_of_lt hlt
  apply le_trans _ (cap_bound a ws ds hn)
  apply count_bound
  intro e he
  obtain ⟨h1,h2,h3,h4⟩ := hp e he
  obtain ⟨d,h5,h6,h7,heq,_⟩ := hc _ h1 h2 h3
  rcases List.mem_append.mp (hd d (List.mem_range.mpr (by omega)) h5 h7) with h|h
  · exact ⟨d,h,heq⟩
  · obtain ⟨b,hb,hb'⟩ := List.mem_map.mp h
    change b.1 = d at hb'
    subst d
    exact False.elim (h4 b hb (heq.trans (ha b hb)))

def Lower (y z : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ p < z+1, 3 ≤ p → Nat.Prime p →
    ∃ d < y+1, 3 ≤ d ∧ Nat.Prime d ∧ p % d = a d % d ∧ d ≠ p

instance (y z : ℕ) (a : ℕ → ℕ) : Decidable (Lower y z a) := by unfold Lower; infer_instance

theorem finish {y z t : ℕ} {a : ℕ → ℕ} (hz : 3 ≤ z) (hp : z.Prime)
    (hgap : ∀ p < t, z < p → ¬ Nat.Prime p)
    (lo : Lower y z a) (hi : ∀ b, ¬ Covers y t b false) (strict : Bool) :
    Exact y z strict := by
  refine ⟨hz,hp,⟨a,?_⟩,?_⟩
  · intro p h1 h2 h3
    obtain ⟨d,h4,h5,h6,h7,h8⟩ := lo p (by omega) h1 h3
    exact ⟨d,h5,by omega,h6,h7,fun _ => h8⟩
  · rintro x _ hx ⟨b,hb⟩
    by_contra h
    have htx : t ≤ x := by
      by_contra h'
      exact hgap x (by omega) (by omega) hx
    apply hi b
    intro p h1 h2 h3
    obtain ⟨d,h4,h5,h6,h7,_⟩ := hb p h1 (by omega) h3
    exact ⟨d,h4,h5,h6,h7,by simp⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def residues23 : ℕ → ℕ
  | 3 => 2
  | 5 => 2
  | 7 => 5
  | 11 => 7
  | 13 => 5
  | 17 => 9
  | 19 => 3
  | 23 => 13
  | _ => 0

theorem lower23 : Lower 23 157 residues23 := by decide +kernel

-- Total weight 58, maximum available 53.
private theorem branch23_0 : Valid 23 163 [(3,0)] [5, 7, 11, 13, 17, 19, 23]
    [(5,1),(7,1),(11,2),(13,1),(17,2),(19,1),(23,2),(29,2),(31,2),(37,1),(41,2),(43,2),(47,2),(53,2),(59,2),(61,1),(67,2),(71,2),(73,2),(79,1),(83,1),(89,2),(97,1),(101,2),(103,1),(107,2),(109,2),(113,2),(127,1),(131,2),(137,1),(139,2),(149,2),(151,1),(157,1),(163,2)] := by decide +kernel

-- Total weight 50, maximum available 49.
private theorem branch23_1 : Valid 23 163 [(3,1)] [5, 7, 11, 13, 17, 19, 23]
    [(5,2),(11,1),(17,3),(23,2),(29,3),(41,4),(47,3),(53,4),(59,4),(71,3),(83,2),(89,4),(101,3),(107,3),(113,4),(131,1),(137,2),(149,2)] := by decide +kernel

-- Total weight 11, maximum available 9.
private theorem branch23_20 : Valid 23 163 [(3,2),(5,0)] [7, 11, 13, 17, 19, 23]
    [(7,1),(37,1),(43,1),(61,1),(67,1),(73,1),(79,1),(97,1),(103,1),(109,1),(127,1)] := by decide +kernel

-- Total weight 11, maximum available 9.
private theorem branch23_21 : Valid 23 163 [(3,2),(5,1)] [7, 11, 13, 17, 19, 23]
    [(3,1),(13,1),(43,1),(67,1),(73,1),(79,1),(97,1),(103,1),(109,1),(127,1),(163,1)] := by decide +kernel

-- Total weight 16, maximum available 15.
private theorem branch23_22 : Valid 23 163 [(3,2),(5,2)] [7, 11, 13, 17, 19, 23]
    [(3,1),(13,2),(19,1),(31,1),(43,2),(73,2),(79,1),(103,2),(109,1),(139,1),(163,2)] := by decide +kernel

-- Total weight 19, maximum available 16.
private theorem branch23_23 : Valid 23 163 [(3,2),(5,3)] [7, 11, 13, 17, 19, 23]
    [(7,2),(19,1),(31,2),(37,1),(61,2),(67,2),(79,2),(97,2),(127,2),(139,1),(151,1),(157,1)] := by decide +kernel

-- Total weight 9, maximum available 8.
private theorem branch23_24 : Valid 23 163 [(3,2),(5,4)] [7, 11, 13, 17, 19, 23]
    [(7,1),(31,1),(37,1),(43,1),(61,1),(67,1),(97,1),(103,1),(127,1)] := by decide +kernel

theorem upper23 (a : ℕ → ℕ) : ¬ Covers 23 163 a false := by
  intro hc
  have hs : a 3 % 3 = 0 ∨ a 3 % 3 = 1 ∨ a 3 % 3 = 2 := by omega
  rcases hs with h3|h3|h3
  · exact block branch23_0 hc (by simp [h3])
  · exact block branch23_1 hc (by simp [h3])
  · have hs : a 5 % 5 = 0 ∨ a 5 % 5 = 1 ∨ a 5 % 5 = 2 ∨ a 5 % 5 = 3 ∨ a 5 % 5 = 4 := by omega
    rcases hs with h5|h5|h5|h5|h5
    · exact block branch23_20 hc (by simp [h3, h5])
    · exact block branch23_21 hc (by simp [h3, h5])
    · exact block branch23_22 hc (by simp [h3, h5])
    · exact block branch23_23 hc (by simp [h3, h5])
    · exact block branch23_24 hc (by simp [h3, h5])

theorem exact23 (strict : Bool) : Exact 23 157 strict :=
  finish (by decide) (by decide) (by decide +kernel) lower23 upper23 strict

def residues31 : ℕ → ℕ
  | 3 => 2
  | 5 => 2
  | 7 => 5
  | 11 => 9
  | 13 => 8
  | 17 => 7
  | 19 => 3
  | 23 => 20
  | 29 => 23
  | 31 => 13
  | _ => 0

theorem lower31 : Lower 31 211 residues31 := by decide +kernel

-- Total weight 100, maximum available 98.
private theorem branch31_0 : Valid 31 223 [(3,0)] [5, 7, 11, 13, 17, 19, 23, 29, 31]
    [(5,2),(7,1),(11,2),(13,1),(17,2),(19,3),(23,2),(29,3),(31,3),(37,2),(41,2),(43,3),(47,3),(53,3),(59,2),(61,2),(67,2),(71,3),(73,3),(79,3),(83,3),(89,2),(97,1),(101,2),(103,3),(107,3),(109,2),(113,2),(127,2),(131,2),(137,3),(139,3),(149,2),(151,2),(157,2),(163,3),(167,3),(179,3),(181,1),(191,2),(197,1),(199,2),(211,2),(223,2)] := by decide +kernel

-- Total weight 16, maximum available 15.
private theorem branch31_10 : Valid 31 223 [(3,1),(5,0)] [7, 11, 13, 17, 19, 23, 29, 31]
    [(29,1),(41,1),(47,1),(53,1),(59,1),(71,1),(83,1),(89,1),(101,1),(107,1),(113,1),(131,1),(137,1),(149,1),(167,1),(191,1)] := by decide +kernel

-- Total weight 77, maximum available 76.
private theorem branch31_11 : Valid 31 223 [(3,1),(5,1)] [7, 11, 13, 17, 19, 23, 29, 31]
    [(3,3),(5,2),(17,6),(23,6),(29,2),(47,3),(53,6),(59,6),(83,6),(89,6),(107,5),(113,6),(137,4),(149,4),(167,4),(173,4),(179,4)] := by decide +kernel

-- Total weight 27, maximum available 26.
private theorem branch31_12 : Valid 31 223 [(3,1),(5,2)] [7, 11, 13, 17, 19, 23, 29, 31]
    [(3,1),(5,1),(11,2),(23,1),(29,2),(41,2),(53,2),(59,2),(71,2),(83,2),(89,2),(101,2),(113,1),(131,1),(149,1),(173,1),(179,1),(191,1)] := by decide +kernel

-- Total weight 15, maximum available 14.
private theorem branch31_13 : Valid 31 223 [(3,1),(5,3)] [7, 11, 13, 17, 19, 23, 29, 31]
    [(29,1),(41,1),(47,1),(59,1),(71,1),(89,1),(101,1),(107,1),(131,1),(137,1),(149,1),(167,1),(179,1),(191,1),(197,1)] := by decide +kernel

-- Total weight 29, maximum available 27.
private theorem branch31_14 : Valid 31 223 [(3,1),(5,4)] [7, 11, 13, 17, 19, 23, 29, 31]
    [(3,1),(5,1),(11,1),(17,1),(23,1),(41,2),(47,2),(53,1),(71,2),(83,2),(101,2),(107,2),(113,2),(131,2),(137,2),(167,2),(173,1),(191,1),(197,1)] := by decide +kernel

-- Total weight 19, maximum available 17.
private theorem branch31_20 : Valid 31 223 [(3,2),(5,0)] [7, 11, 13, 17, 19, 23, 29, 31]
    [(13,1),(19,1),(31,1),(37,1),(43,1),(61,1),(67,1),(73,1),(79,1),(103,1),(109,1),(127,1),(139,1),(151,1),(157,1),(163,1),(181,1),(199,1),(223,1)] := by decide +kernel

-- Total weight 29, maximum available 27.
private theorem branch31_21 : Valid 31 223 [(3,2),(5,1)] [7, 11, 13, 17, 19, 23, 29, 31]
    [(7,1),(13,2),(19,1),(37,2),(43,2),(67,2),(73,2),(79,2),(97,2),(103,2),(109,2),(127,2),(139,1),(157,1),(163,2),(193,1),(199,1),(223,1)] := by decide +kernel

-- Total weight 70, maximum available 68.
private theorem branch31_22 : Valid 31 223 [(3,2),(5,2)] [7, 11, 13, 17, 19, 23, 29, 31]
    [(3,2),(13,1),(19,4),(31,4),(43,5),(61,3),(73,3),(79,5),(103,6),(109,4),(139,6),(151,6),(163,5),(181,2),(193,2),(199,4),(211,4),(223,4)] := by decide +kernel

-- Total weight 22, maximum available 18.
private theorem branch31_230 : Valid 31 223 [(3,2),(5,3),(7,0)] [11, 13, 17, 19, 23, 29, 31]
    [(19,1),(31,1),(37,1),(61,1),(67,2),(79,2),(97,2),(109,2),(127,2),(139,2),(151,2),(157,1),(181,1),(199,1),(211,1)] := by decide +kernel

-- Total weight 25, maximum available 23.
private theorem branch31_231 : Valid 31 223 [(3,2),(5,3),(7,1)] [11, 13, 17, 19, 23, 29, 31]
    [(7,1),(19,2),(31,2),(37,1),(61,2),(67,2),(79,2),(97,2),(109,2),(139,2),(151,2),(157,2),(181,1),(199,2)] := by decide +kernel

-- Total weight 13, maximum available 12.
private theorem branch31_232 : Valid 31 223 [(3,2),(5,3),(7,2)] [11, 13, 17, 19, 23, 29, 31]
    [(19,1),(31,1),(61,1),(67,1),(97,1),(109,1),(127,1),(139,1),(151,1),(157,1),(181,1),(199,1),(211,1)] := by decide +kernel

-- Total weight 22, maximum available 21.
private theorem branch31_233 : Valid 31 223 [(3,2),(5,3),(7,3)] [11, 13, 17, 19, 23, 29, 31]
    [(7,1),(19,2),(37,1),(61,2),(67,2),(79,2),(97,2),(109,2),(127,2),(139,2),(151,2),(181,1),(211,1)] := by decide +kernel

-- Total weight 19, maximum available 18.
private theorem branch31_234 : Valid 31 223 [(3,2),(5,3),(7,4)] [11, 13, 17, 19, 23, 29, 31]
    [(7,1),(19,2),(31,2),(37,1),(61,1),(79,2),(97,1),(127,2),(139,2),(157,1),(181,1),(199,2),(211,1)] := by decide +kernel

-- Total weight 24, maximum available 22.
private theorem branch31_235 : Valid 31 223 [(3,2),(5,3),(7,5)] [11, 13, 17, 19, 23, 29, 31]
    [(31,2),(37,1),(67,2),(79,2),(97,2),(109,2),(127,2),(139,2),(151,2),(157,2),(181,2),(199,2),(211,1)] := by decide +kernel

-- Total weight 17, maximum available 16.
private theorem branch31_236 : Valid 31 223 [(3,2),(5,3),(7,6)] [11, 13, 17, 19, 23, 29, 31]
    [(7,2),(19,2),(31,2),(37,1),(61,1),(67,2),(79,2),(127,2),(151,1),(199,1),(211,1)] := by decide +kernel

-- Total weight 44, maximum available 41.
private theorem branch31_24 : Valid 31 223 [(3,2),(5,4)] [7, 11, 13, 17, 19, 23, 29, 31]
    [(3,1),(7,3),(13,2),(31,2),(37,3),(43,3),(61,3),(67,4),(73,3),(97,4),(103,4),(127,3),(151,2),(157,2),(163,1),(181,1),(193,1),(211,1),(223,1)] := by decide +kernel

theorem upper31 (a : ℕ → ℕ) : ¬ Covers 31 223 a false := by
  intro hc
  have hs : a 3 % 3 = 0 ∨ a 3 % 3 = 1 ∨ a 3 % 3 = 2 := by omega
  rcases hs with h3|h3|h3
  · exact block branch31_0 hc (by simp [h3])
  · have hs : a 5 % 5 = 0 ∨ a 5 % 5 = 1 ∨ a 5 % 5 = 2 ∨ a 5 % 5 = 3 ∨ a 5 % 5 = 4 := by omega
    rcases hs with h5|h5|h5|h5|h5
    · exact block branch31_10 hc (by simp [h3, h5])
    · exact block branch31_11 hc (by simp [h3, h5])
    · exact block branch31_12 hc (by simp [h3, h5])
    · exact block branch31_13 hc (by simp [h3, h5])
    · exact block branch31_14 hc (by simp [h3, h5])
  · have hs : a 5 % 5 = 0 ∨ a 5 % 5 = 1 ∨ a 5 % 5 = 2 ∨ a 5 % 5 = 3 ∨ a 5 % 5 = 4 := by omega
    rcases hs with h5|h5|h5|h5|h5
    · exact block branch31_20 hc (by simp [h3, h5])
    · exact block branch31_21 hc (by simp [h3, h5])
    · exact block branch31_22 hc (by simp [h3, h5])
    · have hs : a 7 % 7 = 0 ∨ a 7 % 7 = 1 ∨ a 7 % 7 = 2 ∨ a 7 % 7 = 3 ∨ a 7 % 7 = 4 ∨ a 7 % 7 = 5 ∨ a 7 % 7 = 6 := by omega
      rcases hs with h7|h7|h7|h7|h7|h7|h7
      · exact block branch31_230 hc (by simp [h3, h5, h7])
      · exact block branch31_231 hc (by simp [h3, h5, h7])
      · exact block branch31_232 hc (by simp [h3, h5, h7])
      · exact block branch31_233 hc (by simp [h3, h5, h7])
      · exact block branch31_234 hc (by simp [h3, h5, h7])
      · exact block branch31_235 hc (by simp [h3, h5, h7])
      · exact block branch31_236 hc (by simp [h3, h5, h7])
    · exact block branch31_24 hc (by simp [h3, h5])

theorem exact31 (strict : Bool) : Exact 31 211 strict :=
  finish (by decide) (by decide) (by decide +kernel) lower31 upper31 strict

end PrimeCover

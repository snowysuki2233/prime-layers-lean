import RegDefs

/-!
# Frozen generic definitions for sec:dirty (the paper lines 663-665, 774-784), over Core's
frozen `RegDefs` (imported by name, byte-identical, sha256 cb2fcd4e...).

Nothing here depends on the arithmetic of positions: these are the parts of (eq:A), (eq:schur) and
(eq:summands) that hold for every `Reg.Setup`, every goodness predicate and every edge kernel. The paper's
instance (sites = band primes, `L p = P^1(F_p)`, positions in `Zz`, the kernel `Ψ` of (eq:kernel) and the
goodness of line 655) is built in a separate file that imports this one, so that the paper's matrices are
literally `Reg.MB D (AAAof D good Ψ) St I B` for that instance.

* `AAAof D good κ` : (eq:A), lines 663-665, for a kernel `κ s t` on pairs of states.
* `gw D q` : the weight `g(z,G,E,λ) = ∏_{q ∈ G ∪ E} (q+1)^{-1/2}` of line 776, with `n_q = card (L q)` in
 place of `q+1` (as everywhere in `RegDefs`; `n_q = q+1` for `L q = P^1(F_q)`).
* `colW D M t`, `rowW D M s` : the weighted column and row sums of (eq:schur), line 777, so that
 `F = sup_t colW D M t` and `Bk = sup_s rowW D M s`.
* `LiftCond D St I q q'` : the conditions of (eq:lift), lines 724-727, in the set form of `Reg.MSI`.
Only definitions; no proofs.
-/

namespace Dirty

open Reg Matrix

variable (D : Setup)

open Classical in
/-- (eq:A), lines 663-665: `AAA(s,t) = 1_good(s) 1_good(t) ∏_{i=1}^K (V_i (J+1))^{-1} κ(s,t)` when `s,t`
are joined (line 661), and `0` otherwise. For the paper, `κ(s,t) = Ψ(z,z';D,a,b)` of (eq:kernel). -/
noncomputable def AAAof (good : State D → Prop) (κ : State D → State D → ℂ) :
    Matrix (State D) (State D) ℂ := fun s t =>
  if Joined D s t ∧ good s ∧ good t then
    ((∏ i : Fin D.K, (D.V i * ((D.J : ℝ) + 1))⁻¹ : ℝ) : ℂ) * κ s t
  else 0

/-- The weight of line 776: `g(z,G,E,λ) = ∏_{q ∈ G ∪ E} (q+1)^{-1/2}`, with `n_q = card (L q)` for `q+1`.
Here `E = exc q` is the excited set of the quadruple (`RegDefs`). -/
noncomputable def gw (q : Quad D) : ℝ :=
  ∏ p ∈ grp q.1.1 ∪ exc q, (Real.sqrt (n D p : ℝ))⁻¹

/-- The weighted column sum at `t` in (eq:schur), line 777: `∑_s |M(s,t)| g(s)/g(t)`; `F = sup_t` of it. -/
noncomputable def colW {B : ℕ} (M : Matrix (QuadB D B) (QuadB D B) ℂ) (t : QuadB D B) : ℝ :=
  ∑ s : QuadB D B, ‖M s t‖ * (gw D s.1 / gw D t.1)

/-- The weighted row sum at `s` in (eq:schur), line 777: `∑_t |M(s,t)| g(t)/g(s)`; `Bk = sup_s` of it. -/
noncomputable def rowW {B : ℕ} (M : Matrix (QuadB D B) (QuadB D B) ℂ) (s : QuadB D B) : ℝ :=
  ∑ t : QuadB D B, ‖M s t‖ * (gw D t.1 / gw D s.1)

/-- The conditions of (eq:lift), lines 724-727, for the entry from `q' = (z',G',E',λ')` to
`q = (z,G,E,λ)`, in the set form of `Reg.MSI` (for joined states the `b_i` are the sites of `G \ G'` and the
`a_i` those of `G' \ G`, one per band):
* off `G ∪ G'`, `E` and `E'` agree and `λ = λ'` there;
* `b ∈ G \ G'` with `band b ∈ I` : `b ∈ E'` and `λ'_b = [z]_b`; with `band b ∉ I` : `b ∉ E'`;
* `a ∈ G' \ G` with `band a ∈ St` : `a ∈ E` and `λ_a = [z']_a`; with `band a ∉ St` : `a ∉ E`.
(`E ∩ G = ∅` and `E' ∩ G' = ∅` hold for every quadruple.) -/
def LiftCond (St I : Finset (Fin D.K)) (q q' : Quad D) : Prop :=
  (∀ p, p ∉ grp q.1.1 ∪ grp q'.1.1 → q.1.2 p = q'.1.2 p) ∧
  (∀ p ∈ grp q.1.1 \ grp q'.1.1,
    if D.band p ∈ I then q'.1.2 p = some (D.line (pos q.1.1) p) else q'.1.2 p = none) ∧
  (∀ p ∈ grp q'.1.1 \ grp q.1.1,
    if D.band p ∈ St then q.1.2 p = some (D.line (pos q'.1.1) p) else q.1.2 p = none)

open Classical in
/-- Pins on `Reg.tiny` (`K = 1`, `J = 0`, two sites, `n_p = 3`, `V = 1`):
(a) `g = 3^{-1/2}` on quadruples with `E = ∅` and `g = 1/3` otherwise (here `|G| = 1`, `|E| ≤ 1`);
(b) `AAAof` has coefficient `∏_i (V_i (J+1))^{-1} = 1` and support the joined good pairs (`G ≠ G'`);
(c) `LiftCond ∅ ∅`: equal `E, λ` when `G = G'`; `E = E' = ∅` when `G ≠ G'`. -/
def GenPins : Prop :=
  (∀ q : Quad tiny, exc q = ∅ → gw tiny q = (Real.sqrt 3)⁻¹) ∧
  (∀ q : Quad tiny, exc q ≠ ∅ → gw tiny q = 1 / 3) ∧
  (∀ (good : State tiny → Prop) (κ : State tiny → State tiny → ℂ) (s t : State tiny),
    AAAof tiny good κ s t = if grp s ≠ grp t ∧ good s ∧ good t then κ s t else 0) ∧
  (∀ q q' : Quad tiny, LiftCond tiny ∅ ∅ q q' ↔
    ((grp q.1.1 = grp q'.1.1 → q.1.2 = q'.1.2) ∧ (grp q.1.1 ≠ grp q'.1.1 → exc q = ∅ ∧ exc q' = ∅)))

end Dirty

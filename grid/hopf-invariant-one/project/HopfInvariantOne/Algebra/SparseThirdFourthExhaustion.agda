{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseThirdFourthExhaustion where

-- Exhaust all three-edge count-vector representatives at internal
-- degree 3*2^j+1 for j≥5, up to an actual permutation of the word.
-- The result retains the original ordered endpoints and records the
-- complete endpoint table, before testing first-differential cycles.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; suc-≤-suc; ≤-trans; ≤-sucℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.CubicFrobenius using () renaming (twoPower to P)
open import HopfInvariantOne.Algebra.BinaryEdgeEndpoints using (Cell; degree; start; end; advances; three-endpoints)
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.SparsePairValuations as Pair
import HopfInvariantOne.Algebra.DyadicSmallSums as Two
import HopfInvariantOne.Algebra.DyadicTriples as Three
import HopfInvariantOne.Algebra.SparseTripleEndpointTable as Table

private
  Facts : Cell → R.Kind → Type₀
  Facts x R.shortOdd = x ≡ (0 , 0)
  Facts x R.longOdd = (start x ≡ 0) × (2 ≤ end x)
  Facts x R.startOne = start x ≡ 1
  Facts x R.startHigh = 2 ≤ start x

  facts : (x : Cell) → Facts x (R.kind x)
  facts (0 , 0) = refl
  facts (suc a , 0) = refl , suc-≤-suc (suc-≤-suc zero-≤)
  facts (a , 1) = refl
  facts (a , suc (suc t)) = suc-≤-suc (suc-≤-suc zero-≤)

  odd-zero : (x : Cell) (k : R.Kind) → R.Odd k → Facts x k → start x ≡ 0
  odd-zero x R.shortOdd _ q = cong start q
  odd-zero x R.longOdd _ q = q .fst
  odd-zero x R.startOne ()
  odd-zero x R.startHigh ()
  positive : (x : Cell) (k : R.Kind) → R.Even k → Facts x k → 1 ≤ start x
  positive x R.shortOdd ()
  positive x R.longOdd ()
  positive x R.startOne _ p = subst (1 ≤_) (sym p) (suc-≤-suc zero-≤)
  positive x R.startHigh _ p = ≤-trans (suc-≤-suc zero-≤) p

  all-from-zero : (a : ℕ) → (3 · a + 1) + (1 + (1 + 1)) ≡ 4 + (a + (a + a))
  all-from-zero a = solveℕ!
  mix : (a b : ℕ) → (3 · a + 1) + (1 + (2 + b)) ≡ a + ((a + a) + (4 + b))
  mix a b = solveℕ!
  mod-four : (a : ℕ) → 3 · ((a + a) + (a + a)) + 1 ≡ 1 + R.quad (3 · a)
  mod-four a = solveℕ!

module Construction (r : ℕ) where
  j = 5 + r
  internal = 3 · P j + 1
  data Shape (x y z : Cell) : Type₀ where
    all-odd : start x ≡ 0 → start y ≡ 0 → start z ≡ 0
      → Three.Permutation₃ (end x) (end y) (end z) 2 j (suc j) → Shape x y z
    short-tail : x ≡ (0 , 0) → 1 ≤ start y → 1 ≤ start z
      → Pair.ThreeShape j y z ⊎ Pair.ThreeShape j z y → Shape x y z
    mixed-table : start x ≡ 0 → 2 ≤ end x → start y ≡ 1 → 2 ≤ start z
      → Table.Construction.Row r (start z) (end x) (end y) (end z) → Shape x y z
  At : R.Triple Cell → Type₀
  At (x , y , z) = Shape x y z

  private
    classify : (x y z : Cell) → R.total (x , y , z) ≡ internal → R.Normal (R.kinds (x , y , z)) → Shape x y z
    classify x y z total normal = solve (R.kind x) (R.kind y) (R.kind z) (facts x) (facts y) (facts z) normal
      where
      solve : (ka kb kc : R.Kind) → Facts x ka → Facts y kb → Facts z kc → R.Normal (ka , kb , kc) → Shape x y z
      solve ka kb kc fx fy fz (R.odd-edges oa ob oc) = all-odd sx sy sz
        (Three.same-three (end x) (end y) (end z) 2 j (suc j)
          (Two.fresh₃ 2 j (suc j) (λ h → N.znots (N.injSuc (N.injSuc h))) (λ h → N.znots (N.injSuc (N.injSuc h))) (λ h → N.sucn≠n (sym h)))
          (three-endpoints x y z ∙ cong₂ _+_ total (cong₂ _+_ (cong P sx) (cong₂ _+_ (cong P sy) (cong P sz))) ∙ all-from-zero (P j)))
        where sx = odd-zero x ka oa fx; sy = odd-zero y kb ob fy; sz = odd-zero z kc oc fz
      solve R.shortOdd kb kc fx fy fz (R.short-edge ob oc) = short-tail fx (positive y kb ob fy) (positive z kc oc fz)
        (Pair.three-powers j y z (N.inj-m+ {m = 1} (sym (cong (_+ (degree y + degree z)) (cong degree fx)) ∙ total ∙ N.+-comm (3 · P j) 1)))
      solve R.longOdd R.startOne R.startHigh fx sy high R.long-edge = mixed-table (fx .fst) (fx .snd) sy high
        (Table.Construction.classify r (start z) (end x) (end y) (end z) (fx .snd) (subst (λ s → suc s ≤ end y) sy (advances y))
          (≤-trans high (≤-trans ≤-sucℕ (advances z)))
          (three-endpoints x y z ∙ cong₂ _+_ total (cong₂ _+_ (cong P (fx .fst)) (cong (_+ P (start z)) (cong P sy))) ∙ mix (P j) (P (start z))))

  exhaustive : (w : R.Triple Cell) → R.total w ≡ internal → Σ[ order ∈ R.Order ] At (R.order order w)
  exhaustive w total = choice .fst , classify (sorted .fst) (sorted .snd .fst) (sorted .snd .snd)
    (R.total-order (choice .fst) w ∙ total) (choice .snd)
    where
    choice = R.exhaustive w (3 · P (3 + r)) (total ∙ mod-four (P (3 + r)))
    sorted = R.order (choice .fst) w

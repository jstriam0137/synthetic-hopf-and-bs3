{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FreeBarCoefficientChain where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Bool using (true; false)
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.BarCoefficientPrefixLinearity as P
import HopfInvariantOne.Geometry.FreeBarCoefficientAction as C
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.NativeBarActionDifferential as Native
import HopfInvariantOne.Geometry.ActualOperationBarChains as Ch
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Stable
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as Basis

module At (range : G.Cutoffs) (a t : ℕ) where
  private
    v : ℕ
    v = suc a + t
    module S = Bar.In range t using (free-leading; B; differential; unit-leading)
    module T = Bar.In range v using (free-leading; B; differential; positive-leading)
    module Linear (s : ℕ) = C.At range a t s using (acts-on; on-basis)
    module B = Basis.At.Sum (suc a) using (basis; hom-agreement)
    module Coef (s : ℕ) = P.At range a t s using (coefficients)
  A : AbGroup ℓ-zero
  A = Stable.Operations (suc a)
  prefix : (c : A .fst) (s : ℕ) → AbGroupHom (S.B s) (T.B (suc s))
  prefix c s = Coef.coefficients s .fst c
  private
    merge : (c : A .fst) (s : ℕ) → AbGroupHom (S.B (suc s)) (T.B (suc s))
    merge c s = compGroupHom (prefix c (suc s)) (Ch.At.face range (suc s) v F.zero)
    xπ : (s : ℕ) → AbGroupHom (S.free-leading s) (S.B s)
    xπ s = fst , makeIsGroupHom (λ _ _ → refl)
    yπ : (s : ℕ) → AbGroupHom (S.free-leading s) (S.B (suc s))
    yπ s = snd , makeIsGroupHom (λ _ _ → refl)
  action : (c : A .fst) (s : ℕ) → AbGroupHom (S.free-leading s) (T.free-leading s)
  action c s = compGroupHom (addGroupHom (S.free-leading s) (T.B (suc s))
    (compGroupHom (xπ s) (prefix c s)) (compGroupHom (yπ s) (merge c s))) (T.positive-leading s)
  on-unit : (c : A .fst) (s : ℕ) (x : S.B s .fst) → action c s .fst (S.unit-leading s .fst x) ≡ T.positive-leading s .fst (prefix c s .fst x)
  on-unit c s x = cong (T.positive-leading s .fst) (cong (H._+_ (prefix c s .fst x)) (IsGroupHom.pres1 (merge c s .snd)) ∙ H.+IdR _)
    where module H = AbGroupStr (T.B (suc s) .snd)
  value : (c : A .fst) (s : ℕ) (z : S.free-leading s .fst) → action c s .fst z ≡ Linear.acts-on s z .fst c
  value c s (x , y) = refl

  -- Both sides are additive in the operation. Basis words act by the
  -- already checked prefix/first-face chain maps.
  chain : (c : A .fst) (s : ℕ) (z : S.free-leading (suc s) .fst) →
    T.differential s .fst (action c (suc s) .fst z) ≡ action c s .fst (S.differential s .fst z)
  chain c s z = cong (T.differential s .fst) (value c (suc s) z) ∙ B.hom-agreement (T.free-leading s) lhs rhs test c
    ∙ sym (value c s dz)
    where
    dz : S.free-leading s .fst
    dz = S.differential s .fst z
    lhs : AbGroupHom A (T.free-leading s)
    lhs = compGroupHom (Linear.acts-on (suc s) z) (T.differential s)
    rhs : AbGroupHom A (T.free-leading s)
    rhs = Linear.acts-on s dz
    test : ∀ θ u → lhs .fst (B.basis θ .fst u) ≡ rhs .fst (B.basis θ .fst u)
    test θ false = IsGroupHom.pres1 (compGroupHom (B.basis θ) lhs .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (B.basis θ) rhs .snd))
    test θ true = cong (T.differential s .fst) (Linear.on-basis (suc s) θ z) ∙ Native.At.commutes range s a θ t z ∙ sym (Linear.on-basis s θ dz)

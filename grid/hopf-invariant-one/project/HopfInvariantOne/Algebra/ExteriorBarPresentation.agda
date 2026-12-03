{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorBarPresentation where

-- The genuine tensor bar complex for the finite exterior ring is
-- presented by literal free modules on ordered words of squarefree
-- masks. The presentation is linear over that actual exterior ring.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.ExteriorFreeAugmentation as Augmentation
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.DirectSumEquivalences as Sum
import HopfInvariantOne.Algebra.TensorF2Bases as TensorBasis
import HopfInvariantOne.Algebra.TensorFreeBasis as TensorFree
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.ModuleEquivalences as Module
import HopfInvariantOne.Algebra.BarTensorComplex as Bar
import HopfInvariantOne.Algebra.FreeResolutionPresentation as Presentation
import HopfInvariantOne.Algebra.FreeResolutionComparison as Resolution

module Construction (n : ℕ) where
  R = CommRing→Ring (E.Ring n)
  K = Augmentation.Trivial n
  private module B = Bar.Construction R K (E.two-zero n)

  Word : ℕ → Type₀
  Word zero = Unit
  Word (suc q) = Squarefree.Mask n × Word q

  module Coefficients (q : ℕ) where
    private module S = Selection.Construction (Word q) (λ _ → AC.Scalars)
    Group : AbGroup ℓ-zero
    Group = S.Total

  coefficients : (q : ℕ) → AbGroupEquiv (B.Group q) (Coefficients.Group q)
  coefficients zero = invGroupEquiv (Sum.Singleton.equivalence AC.Scalars)
  coefficients (suc q) = TensorBasis.Construction.equivalence
    (Squarefree.Mask n) (Word q) (E.Coefficient n) (B.Group q)
    (Squarefree.equivalence n) (coefficients q)

  module Free (q : ℕ) = FM.Construction R (Word q)

  bar-to-free : (q : ℕ) → LeftModuleEquiv (B.Object (suc q)) (Free.Free q)
  bar-to-free q = Module.compose R
    (TensorFree.tensor-equivalence R (B.Group q) (Coefficients.Group q) (coefficients q))
    (TensorFree.Construction.equivalence R (Word q) (E.two-zero n))

  free-to-bar : (q : ℕ) → LeftModuleEquiv (Free.Free q) (B.Object (suc q))
  free-to-bar q = Module.Construction.inverse R (B.Object (suc q)) (Free.Free q) (bar-to-free q)

  private module P = Presentation.Construction R K Word B.complex B.splitting free-to-bar

  free-complex : Resolution.FreeComplex R K Word
  free-complex = P.free-complex

  splitting : Resolution.Splitting (Resolution.asComplex free-complex)
  splitting = P.splitting

  tensor-complex : Resolution.AugmentedComplex R K
  tensor-complex = B.complex

  forward : Resolution.ChainMap (Resolution.asComplex free-complex) tensor-complex
  forward = P.forward
  backward : Resolution.ChainMap tensor-complex (Resolution.asComplex free-complex)
  backward = P.backward

  module Dual = P.Dual

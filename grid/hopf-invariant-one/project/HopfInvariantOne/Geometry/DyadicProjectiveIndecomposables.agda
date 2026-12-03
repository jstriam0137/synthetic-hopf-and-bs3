{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DyadicProjectiveIndecomposables where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; ·-identityˡ)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool using (false; true)
import Cubical.Data.List as L
import Cubical.Data.Vec as V
import Cubical.Data.FinData as F
import Cubical.HITs.FreeComMonoids.Base as FC
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorGenerators as H
import HopfInvariantOne.Algebra.MilnorWordBlockSlots as Clock
import HopfInvariantOne.Algebra.CubicFrobenius as Frob
import HopfInvariantOne.Algebra.MayBinaryRectangleDegree as Bounds
import HopfInvariantOne.Algebra.ProjectiveFrobeniusSupport as Support
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Geometry.StableMilnorBarSingleEvaluation as Single
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Test
import HopfInvariantOne.Geometry.UniversalRawSquareObservation as Words
import HopfInvariantOne.Geometry.TaggedExternalRead as R
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as EM

module At (j k : ℕ) (window : Frob.twoPower j < suc k) where
  t = Frob.twoPower j
  module U = EM.Universal (suc k) using (Space; generator)
  private
    module S = Single.At k t window using (module S; module C; native; module Test; on-word)
    module C = Support.Power j
    r : S.C.Milnor.Exponents
    r = (t L.∷ L.[]) , Bounds.twoPower-positive j , +-zero _ ∙ ·-identityˡ t
    v = S.C.label (Iso.fun S.C.Milnor.iso r)
  raw : R.Read U.Space
  raw = S.C.M.raw v
  reader : AbGroupHom (coHomGr (suc k + t) ℤ/2 U.Space) Scalars
  reader = raw (suc k + t)
  top : R.read U.Space raw (U.generator (t L.∷ L.[])) ≡ true
  top = cong (λ a → R.read U.Space raw (U.generator (a L.∷ L.[]))) (sym (+-zero t)) ∙ S.C.M.diagonal v
  private
    module F₁ = Frob.Powers (Full.C 1)
    module E₁ = Exponentiation (Full.C 1)
    x = S.S.ξ F.zero 1
    ordinary : ∀ d → S.S.B.monomial-value (S.S.P.M.power FC.⟦ F.zero , 0 ⟧ d) ≡ x E₁.^ d
    ordinary zero = refl
    ordinary (suc d) = cong (x S.S.R.·_) (ordinary d)
    native-power : S.native r ≡ F₁.frobenius j x
    native-power = S.S.R.·IdR _ ∙ S.S.R.·IdR _ ∙ ordinary t ∙ sym (F₁.frobenius-is-power j x)
    mark : ∀ {p} (v : Vars.Grade p) a → 0 < a → a < t → C.Small (Words.snoc v a)
    mark V.[] a pos small = C.head pos small
    mark (b V.∷ v) a pos small = C.tail (mark v a pos small)
    module In (p : ℕ) where
      module T = Test.At p using (module Test; module Read)
      module V₁ = T.Test (S.Test.blocks p)
      vanish : ∀ u → C.Small u → T.Read.reader u (S.Test.blocks p) .fst (S.native r) ≡ false
      vanish u small = cong (Vars.At.coeff p u .fst) (cong (V₁.hom .fst) native-power ∙ Frob.HomPowers.preserves-frobenius V₁.hom j x)
        ∙ C.At.vanishes p u small (V₁.hom .fst x)
  zero-prefix : (a : ℕ) (w : L.List ℕ) → 0 < a → a < t → R.read U.Space raw (U.generator (a L.∷ w)) ≡ false
  zero-prefix a w pos small = S.on-word (a L.∷ w) r ∙ In.vanish (suc (L.length w)) (Words.chron (a L.∷ w)) (mark (Words.chron w) a pos small)

  on-word : (w : L.List ℕ) → R.read U.Space raw (U.generator w) ≡
    Test.At.Read.reader (L.length w) (Words.chron w) (λ (_ : F.Fin 1) → Clock.clock (L.length w)) .fst (H.h j)
  on-word w = S.on-word w r ∙ cong (Test.At.Read.reader (L.length w) (Words.chron w) (S.Test.blocks (L.length w)) .fst) native-power

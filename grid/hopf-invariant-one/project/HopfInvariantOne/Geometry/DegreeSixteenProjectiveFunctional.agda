{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenProjectiveFunctional where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_<_; zero-<suc)
open import Cubical.Data.Bool using (false; true)
import Cubical.Data.List as L
import Cubical.Data.Vec as V
import Cubical.Data.FinData as F
import Cubical.HITs.FreeComMonoids.Base as FC
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
import Cubical.Algebra.AbGroup.Instances.IntMod
import Cubical.Cohomology.EilenbergMacLane.Base
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.CubicFrobenius as Frob
import HopfInvariantOne.Algebra.ProjectiveSixteenthPowerRead as Cut
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Algebra.MilnorWordBlockSlots as Order
import HopfInvariantOne.Geometry.StableMilnorBarSingleEvaluation as Single
import HopfInvariantOne.Geometry.StableMilnorCobarWordFaces as Test
import HopfInvariantOne.Geometry.UniversalRawSquareObservation as Words
import HopfInvariantOne.Geometry.TaggedExternalRead as R
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as E

module U = E.Universal 60 using (Space; generator; module C)
Space = U.Space
private
  module S = Single.At 59 16 (43 , refl) using (module S; module C; row; native; module Test; on-word)
  r : S.C.Milnor.Exponents
  r = (16 L.∷ L.[]) , zero-<suc , refl
  v = S.C.label (Iso.fun S.C.Milnor.iso r)
raw : R.Read Space
raw = S.C.M.raw v
reader : AbGroupHom (Cubical.Cohomology.EilenbergMacLane.Base.coHomGr 76 Cubical.Algebra.AbGroup.Instances.IntMod.ℤ/2 Space) Scalars
reader = raw 76
at-degree : ∀ x → R.read Space raw (76 , x) ≡ reader .fst x
at-degree _ = refl
top : R.read Space raw (U.generator (16 L.∷ L.[])) ≡ true
top = S.C.M.diagonal v

private
  module F₁ = Frob.Powers (Full.C 1)
  module E₁ = Exponentiation (Full.C 1)
  x = S.S.ξ F.zero 1
  ordinary-power : ∀ d → S.S.B.monomial-value (S.S.P.M.power FC.⟦ F.zero , 0 ⟧ d) ≡ x E₁.^ d
  ordinary-power zero = refl
  ordinary-power (suc d) = cong (x S.S.R.·_) (ordinary-power d)
  primitive-power : S.native r ≡ F₁.frobenius 4 x
  primitive-power = S.S.R.·IdR _ ∙ S.S.R.·IdR _ ∙ ordinary-power 16 ∙ sym (F₁.frobenius-is-power 4 x)
  mark : ∀ {p} (v : Vars.Grade p) a → 0 < a → a < 16 → Cut.Small (Words.snoc v a)
  mark V.[] a pos bound = Cut.head pos bound
  mark (i V.∷ v) a pos bound = Cut.tail (mark v a pos bound)
  module At (p : ℕ) where
    module C = Cut.At p using (module C; vanishes)
    module T = Test.At p using (module Test; module Read)
    module V₁ = T.Test (S.Test.blocks p)
    transform : V₁.hom .fst (S.native r) ≡ C.C.frobenius 4 (Cut.At.P.W.wordValue p (Order.clock p) 1)
    transform = cong (V₁.hom .fst) primitive-power ∙ Frob.HomPowers.preserves-frobenius V₁.hom 4 x ∙ cong (C.C.frobenius 4) (V₁.ξ-image F.zero 1)
    vanishes : ∀ v → Cut.Small v → T.Read.reader v (S.Test.blocks p) .fst (S.native r) ≡ false
    vanishes v small = cong (Vars.At.coeff p v .fst) transform ∙ C.vanishes v small (Order.clock p)

zero-prefix : (a : ℕ) (w : L.List ℕ) → 0 < a → a < 16 → R.read Space raw (U.generator (a L.∷ w)) ≡ false
zero-prefix a w pos bound = S.on-word (a L.∷ w) r ∙ At.vanishes (suc (L.length w)) (Words.chron (a L.∷ w)) (mark (Words.chron w) a pos bound)

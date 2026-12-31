{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveLast where

-- The marked η-product lifts all the way to S¹², where it is
-- still killed by two. Its last stable coordinate detects it.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat.Properties using (znots)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.ClassicalLow using (first)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import SuspendedEtaChain using (η₃)
open import SuspensionComposition using (raise)
open import SpectrumDescent using (outer)
open import ChosenCharts using (C)
open import NuStarPrimary using (A; module P)
open import EighteenTwelveDouble using (A₁₂; A₁₃; E₁₂)
import SeventeenDescent as S
import SeventeenTwelve
import SeventeenFiltrationLine as Line
import EighteenEtaLift as E
import EighteenEtaReading as Eta
import EighteenBinary as B
import EighteenMarked as M
import EighteenBinarySection as Stable
import NuStarUnstableDetection as D
import RightSuspension

module Given where
  module N = RightSuspension.Along 27 28 11 (raise 3 2 25 η₃)
  module Bit = Chart 1 (Stem.G 1 26) (first 26)
  to-stable = compGroupEquiv SeventeenTwelve.step (compGroupEquiv S.thirteen S.fourteen)
  z : fst (Stem.G 17 0)
  z = invEq (fst (Stem.stabilize 17 27)) Line.generator
  source : fst SeventeenTwelve.A₁₂
  source = invEq (fst to-stable) z
  target : fst E.X
  target = fst (outer 27 11 5) source
  detector : GroupHom A (C 2)
  detector = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv M.chart))
    (snd , makeIsGroupHom (λ _ _ → refl))
  project = compGroupHom (outer 29 12 4) D.project

  abstract
    through : (t : fst SeventeenTwelve.A₁₂) →
        fst E.to-stable (fst (outer 27 11 5) t) ≡ fst (fst to-stable) t
    through t = refl

    step : (t : fst SeventeenTwelve.A₁₂) →
        fst (outer 29 12 4) (fst E₁₂ (fst N.by t)) ≡ E.y (fst (outer 27 11 5) t)
    step t = N.natural 5 t

    reads : E.f (fst E.to-stable target) ≡ Line.generator
    reads = cong E.f (through source ∙ secEq (fst to-stable) z) ∙ secEq (fst (Stem.stabilize 17 27)) Line.generator

    product : fst D.rise (E.y target) ≡ Eta.product
    product = E.read target ∙ cong (fst E.mul) reads

    mark : fst detector Eta.axis ≡ fone
    mark = cong (fst detector) (Stable.identification ∙ sym M.second)
      ∙ cong snd (retEq (fst M.chart) B.h)

open Given

w : fst A₁₂
w = fst N.by source
r : GroupHom A₁₃ (C 2)
r = compGroupHom project detector

abstract
  two : Period 2 A₁₂ w
  two = killed source
    where
    killed : (v : fst SeventeenTwelve.A₁₂) → Period 2 A₁₂ (fst N.by v)
    killed = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      send {n = 2} (π'∘∙Hom 29 g) ST.∣ raise 3 2 26 η₃ ∣₂ (Bit.period _)

  read : fst r (fst E₁₂ w) ≡ fone
  read = cong (fst detector) (cong (fst D.project) (step source)
    ∙ cong (fst P.binary) product) ∙ mark

  last : ¬ isInKer r (fst E₁₂ w)
  last p = znots (cong fst (sym p ∙ read))

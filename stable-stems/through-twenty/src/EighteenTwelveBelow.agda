{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveBelow where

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

open import EighteenTwelveLast using (w; module Given)
open Given using (source; module N)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Homotopy.Group.Base using (1π')
open import MarkedSixth using (sixth-stem; sixth-stem-at-one)
open import EighteenTwelveDouble using (H₁₂; module J)
open import LowProducts using (η; ν²·η)
import JamesInvariant
import SuspensionOffsets
import IndexedSuspensions
import StemSeven.EtaPre as Pre

private
  module Hopf = JamesInvariant.With 9 25 (3 , refl) (2 , refl) (η 23) (2 , refl) (1 , refl)
    using (natural)
  module Six = Chart 1 (Stem.G 6 13) (sixth-stem 13) using (generates; generator)
  pre = Pre.With.At.by (η 23) (S₊∙ 21)

  abstract
    on-six : isInKer pre Six.generator
    on-six = cong (fst pre) (sixth-stem-at-one 13) ∙ ν²·η 12

    killed : (a : fst (Stem.G 6 13)) → isInKer pre a
    killed a =
      let k = fst (invEq (fst (sixth-stem 13)) a)
      in cong (fst pre) (sym (Six.generates a)) ∙ homPresℤ· pre Six.generator (pos k)
        ∙ cong (pos k ℤ[ J.Z ]·_) on-six ∙ rUnitℤ· J.Z (pos k)

  module U = RightSuspension.Along 27 28 11 (η 25) using (by)
  abstract
    vanishes : (v : fst SeventeenTwelve.A₁₂) → isInKer H₁₂ (fst U.by v)
    vanishes v = Hopf.natural v ∙ killed (fst SeventeenTwelve.H₁₂ v)

abstract
  below : isInKer H₁₂ w
  below = cong (λ g → fst H₁₂ (fst (Pre.With.At.by g (S₊∙ 12)) source))
    (sym (IndexedSuspensions.Maps.unpack 28 27 (η 25) (raise 3 2 25 η₃)
      (SuspensionOffsets.later 1 0 25 η₃))) ∙ vanishes source

{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RhoEtaCoordinates where

-- The marked stable Toda class hits the filtration-seven generator.
-- The entire action of η depends only on the parity of this axis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Homotopy.Group.Base using (π')
open import HopfWitnesses using (η₆₀)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; compGroupHom; compGroupEquiv; idGroupEquiv; GroupEquivDirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import ThreeByThree using (Period)
open import FifteenStructure using (L; ηκ) renaming (Model to WithOdd)
open import FifteenComplete using (Model; ρ; binary; order; fifteenth-stem)
open import FifteenPrimary using (module Sphere)
open import RhoEtaProduct using (by-eta)
open import SixteenMarked using (filtration-seven)
open import FourteenStable using (κ)
open import FourteenBinary using (eta)
import CyclicInvolutionAction
import FifteenLongAxis as Axis
import FifteenBinary as Base
import FifteenOddMarked
import FifteenComplete
import FifteenThroughEleven
import FifteenTwelfthPassage as Tw
import EtaSuspensionBridge
import RhoEtaProduct
import SixteenEtaInclusion
import SixteenFiltrationLine
import EtaStarStable
import SeventeenMarked
import SixteenIntegral
open IsGroupHom

X = Stem.G 15 29
Y = Stem.G 16 28
private
  module B = GroupStr (snd Y)
  module P = CyclicInvolutionAction.At 31 L Base.halves using (module For; long; mark)
  chosen = Axis.marked binary order
  chart : GroupEquiv WithOdd X
  chart = compGroupEquiv (GroupEquivDirProd (fst chosen) idGroupEquiv) Sphere.chart
  action = compGroupHom (GroupEquiv→GroupHom chart) by-eta

  abstract
    two : (x : fst Y) → Period 2 Y x
    two x = cong (x B.·_) (B.·IdR _) ∙ SixteenIntegral.Sphere.twice 28 x

    twice : (x : π' 60 (S₊∙ 46)) → isInKer by-eta (ST.map (_∘∙ η₆₀) x)
    twice = ST.elim (λ _ → isProp→isSet (B.is-set _ _)) SixteenEtaInclusion.vanishes

    short-zero : isInKer by-eta (fst (fst (Stem.stabilize 15 29)) ηκ)
    short-zero = cong (fst by-eta)
      (cong (fst (fst (Stem.stabilize 15 29))) (sym eta) ∙ EtaSuspensionBridge.at-stable κ)
      ∙ twice (fst (fst (Stem.stabilize 14 30)) κ)

    off : isInKer action P.mark
    off = cong (fst by-eta)
      (cong (fst (fst chart)) (≡-× refl (sym (pres1 (snd FifteenOddMarked.odd))))
        ∙ FifteenComplete.Sphere.second 29) ∙ short-zero

    hit : isInIm action filtration-seven
    hit = T.map (λ { (v , p) → invEq (fst chart) v ,
      cong (fst by-eta) (secEq (fst chart) v) ∙ p }) RhoEtaProduct.product

  module Result = P.For action (λ x → two (fst action x)) off using (evaluate; identify; split)

abstract
  desuspended : (x : fst Tw.B₁₂) →
    isInKer by-eta (fst (fst (Stem.stabilize 15 29)) (fst Tw.up (fst Tw.E₁₂ x)))
  desuspended = FifteenThroughEleven.Lower.vanishes
    (compGroupHom (GroupEquiv→GroupHom (Stem.stabilize 15 29)) by-eta)
    (λ x → two _) short-zero

  long : fst action P.long ≡ filtration-seven
  long = Result.identify filtration-seven SixteenFiltrationLine.nonzero hit

  ρη : fst by-eta ρ ≡ filtration-seven
  ρη = let v = snd (invEq (fst Sphere.chart) ρ) in
    cong (fst by-eta) (sym (secEq (fst Sphere.chart) ρ)
      ∙ cong (fst (fst Sphere.chart)) (≡-× (sym (Axis.first binary order)) refl))
    ∙ Result.split (fst (fst P.long)) (snd (fst P.long)) v ∙ long

  ρη² : fst EtaStarStable.by-eta (fst by-eta ρ) ≡ SeventeenMarked.filtration-eight
  ρη² = cong (fst EtaStarStable.by-eta) ρη

  evaluate : (x : fst Model) → fst by-eta (fst (fst (fifteenth-stem 29)) x) ≡
    pos (fst (fst (fst x))) ℤ[ Y ]· filtration-seven
  evaluate (a , b) = Result.evaluate (a , fst (fst FifteenOddMarked.odd) b)
    ∙ cong (pos (fst (fst a)) ℤ[ Y ]·_) long

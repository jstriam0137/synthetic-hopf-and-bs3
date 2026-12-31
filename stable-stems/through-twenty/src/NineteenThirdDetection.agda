{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenThirdDetection where

-- The marked 4ξ is a suspension of η²E²y for some y on S³.
-- No choice of a stable μ̄ or of its desuspension is required.

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

private module SeventeenFifthDescent where
  -- The two complements in the degree-22 chart both factor through
  -- E₄. Projection along the quaternionic Hopf splitting therefore
  -- suffices once the composite on the S⁷ summand vanishes.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Fin.Base using (fzero)
  open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import StableStems.Vanishing using (fifth-stem)
  open import StemSeven.FourthStem using (q)
  open import OddSphereFiniteness using (module Odd)
  open import UnstableClient using (quaternionic)
  open import StablePrecomposition using (module StableRight)
  open import SuspensionComposition using (S; raise; module Post)
  open import ReadSuspensions using (on-map)
  open import EightFourComplement using (X)
  open import FourteenSelected using (twenty-three-nine)
  open import SeventeenFiveComparison using (A₄; E₄)
  open import SeventeenSixExact using (A₅)
  open import SeventeenSuspension using (G; E₃; E²)
  open import SeventeenLowMarked using (twenty-one-four)
  open import ThirdEtaSquareSwap using (up)
  import EightFourComplement as Exchange
  import SeventeenFive as Five
  import FiveJames
  import FiveFibre
  open IsGroupHom
  open ST using (∣_∣₂)

  private
    dec = isFinSet→Discrete (Odd.finite 1 16)
    source : fst X → fst A₄
    source u = fst (fst twenty-one-four) ((fst u , fzero) , snd u , fzero)
    module At (h : FiveFibre.James) (p : FiveFibre.Agreement h) where
      module V = Five.At.At.V h p twenty-one-four twenty-three-nine
      module Z = Exchange.At V.q Five.At.bound dec V.boundary V.cover
      abstract
        onto : isSurjective E₄
        onto v = T.∣ source (fst Z.inclusion (invEq (fst Z.chart) v)) , secEq (fst Z.chart) v ∣₁

  abstract
    onto : isSurjective E₄
    onto v = T.rec T.squash₁ (λ { (h , p) → At.onto h p v }) FiveJames.extension

  module On (a : S 4 →∙ S 2) where
    read = compGroupHom (π'∘∙Hom 21 a) up
    edge = compGroupHom E₄ read
    high = π'∘∙Hom 20 q
    private
      module O = GroupStr (snd (π'Gr 64 (S 45)))
      f = a ∘∙ suspMap 6 q
      abstract
        kill : (x : π' 22 (S 7)) → isInKer (compGroupHom (π'∘∙Hom 21 f) up) x
        kill = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          let p = StableRight.precompose 14 35 (raise 21 7 43 g) (S 45)
          in Post.natural 21 7 2 f 43 ∣ g ∣₂
            ∙ cong (fst (π'∘∙Hom 64 (raise 7 2 43 f))) (on-map 21 7 43 g)
            ∙ cong (fst p) (isContr→isProp (fifth-stem 39) ∣ raise 7 2 43 f ∣₂ (1π' 51))
            ∙ pres1 (snd p)
        ignore : (u : π' 21 (S 6)) → isInKer edge (fst high u)
        ignore u = cong (fst read) (Post.natural 20 6 3 q 1 u)
          ∙ ST.elim {B = λ x → fst read (fst (π'∘∙Hom 21 (suspMap 6 q)) x) ≡ O.1g}
            (λ _ → ST.isSetPathImplicit) (λ g →
              cong (fst up) (cong ∣_∣₂ (sym (∘∙-assoc a (suspMap 6 q) g)))
                ∙ kill ∣ g ∣₂) (fst (SuspensionComposition.iterate 20 6 1) u)
    abstract
      descend : (v : fst A₅) → isInIm (compGroupHom E² read) (fst read v)
      descend v = T.map (λ { (y , p) →
        let (x , z) = invEq (fst (quaternionic 19)) y
        in z , sym (O.·IdL _) ∙ cong (O._· fst read (fst E² z)) (sym (ignore x))
          ∙ sym (pres· (snd edge) (fst high x) (fst E₃ z))
          ∙ cong (fst edge) (secEq (fst (quaternionic 19)) y)
          ∙ cong (fst read) p }) (onto v)

import Cubical.HITs.SetTruncation
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import SuspendedEtaChain using (η₃)
open import DyadicPowers using (dyadic; natural)
open import SeventeenSuspension using (G; E²)
open import NineteenExponent using (module P)
open import NineteenMarked using (ξ; long)
open import NineteenMuLift using (RhoLift; member)
open import ThirdEtaSquareSwap using (rise; up; module Double)

import RhoNuBracket as R
open IsGroupHom

module M = Double η₃
private module D = SeventeenFifthDescent.On M.square
post = compGroupHom E² M.post
target = dyadic R.Choice.Y 2 ξ

abstract
  live : ¬ (target ≡ 1π' 65)
  live t = long (sym (natural P.binary 2 ξ) ∙ cong (fst P.binary) t ∙ pres1 (snd P.binary))

  hit : RhoLift → isInIm (compGroupHom post up) target
  hit e = T.rec T.squash₁ (λ { (v , t) → T.map
    (λ { (y , p) → y , p ∙ sym (M.exchange v) ∙ sym (R.all (fst rise v) t) }) (D.descend v) })
    (member e)

  detects : RhoLift → ¬ ((x : fst G) → isInKer post x)
  detects e h = live (T.rec (Cubical.HITs.SetTruncation.squash₂ _ _) (λ { (x , p) →
    sym p ∙ cong (fst up) (h x) ∙ pres1 (snd up) }) (hit e))

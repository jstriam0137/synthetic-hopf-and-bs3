{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFifthBase where

-- Pin the initial integral coordinate. After correcting the fifth
-- reading it depends only on the first five tracks, even when the
-- realization and all higher tracks change.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)

private module ProbeSmallSquare where
  -- Restriction of the first even square uses only the low equation.
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import TowerProbeEquations using (module I; module C)
  open import TowerProbe using (G)
  open import ProbePlus using (module On)
  import ProbeSixthRow
  import ProbeRestriction
  open IsGroupHom

  module Over (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
    open On c e using (U⁺; project)
    abstract
      second : SqRed⁺ 60 2 (coHomFun∙ 60 project C.augmented) ≡ 0ₕ∙ 62
      second = sym (SqRed⁺-natural 60 2 project C.augmented) ∙ cong (coHomFun∙ 62 project) ProbeSixthRow.second
        ∙ SqRed⁺-natural 55 7 project C.h ∙ cong (SqRed⁺ 55 7) low ∙ pres1 (snd (SqRed⁺Hom {A = U⁺} 55 7))
        where
        low : coHomFun∙ 55 project C.h ≡ 0ₕ∙ 55
        low = sym (Functor.compose ℤ/2 55 (On.d c e) (On.to-G c e) C.h)
          ∙ cong (coHomFun∙ 55 (On.d c e)) (ProbeRestriction.On.low c e)
          ∙ pres1 (snd (coHomHom∙ 55 (On.d c e)))

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import StableTower using (T₁₂)
open import AdamsTerms using (H)
import TwentyRelativeStage as Stage
open import ChosenProbe using (c; reads)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import TowerProbeEquations using (module C)
import ProbeAgreement
import ProbeFifthPart
import ProbeEarlyData
import ProbePlusComparison
import ProbeUpperVariation
import ProbeFifthRule
import ProbePlusPinned
import ProbeStrictTranslation
open import TwentyRelativeDomain using () renaming (module I to Top)

import RelativeFifthSquares as Adem
import RelativeThirdCoordinate
open IsGroupHom

open import ProbeContext using (U⁺; module Reading)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization; Y)

  open RelativeThirdCoordinate.Over false X₃ o₃ using (m)
  open ProbeEarlyData.Over.On X₃ o₃ U⁺ public using (first; last; aligned)
  open ProbePlusPinned.On c reads using (s)
  private module Part = ProbeFifthPart.On c reads using (module At-map; module Pair)
  private
    module J = AbGroupStr (snd (H U⁺ 63))
    module S = ProbeStrictTranslation.On X₃ o₃ using (add)
    module V = ProbePlusComparison.On (c , reads) using (base)
  Low : (U⁺ →∙ Y) → Realization → Type
  Low g v = (coHomFun∙ 60 g ∣ m ∣₂ ≡ coHomFun∙ 60 Reading.project C.augmented) ×
      (∣ fst (v (0 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 46) × (∣ fst (v (1 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 53)
      × (∣ fst (v (2 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 55) × (∣ fst (v (3 , tt)) ∘∙ g ∣₂ ≡ 0ₕ∙ 60)
  Pin : (U⁺ →∙ Y) → Type
  Pin g = last g ≡ fst s
  tag : (U⁺ →∙ Top.Z) → typ U⁺ → typ Top.Z
  tag z a = S.add (fst s a) (fst z a)

  module For (g : U⁺ →∙ Y) (v : Realization) (p : Low g v) where
    x = coHomFun∙ 63 g ∣ fst (v (5 , tt)) ∣₂
    private module Rule = ProbeFifthRule.On.At-map U⁺ Y (λ i → fst (v i)) using (law)
    abstract
      closed : SqRed⁺ 63 1 x ≡ 0ₕ∙ 64
      closed = Rule.law (Stage.At.Given.relation false X₃ o₃ ready presented v) g
        (fst (snd p)) (fst (snd (snd (snd p))))
        ∙ cong (SqRed⁺ 60 4) (snd (snd (snd (snd p)))) ∙ pres1 (snd (SqRed⁺Hom {A = U⁺} 60 4))

    open Part.At-map x closed public using (change; residual)

  module Pair (g g′ : U⁺ →∙ Y) (v w : Realization) (p : Low g v) (q : Low g′ w)
      (agreement : ProbeAgreement.Over.For.Agree tower v w)
      (e : first g ≡ first g′) (t : last g ≡ last g′) where
    module L = For g v p using (x; closed; change)
    module R₀ = For g′ w q using (x; closed; change)
    private
      module N = ProbeUpperVariation.Over.Over-map.Along X₃ o₃ ready presented w V.base
        g g′ (aligned g g′ e t) using (difference)
      module A = ProbeAgreement.Over.For tower v w using (b; c; last)
      abstract
        small : coHomFun∙ 62 g (SqRed⁺ 60 2 ∣ m ∣₂) ≡ 0ₕ∙ 62
        small = SqRed⁺-natural 60 2 g ∣ m ∣₂
          ∙ cong (SqRed⁺ 60 2) (fst p) ∙ ProbeSmallSquare.Over.second c reads
        third : coHomFun∙ 63 g A.last ≡ 0ₕ∙ 63
        third = cong (coHomFun∙ 63 g) (Adem.On.third Y ∣ m ∣₂)
          ∙ SqRed⁺-natural 62 1 g (SqRed⁺ 60 2 ∣ m ∣₂) ∙ cong (SqRed⁺ 62 1) small
          ∙ pres1 (snd (SqRed⁺Hom {A = U⁺} 62 1))
        equal : coHomFun∙ 63 g A.c ≡ L.x
        equal = T.rec (squash₂ _ _) (λ where
          (inl e) → cong (coHomFun∙ 63 g) e
          (inr e) → cong (coHomFun∙ 63 g) e ∙ pres· (snd (coHomHom∙ 63 g)) A.b A.last
            ∙ cong (L.x J.+_) third ∙ J.+IdR _) (snd agreement)

    abstract
      coherent : ∣ L.change ∣₂ ≡ ∣ R₀.change ∣₂
      coherent = T.rec (squash₂ ∣ L.change ∣₂ ∣ R₀.change ∣₂)
        (λ { (z , a) → Part.Pair.coherent L.x R₀.x L.closed R₀.closed z
          (cong (J._+ R₀.x) (sym equal) ∙ a) }) N.difference
      moves : T.∥ tag L.change ≡ tag R₀.change ∥₁
      moves = T.map (cong tag) (Iso.fun ST.PathIdTrunc₀Iso coherent)

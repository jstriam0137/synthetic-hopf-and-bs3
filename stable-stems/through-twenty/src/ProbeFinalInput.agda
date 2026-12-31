{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFinalInput where

-- A final probe for one row is admissible for every agreeing row.
-- The possible extra Sq³ term dies since the probe kills Sq².
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import StableTower using (T₁₂)
open import AdamsTerms using (H)
open import ChosenProbe using (c; reads)

open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import TowerProbeEquations using (module C)
import ProbeCommonBase
import ProbeCommonTrial
import ProbeAgreement
import ProbeMeasuredLine
import ProbeEarlyPair
import RelativeFifthSquares as Adem
import RelativeThirdCoordinate
open IsGroupHom

open import ProbeContext using (U⁺; module Reading)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; Realization; Y)

  open ProbeCommonBase.Over tower using (Common)
  open ProbeEarlyPair.Over tower using (Low; module Side)
  open RelativeThirdCoordinate.Over false X₃ o₃ using (m; t) renaming (reads to top-read)
  private module M = ProbeMeasuredLine.Over c reads using (second; top)
  module With (u : Common) (v w : Realization) (agreement : ProbeAgreement.Over.For.Agree tower v w)
      (l : Low (fst u) v) (f : Side.Fifth v (fst u)) where
    private
      open ProbeCommonBase.Over.At tower u using (g; z)
      module J = AbGroupStr (snd (H U⁺ 63))
      module A = ProbeAgreement.Over.For tower v w using (b; c; last; module With)
      module D = A.With agreement using (same; same₀; same₁; same₂)
      abstract
        small : coHomFun∙ 62 g (SqRed⁺ 60 2 ∣ m ∣₂) ≡ 0ₕ∙ 62
        small = SqRed⁺-natural 60 2 g ∣ m ∣₂ ∙ cong (SqRed⁺ 60 2) (fst l) ∙ M.second
        third : coHomFun∙ 63 g A.last ≡ 0ₕ∙ 63
        third = cong (coHomFun∙ 63 g) (Adem.On.third Y ∣ m ∣₂)
          ∙ SqRed⁺-natural 62 1 g (SqRed⁺ 60 2 ∣ m ∣₂) ∙ cong (SqRed⁺ 62 1) small
          ∙ pres1 (snd (SqRed⁺Hom {A = U⁺} 62 1))
        equal : coHomFun∙ 63 g A.c ≡ coHomFun∙ 63 g A.b
        equal = T.rec (squash₂ _ _) (λ where
          (inl e) → cong (coHomFun∙ 63 g) e
          (inr e) → cong (coHomFun∙ 63 g) e ∙ pres· (snd (coHomHom∙ 63 g)) A.b A.last
            ∙ cong (coHomFun∙ 63 g A.b J.+_) third ∙ J.+IdR _) (snd agreement)
        top : coHomFun∙ 63 g ∣ t ∣₂ ≡ coHomFun∙ 63 Reading.project C.a
        top = cong (coHomFun∙ 63 g) top-read
          ∙ SqRed⁺-natural 61 2 g (SqRed⁺ 60 1 ∣ m ∣₂)
          ∙ cong (SqRed⁺ 61 2) (SqRed⁺-natural 60 1 g ∣ m ∣₂ ∙ cong (SqRed⁺ 60 1) (fst l))
          ∙ M.top
    abstract
      valid : ∣ fst (w (3 , tt)) ∣₂ ≡ ∣ z ∣₂ → ProbeCommonTrial.Over.At.Side.OK tower u w
      valid p = p , fst l , top ,
        (cong (coHomFun∙ 46 g) (sym D.same₀) ∙ fst (snd l)) ,
        (cong (coHomFun∙ 53 g) (sym D.same₁) ∙ fst (snd (snd l))) ,
        (cong (coHomFun∙ 55 g) (sym D.same₂) ∙ fst (snd (snd (snd l)))) ,
        (cong (coHomFun∙ 60 g) D.same ∙ snd (snd (snd (snd l)))) , equal ∙ f

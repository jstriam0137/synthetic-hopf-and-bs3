{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesTenthColumn where

-- The pure word column in degree twenty for ΩS³ → ΩS⁵.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (zero; _·_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.ZCohomology.Base using (coHomK-ptd; coHomK; coHom)
open import Cubical.ZCohomology.GroupStructure using (coHomGr)
import Cubical.Cohomology.EilenbergMacLane.Base as H
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.WordCoordinates using (encode)
open import JamesSixteenCoefficient using (fourth)
open import JamesRestriction using (V)
open import CohomologyCoordinates
open import DividedCoordinates using (cup)
open import WordClasses using (module Step)
open import FibreCohomology using (fibre)
open import LoopDetection using (Mod)
import BouquetCohomology as BC
import MixedProduct as P
import MixedExtension as M
import CoefficientShift as Shift
import ChangeCoefficients as Change
import FiveVanish as Vanish
import OddJames
import JamesSixteen
import NineJamesBouquet as Bouquet
import JamesRestriction as J
import JamesTest
import JamesColumnFourteen
import BottomConnectivity as Bottom
import JamesConnectivity
import LoopCancellation

import JamesNinthColumn as Ninth
import FiveClasses as Five
import FourthWordPower as W
import FifthWordPower as Q
open import TenthWordReduction using (fifth) renaming (module On to Read)
open import TenthWordProduct using (decic)
open Ninth.Nine renaming (word to ninth)

module Words (A : AbGroup ℓ-zero) where
  private
    abstract
      fourth-word : Coordinates 16 W.quartic (EM∙ A 16)
      fourth-word = subst (λ q → Coordinates 16 q (EM∙ A 16))
        (funExt λ w → cong W.quartic (secEq Five.encode w))
        (transport-coordinates (invEquiv Five.encode) 16 fourth (EM∙ A 16)
          (JamesSixteen.Classes16.lower A))
  abstract
    lower : Coordinates 20 fifth (EM∙ A 20)
    lower = transport-coordinates Five.encode 20 Q.quintic (EM∙ A 20)
      (Step.raise A 3 14 W.quartic Q.quintic (Shift.On.shift 4 14 A (cup 4 16))
        (Shift.On.shifts 4 14 A (cup 4 16)) (λ f w x → With.At.add A 19 f _ _) fourth-word)

    upper : Coordinates 20 decic (EM∙ A 20)
    upper = Step.raise A 1 16 ninth decic (Shift.On.shift 2 16 A (cup 2 18))
      (Shift.On.shifts 2 16 A (cup 2 18)) (λ f w x → With.At.add A 19 f _ _)
      (Ninth.Coordinates18.eighteen A)

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module D = JamesColumnFourteen.On h p
  module F = D.F
  module G = D.G
  module Column (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where

    module B = BC.On (fst h) A
    private
      module S = P.On V A 20
      K = AbGroup→Group (H.coHomGr 20 A L)

      source : (coHomK-ptd 20 →∙ EM∙ A 20) ≃ B.source 20
      source = compEquiv (realize 20 fifth (EM∙ A 20) , Words.lower A)
        (ST.map S.include , S.pure (subst (λ Z → isContr ST.∥ (V → Z) ∥₂)
          (sym (OddJames.On.sphere A 2 18)) (Vanish.On.degree A 4)))

      abstract
        pure : (f : coHomK-ptd 20 →∙ EM∙ A 20) →
          B.column 20 (fst source f) ≡ realize 20 (decic ∘ fst encode) (EM∙ A 20) f
        pure f = cong ST.∣_∣₂ (M.On.Constant.pure A 20 (fst h) (fst f ∘ fifth))
          ∙ Read.At.reduced h p K (Change.On.ModTwo.double A 19 two L)
            (Change.On.Map.induced A 19 f L)

    abstract
      twenty : isEquiv (B.column 20)
      twenty = rCancelIsEquiv (B.column 20) (fst source)
        (subst isEquiv (sym (funExt pure)) (transport-coordinates encode 20 decic (EM∙ A 20)
          (Words.upper A))) (snd source)

      below : B.Below 21
      below = (Ninth.On.Column.below h p A two , twenty) , B.odd 10

  abstract
    acyclic : Mod 2 G.fib 19
    acyclic A two = fibre (fst D.X.j) (Bottom.Fibre.connected h) A 19
      (isEquiv→isEmbedding (J.restriction (fst h) refl (fst D.X.j) (λ _ → refl) A 20
        (Bouquet.On.embedding (fst h) A 21 (Column.below A two)))) (pt F.fib)

  module Cancellation = LoopCancellation.For G.fib (JamesConnectivity.On.connected-four h p) 16 acyclic

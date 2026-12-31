{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesEleventhColumn where

-- The mixed word column in degree twenty-two for ΩS³ → ΩS⁵.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.ZCohomology.Base using (coHomK-ptd; coHomK; coHom)
open import Cubical.ZCohomology.GroupStructure using (coHomGr)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
import Cubical.Cohomology.EilenbergMacLane.Base as H
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.WordCoordinates using (encode; D₁)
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
open import TenthWordProduct using (decic; tenth-product)
open Ninth.Nine renaming (word to ninth)

open import Cubical.ZCohomology.RingStructure.RingLaws using (leftDistr-⌣)
open import StemSeven.JamesPowers using (Power)
open import EighthDividedPower using (module Next)
import JamesTenthColumn as Tenth

module Eleven = Next 17 10 ninth decic (λ _ _ → refl)
open Eleven public renaming (word to undecic)
abstract
  eleventh-product : Power 20 11 decic undecic
  eleventh-product = Eleven.coefficient tenth-product

  upper : (A : AbGroup ℓ-zero) → Coordinates 22 undecic (EM∙ A 22)
  upper A = Step.raise A 1 18 decic undecic (Shift.On.shift 2 18 A (cup 2 20))
    (Shift.On.shifts 2 18 A (cup 2 20)) (λ f w x → With.At.add A 21 f _ _)
    (Tenth.Words.upper A)

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module D = JamesColumnFourteen.On h p
  module F = D.F
  module G = D.G
  module Column (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where

    module B = BC.On (fst h) A
    private

      module S = P.On V A 22
      K = AbGroup→Group (H.coHomGr 22 A L)
      module U = GroupStr (snd K)
      kill = Change.On.ModTwo.double A 21 two L
      shift : GroupHom (coHomGr 20 L) (coHomGr 22 L)
      shift = D₁ ⌣_ , makeIsGroupHom (leftDistr-⌣ 2 20 D₁)

      odd : (k : ℕ) (x : fst K) → pos (suc (k · 2)) ℤ[ K ]· x ≡ x
      odd zero x = U.·IdR x
      odd (suc k) x = cong (x U.·_) (cong (x U.·_) (odd k x) ∙ kill x) ∙ U.·IdR x

      source : (coHomK-ptd 22 →∙ EM∙ A 22) ≃ B.source 22
      source = compEquiv (Shift.On.shift 2 18 A g , Shift.On.shifts 2 18 A g)
        (compEquiv (realize 20 fifth (S₊∙ 2 →∙ EM∙ A 22 ∙) ,
          subst (Coordinates 20 fifth) (sym (With.sphere A 2 20)) (Tenth.Words.lower A))
          (ST.map S.forget , S.mixed (Vanish.On.degree A 5)))
        where g = cup 2 20

      abstract
        mixed : (f : coHomK-ptd 22 →∙ EM∙ A 22) →
          B.column 22 (fst source f) ≡ realize 22 (undecic ∘ fst encode) (EM∙ A 22) f
        mixed f = cong ST.∣_∣₂ (M.On.Product.mixed A 19 f (fst h) fifth)
          ∙ Read.At.reduced h p K kill (compGroupHom shift g)
          ∙ cong (fst g) (eleventh-product (fst encode))
          ∙ homPresℤ· g _ (pos 11) ∙ odd 5 (fst g ST.∣ undecic ∘ fst encode ∣₂)
          where
          g : GroupHom (coHomGr 22 L) K
          g = Change.On.Map.induced A 21 f L

    abstract
      twenty-two : isEquiv (B.column 22)
      twenty-two = rCancelIsEquiv (B.column 22) (fst source)
        (subst isEquiv (sym (funExt mixed)) (transport-coordinates encode 22 undecic (EM∙ A 22)
          (upper A))) (snd source)

      below : B.Below 23
      below = (Tenth.On.Column.below h p A two , twenty-two) , B.odd 11

  abstract
    twenty : Mod 2 G.fib 20
    twenty A two = fibre (fst D.X.j) (Bottom.Fibre.connected h) A 20
      (isEquiv→isEmbedding (J.restriction (fst h) refl (fst D.X.j) (λ _ → refl) A 21
        (Bouquet.On.embedding (fst h) A 22 (fst (Column.below A two))))) (pt F.fib)

    acyclic : Mod 2 G.fib 21
    acyclic A two = fibre (fst D.X.j) (Bottom.Fibre.connected h) A 21
      (isEquiv→isEmbedding (J.restriction (fst h) refl (fst D.X.j) (λ _ → refl) A 22
        (Bouquet.On.embedding (fst h) A 23 (Column.below A two)))) (pt F.fib)

  module Cancellation = LoopCancellation.For G.fib (JamesConnectivity.On.connected-four h p) 18 acyclic

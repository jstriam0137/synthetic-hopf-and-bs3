{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesNinthColumn where

-- The pure and mixed James columns from the fourth divided power
-- on ΩS⁵. In the mixed column the coefficient is 105 · 9.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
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
open import StemSeven.JamesPowers using (right; Power; mul)
open import NineJamesPowers using (sextic)
open import SeventhDividedPower using (septic)
open import TwelfthJamesColumn using (module Eighth; module Coefficient)
open Eighth using (octic; eighth)
open Coefficient using (D₈)
open import EighthDividedPower using (module Next)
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
import NineJamesCoordinates as R
import FiveVanish as Vanish
import OddJames
import JamesSixteen
import JamesMixedFourteen
import NineJamesBouquet as Bouquet
import JamesRestriction as J
import JamesTest
import JamesColumnFourteen
import BottomConnectivity as Bottom
import JamesConnectivity
import LoopCancellation

module Nine = Next 13 8 septic octic (λ _ _ → refl)
open Nine renaming (word to ninth)

abstract
  ninth-product : Power 16 9 octic ninth
  ninth-product = Nine.coefficient eighth

module Coordinates18 (A : AbGroup ℓ-zero) where
  abstract
    twelve : Coordinates 12 sextic (EM∙ A 12)
    twelve = subst (λ u → Coordinates 12 u (EM∙ A 12))
      (funExt λ y → cong sextic (secEq encode y))
      (transport-coordinates (invEquiv encode) 12 (sextic ∘ fst encode) (EM∙ A 12) (R.On.U₁₂ A))

    fourteen : Coordinates 14 septic (EM∙ A 14)
    fourteen = Step.raise A 1 10 sextic septic (Shift.On.shift 2 10 A (cup 2 12))
      (Shift.On.shifts 2 10 A (cup 2 12)) (λ f w x → With.At.add A 13 f _ _) twelve

    sixteen : Coordinates 16 octic (EM∙ A 16)
    sixteen = Step.raise A 1 12 septic octic (Shift.On.shift 2 12 A (cup 2 14))
      (Shift.On.shifts 2 12 A (cup 2 14)) (λ f w x → With.At.add A 15 f _ _) fourteen

    eighteen : Coordinates 18 ninth (EM∙ A 18)
    eighteen = Step.raise A 1 14 octic ninth (Shift.On.shift 2 14 A (cup 2 16))
      (Shift.On.shifts 2 14 A (cup 2 16)) (λ f w x → With.At.add A 17 f _ _) sixteen

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module D = JamesColumnFourteen.On h p
  module F = D.F
  module G = D.G
  module Column (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where

    module B = BC.On (fst h) A
    private
      module P₁₆ = P.On V A 16
      module P₁₈ = P.On V A 18
      module C = Coordinates18 A

      module At (m : ℕ) where
        K = AbGroup→Group (H.coHomGr (suc m) A L)
        module U = GroupStr (snd K)
        kill = Change.On.ModTwo.double A m two L
        map : (coHomK-ptd (suc m) →∙ EM∙ A (suc m)) → GroupHom (coHomGr (suc m) L) K
        map = λ f → Change.On.Map.induced A m f L

        odd : (k : ℕ) (x : fst K) → pos (suc (k · 2)) ℤ[ K ]· x ≡ x
        odd zero x = U.·IdR x
        odd (suc k) x = cong (x U.·_) (cong (x U.·_) (odd k x) ∙ kill x) ∙ U.·IdR x

        abstract
          mod : (g : GroupHom (coHomGr (suc m) L) K) (k : ℕ) (u v : coHom (suc m) L)
              → u ≡ mul (suc (k · 2)) v → fst g u ≡ fst g v
          mod g k u v t = cong (fst g) t ∙ homPresℤ· g v _ ∙ odd k (fst g v)

      abstract
        linear : (k : ℕ) (u v : coHom 16 L) → u ≡ mul k v → D₁ ⌣ u ≡ mul k (D₁ ⌣ v)
        linear k u v e = cong (D₁ ⌣_) e ∙ right 2 16 k D₁ v

      source₁₆ : (coHomK-ptd 16 →∙ EM∙ A 16) ≃ B.source 16
      source₁₆ = compEquiv (realize 16 fourth (EM∙ A 16) , JamesSixteen.Classes16.lower A)
        (ST.map P₁₆.include , P₁₆.pure (subst (λ Z → isContr ST.∥ (V → Z) ∥₂)
          (sym (OddJames.On.sphere A 2 14)) (Vanish.On.degree A 3)))

      source₁₈ : (coHomK-ptd 18 →∙ EM∙ A 18) ≃ B.source 18
      source₁₈ = compEquiv (Shift.On.shift 2 14 A g , Shift.On.shifts 2 14 A g)
        (compEquiv (realize 16 fourth (S₊∙ 2 →∙ EM∙ A 18 ∙) ,
          subst (Coordinates 16 fourth) (sym (With.sphere A 2 16)) (JamesSixteen.Classes16.lower A))
          (ST.map P₁₈.forget , P₁₈.mixed (Vanish.On.degree A 4)))
        where g = cup 2 16

      abstract
        pure : (f : coHomK-ptd 16 →∙ EM∙ A 16) →
          B.column 16 (fst source₁₆ f) ≡ realize 16 (octic ∘ fst encode) (EM∙ A 16) f
        pure f = cong ST.∣_∣₂ (M.On.Constant.pure A 16 (fst h) (fst f ∘ fourth))
          ∙ At.mod 15 g 52 (Coefficient.On.d h p) D₈ (Coefficient.On.formula h p)
          where
          g : GroupHom (coHomGr 16 L) (At.K 15)
          g = At.map 15 f

        mixed : (f : coHomK-ptd 18 →∙ EM∙ A 18) →
          B.column 18 (fst source₁₈ f) ≡ realize 18 (ninth ∘ fst encode) (EM∙ A 18) f
        mixed f = cong ST.∣_∣₂ (M.On.Product.mixed A 15 f (fst h) fourth)
          ∙ At.mod 17 g 52 (D₁ ⌣ Coefficient.On.d h p) (D₁ ⌣ D₈)
            (linear 105 (Coefficient.On.d h p) D₈ (Coefficient.On.formula h p))
          ∙ At.mod 17 g 4 (D₁ ⌣ D₈) ST.∣ ninth ∘ fst encode ∣₂ (ninth-product (fst encode))
          where
          g : GroupHom (coHomGr 18 L) (At.K 17)
          g = At.map 17 f

    abstract
      sixteen : isEquiv (B.column 16)
      sixteen = rCancelIsEquiv (B.column 16) (fst source₁₆)
        (subst isEquiv (sym (funExt pure)) (transport-coordinates encode 16 octic (EM∙ A 16) C.sixteen)) (snd source₁₆)

      eighteen : isEquiv (B.column 18)
      eighteen = rCancelIsEquiv (B.column 18) (fst source₁₈)
        (subst isEquiv (sym (funExt mixed)) (transport-coordinates encode 18 ninth (EM∙ A 18) C.eighteen)) (snd source₁₈)

      below : B.Below 19
      below = (((JamesMixedFourteen.Comparison.below h p A two , sixteen) , B.odd 8) , eighteen) , B.odd 9

  abstract
    acyclic : Mod 2 G.fib 17
    acyclic A two = fibre (fst D.X.j) (Bottom.Fibre.connected h) A 17
      (isEquiv→isEmbedding (J.restriction (fst h) refl (fst D.X.j) (λ _ → refl) A 18
        (Bouquet.On.embedding (fst h) A 19 (Column.below A two)))) (pt F.fib)

  module Cancellation = LoopCancellation.For G.fib (JamesConnectivity.On.connected-four h p) 14 acyclic

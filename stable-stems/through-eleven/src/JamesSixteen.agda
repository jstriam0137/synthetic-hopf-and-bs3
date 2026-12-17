{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesSixteen where

-- The pure column in degree 16. The mixed summand vanishes because
-- H¹²(ΩS⁹; A) = 0. Changing coefficients sends the multiplier 3 to 1.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (isoToPath)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; _ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (coHomGr)
import Cubical.Cohomology.EilenbergMacLane.Base as H
open import WordClasses using (module First; module Step)
open import DividedCoordinates using (cup)
open import CohomologyCoordinates
open import EvenWordSquare using (module Four; module Eight)
open import JamesSixteenCoefficient using (fourth; second)
import JamesSixteenCoefficient as C
import FourthWordPower as W
open import FiveVanish using (connected₄)
open import FiveClasses using (encode)
open import FiveRestriction using (U; V; module Extend)
import FiveVanishNine as N
import FiveColumnsExtension as M
import FiveColumns
import CoefficientShift as Shift
import ChangeCoefficients as Change
import StemSeven.JamesReading as J

private
  connected₈ : isConnected 2 Eight.W
  connected₈ = subst (isConnected 2) (isoToPath (equivToIso N.Target.encode))
    (isConnectedSubtr 2 7 (isConnectedPath 9 (sphereConnected 9) _ _))

module Classes16 (A : AbGroup ℓ-zero) where
  private
    abstract
      one : Coordinates 4 Four.linear (EM∙ A 4)
      one = First.linear A 3 connected₄ Four.linear (λ _ _ → refl)

      two : Coordinates 8 Four.quadratic (EM∙ A 8)
      two = Step.raise A 3 2 Four.linear Four.quadratic (Shift.On.shift 4 2 A (cup 4 4))
        (Shift.On.shifts 4 2 A (cup 4 4)) (λ f w x → With.At.add A 7 f _ _) one

      three : Coordinates 12 W.cubic (EM∙ A 12)
      three = Step.raise A 3 6 Four.quadratic W.cubic (Shift.On.shift 4 6 A (cup 4 8))
        (Shift.On.shifts 4 6 A (cup 4 8)) (λ f w x → With.At.add A 11 f _ _) two

      eight : Coordinates 8 Eight.linear (EM∙ A 8)
      eight = First.linear A 7 connected₈ Eight.linear (λ _ _ → refl)

  abstract
    lower : Coordinates 16 fourth (EM∙ A 16)
    lower = transport-coordinates encode 16 W.quartic (EM∙ A 16)
      (Step.raise A 3 10 W.cubic W.quartic (Shift.On.shift 4 10 A (cup 4 12))
        (Shift.On.shifts 4 10 A (cup 4 12)) (λ f w x → With.At.add A 15 f _ _) three)

    upper : Coordinates 16 second (EM∙ A 16)
    upper = transport-coordinates N.Target.encode 16 Eight.quadratic (EM∙ A 16)
      (Step.raise A 7 6 Eight.linear Eight.quadratic (Shift.On.shift 8 6 A (cup 8 8))
        (Shift.On.shifts 8 6 A (cup 8 8)) (λ f w x → With.At.add A 15 f _ _) eight)

module On (h : Ω (S₊∙ 5) →∙ Ω (S₊∙ 9))
  (p : h ∘∙ J.read-word ≡ toSuspPointed (S₊∙ 8) ∘∙ J.collapse)
  (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
  private
    module P = FiveColumns.Summands V (S₊∙ 4) A 16
    module D = Classes16 A
    K = AbGroup→Group (H.coHomGr 16 A U)
    module B = GroupStr (snd K)
    X = coHomK-ptd 16 →∙ EM∙ A 16
    pure : X ≃ S.∥ (V → typ (S₊∙ 4) → EM A 16) ∥₂
    pure = compEquiv (realize 16 second (EM∙ A 16) , D.upper)
      (S.map P.include , P.pure (subst (λ Z → isContr S.∥ (V → typ Z) ∥₂)
        (sym (With.sphere A 4 12)) (N.On.twelve A)))
    col = S.map (Extend.compare A 16 (fst h))

    abstract
      odd : (x : fst K) → pos 3 ℤ[ K ]· x ≡ x
      odd x = cong (x B.·_) (cong (x B.·_) (B.·IdR x) ∙ Change.On.ModTwo.double A 15 two U x)
        ∙ B.·IdR x

      formula : (f : X) → col (fst pure f) ≡ realize 16 fourth (EM∙ A 16) f
      formula f = cong S.∣_∣₂ (M.On.Constant.pure A 16 (fst h) (fst f ∘ second))
        ∙ cong (fst g) (C.On.formula h p)
        ∙ homPresℤ· g S.∣ fourth ∣₂ (pos 3) ∙ odd _
        where
        g : GroupHom (coHomGr 16 U) K
        g = Change.On.Map.induced A 15 f U

  abstract
    sixteen : isEquiv col
    sixteen = rCancelIsEquiv col (fst pure)
      (subst isEquiv (sym (funExt formula)) D.lower) (snd pure)

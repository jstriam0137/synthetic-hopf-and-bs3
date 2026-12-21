{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixFourthColumn where

-- The comparison in degree 20 is integral. H¹⁵(ΩS¹¹) vanishes,
-- and the pure coordinate has unit coefficient.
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
open import OddWordFourth using (module Ten; quartic)
open import SixColumnsWords using (linear; quadratic; cubic)
open import SixFourthCoefficient using (fourth; second)
import SixFourthCoefficient as C
open import SixColumnsTest using (connected)
open import SixRestriction using (U; V; encode; u; module Extend)
import SixRestriction as R
import SixColumnsExtension as M
import FiveColumns
import CoefficientShift as Shift

private
  connected₁₀ : isConnected 2 Ten.W
  connected₁₀ = subst (isConnected 2) (isoToPath (equivToIso R.Target.encode))
    (isConnectedSubtr 2 9 (isConnectedPath 11 (sphereConnected 11) _ _))

module Classes (A : AbGroup ℓ-zero) where
  private
    abstract
      one : Coordinates 5 linear (EM∙ A 5)
      one = First.linear A 4 connected linear (λ _ _ → refl)

      two : Coordinates 10 quadratic (EM∙ A 10)
      two = Step.raise A 4 3 linear quadratic (Shift.On.shift 5 3 A (cup 5 5))
        (Shift.On.shifts 5 3 A (cup 5 5)) (λ f w x → With.At.add A 9 f _ _) one

      three : Coordinates 15 cubic (EM∙ A 15)
      three = Step.raise A 4 8 quadratic cubic (Shift.On.shift 5 8 A (cup 5 10))
        (Shift.On.shifts 5 8 A (cup 5 10)) (λ f w x → With.At.add A 14 f _ _) two

      ten : Coordinates 10 Ten.linear (EM∙ A 10)
      ten = First.linear A 9 connected₁₀ Ten.linear (λ _ _ → refl)

  abstract
    lower : Coordinates 20 fourth (EM∙ A 20)
    lower = transport-coordinates encode 20 quartic (EM∙ A 20)
      (Step.raise A 4 13 cubic quartic (Shift.On.shift 5 13 A (cup 5 15))
        (Shift.On.shifts 5 13 A (cup 5 15)) (λ f w x → With.At.add A 19 f _ _) three)

    upper : Coordinates 20 second (EM∙ A 20)
    upper = transport-coordinates R.Target.encode 20 Ten.quadratic (EM∙ A 20)
      (Step.raise A 9 8 Ten.linear Ten.quadratic (Shift.On.shift 10 8 A (cup 10 10))
        (Shift.On.shifts 10 8 A (cup 10 10)) (λ f w x → With.At.add A 19 f _ _) ten)

module On (h : Ω (S₊∙ 6) →∙ Ω (S₊∙ 11))
  (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
  (A : AbGroup ℓ-zero) where
  private
    module P = FiveColumns.Summands V (S₊∙ 5) A 20
    module D = Classes A
    X = coHomK-ptd 20 →∙ EM∙ A 20
    pure : X ≃ S.∥ (V → typ (S₊∙ 5) → EM A 20) ∥₂
    pure = compEquiv (realize 20 second (EM∙ A 20) , D.upper)
      (S.map P.include , P.pure (subst (λ Z → isContr S.∥ (V → typ Z) ∥₂)
        (sym (With.sphere A 5 15)) (R.On.fifteen A)))
    col = S.map (Extend.compare A 20 (fst h))

    abstract
      formula : (f : X) → col (fst pure f) ≡ realize 20 fourth (EM∙ A 20) f
      formula f = cong S.∣_∣₂ (M.On.Constant.pure A 20 (fst h) (fst f ∘ second))
        ∙ cong (S.map (fst f ∘_)) (C.On.formula h p)

  abstract
    twenty : isEquiv col
    twenty = rCancelIsEquiv col (fst pure)
      (subst isEquiv (sym (funExt formula)) D.lower) (snd pure)

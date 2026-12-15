{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineJamesCoordinates where

-- One more application of the derivative coordinate on each word space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; +-comm)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.James.LoopSuspEquiv as JL
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base using (coHomK)
import StemSeven.JamesFinite as F
import StemSeven.JamesProduct as P
import StemSeven.LoopPower as L

open import FiveClasses using (encode)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import CohomologyCoordinates
open import WordClasses
open import DividedCoordinates using (cup)
import DividedCoordinates as D
import CoefficientShift as Shift
import StemSeven.WordCoordinates as Three
open import StemSeven.JamesPowers using (quintic)
open import NineJamesPowers using (sextic)

private
  read = fst F.read-three
  conn = isConnectedSubtr 2 3
    (subst (λ n → isConnected n (S₊ 4)) (+-comm 2 3) (sphereConnected 4))

  read-words : (w : typ F.three) → fst encode (read w) ≡ P.as-words w
  read-words w = cong (λ c → fst (JL.ΩΣ≃J (S₊∙ 4) c) (read w))
    (isPropIsContr _ conn) ∙ secEq (JL.ΩΣ≃J (S₊∙ 4) conn) (P.as-words w)

  abstract
    cubic : L.cubic ≡ P.cubic ∘ fst encode
    cubic = isoFunInjective e _ _ (Iso.sec e (P.cubic ∘ P.as-words)
      ∙ funExt λ w → cong P.cubic (sym (read-words w)))
      where
      e : Iso (L.L → coHomK 12) (typ F.three → coHomK 12)
      e = elim.isIsoPrecompose read 14 (λ _ → coHomK 12 , T.isOfHLevelTrunc 14)
        (isConnectedFunSubtr 14 2 read F.read-three-connected)

  recover : {X Y : Type₀} (e : X ≃ Y) (n : ℕ) (c : Y → coHomK n) (K : Pointed₀)
    → Coordinates n (c ∘ fst e) K → Coordinates n c K
  recover e n c K r = subst (λ u → Coordinates n u K) (funExt λ y → cong c (secEq e y))
    (transport-coordinates (invEquiv e) n (c ∘ fst e) K r)

module On (A : AbGroup ℓ-zero) where
  private
    module R = D.On A

    ten : Coordinates 10 quintic (EM∙ A 10)
    ten = recover Three.encode 10 quintic (EM∙ A 10) R.U₁₀

    eight : Coordinates 8 P.quadratic (EM∙ A 8)
    eight = recover encode 8 P.quadratic (EM∙ A 8)
      (subst (λ b → Coordinates 8 b (EM∙ A 8)) FiveClasses.quadratic R.V₈)

  abstract
    U₁₂ : Coordinates 12 (sextic ∘ fst Three.encode) (EM∙ A 12)
    U₁₂ = transport-coordinates Three.encode 12 sextic (EM∙ A 12)
      (Step.raise A 1 8 quintic sextic (Shift.On.shift 2 8 A (cup 2 10))
        (Shift.On.shifts 2 8 A (cup 2 10)) (λ f w x → With.At.add A 11 f _ _) ten)

    V₁₂ : Coordinates 12 L.cubic (EM∙ A 12)
    V₁₂ = subst (λ c → Coordinates 12 c (EM∙ A 12)) (sym cubic)
      (transport-coordinates encode 12 P.cubic (EM∙ A 12)
        (Step.raise A 3 6 P.quadratic P.cubic (Shift.On.shift 4 6 A (cup 4 8))
          (Shift.On.shifts 4 6 A (cup 4 8)) (λ f w x → With.At.add A 11 f _ _) eight))

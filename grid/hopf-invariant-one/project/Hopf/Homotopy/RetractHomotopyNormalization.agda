{-# OPTIONS --safe --cubical #-}
module Hopf.Homotopy.RetractHomotopyNormalization where

-- A homotopy can be adjusted to prescribed values on a retract when
-- the target has uniformly identified loop spaces.  Loop types and
-- function types into them provide this structure in ordinary Cubical
-- Agda.  This is the restricted target API used by the sphere probe.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Pointed.Homogeneous using
  (isHomogeneous; isHomogeneousPath)
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty

private
  variable
    ℓP ℓD ℓT ℓL ℓU ℓZ ℓQ : Level

UniformLoops : (T : Type ℓT) (L : Type ℓL) → Type (ℓ-max ℓT ℓL)
UniformLoops T L = (t : T) → (t ≡ t) ≃ L

loopsOfEquivalentSpace : {T : Type ℓT} {U : Type ℓU} {L : Type ℓL}
  → T ≃ U → UniformLoops U L → UniformLoops T L
loopsOfEquivalentSpace e loops t = compEquiv (congEquiv e) (loops (equivFun e t))

loopsOfFunctionSpace : (Z : Type ℓZ) {T : Type ℓT} {L : Type ℓL}
  → UniformLoops T L → UniformLoops (Z → T) (Z → L)
loopsOfFunctionSpace Z loops f =
  compEquiv (invEquiv funExtEquiv) (equivΠCod (λ z → loops (f z)))

loopsOfHomogeneous : {T : Type ℓT} {point : T}
  → isHomogeneous (T , point) → UniformLoops T (point ≡ point)
loopsOfHomogeneous homogeneous t = pathToEquiv
  (λ i → Path (fst (homogeneous t (~ i)))
    (snd (homogeneous t (~ i))) (snd (homogeneous t (~ i))))

loopsOfPathType : (T : Type ℓT) {x y : T} (point : x ≡ y)
  → UniformLoops (x ≡ y) (point ≡ point)
loopsOfPathType T point = loopsOfHomogeneous (isHomogeneousPath T point)

module Retract {P : Type ℓP} {D : Type ℓD} {T : Type ℓT} {L : Type ℓL}
  (c : P → D) (r : D → P) (retract : (p : P) → r (c p) ≡ p)
  (loops : UniformLoops T L) (f g : D → T)
  (h : (d : D) → f d ≡ g d)
  (prescribed : (p : P) → f (c p) ≡ g (c p)) where

  adjusted : (d : D) → f d ≡ g d
  adjusted d = invEq (loops (f d))
    (equivFun (loops (f (c (r d))))
      (prescribed (r d) ∙ sym (h (c (r d))))) ∙ h d

  adjustedBeta : (p : P) → adjusted (c p) ≡ prescribed p
  adjustedBeta p =
    cong (λ q → invEq (loops (f (c p)))
        (equivFun (loops (f (c q))) (prescribed q ∙ sym (h (c q)))) ∙ h (c p))
      (retract p)
    ∙ cong (_∙ h (c p)) (retEq (loops (f (c p)))
        (prescribed p ∙ sym (h (c p))))
    ∙ compPathr-cancel (h (c p)) (prescribed p)

prescribeConstants : {Z : Type ℓZ} {P : Type ℓP} {Q : Type ℓQ}
  {L : Type ℓL} {T : Type ℓT}
  → (decision : Z ⊎ (Z → Empty.⊥))
  → (loops : UniformLoops Q L) → (e : (Z → Q) ≃ T)
  → (f g : (Z → P) → T)
  → (h : (t : Z → P) → f t ≡ g t)
  → (prescribed : (p : P) → f (λ _ → p) ≡ g (λ _ → p))
  → Σ ((t : Z → P) → f t ≡ g t)
      (λ w → (p : P) → w (λ _ → p) ≡ prescribed p)
prescribeConstants {Z = Z} (inl z) loops e f g h prescribed = R.adjusted , R.adjustedBeta
  where
  module R = Retract (λ p _ → p) (λ t → t z) (λ p → refl)
    (loopsOfEquivalentSpace (invEquiv e) (loopsOfFunctionSpace Z loops)) f g h prescribed
prescribeConstants {Z = Z} {Q = Q} {T = T} (inr no) loops e f g h prescribed =
  h , λ p → isProp→isSet (isContr→isProp targetContr) _ _ (h (λ _ → p)) (prescribed p)
  where
  functionContr : isContr (Z → Q)
  functionContr = (λ z → Empty.rec (no z)) , λ t → funExt λ z → Empty.rec (no z)
  targetContr : isContr T
  targetContr = isOfHLevelRespectEquiv 0 e functionContr

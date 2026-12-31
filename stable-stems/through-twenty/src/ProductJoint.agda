{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProductJoint where

-- Compare both projections of a highly connected product model.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_; ≡-×; fiberProjIso)
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; π'Gr)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; compGroupHom)
open import SuspendedClasses using (pointed)
open S using (∣_∣₂)

module At (n : ℕ) {D X Y : Pointed₀} (c : isConnected 3 (typ X)) (d : isConnected 3 (typ Y))
  (j : D →∙ (typ X × typ Y , pt X , pt Y)) where
  private
    P : Pointed₀
    P = (typ X × typ Y) , pt X , pt Y
    a : P →∙ X
    a = fst , refl
    b : P →∙ Y
    b = snd , refl

    abstract
      connected : isConnected 3 (typ P)
      connected = connectedFunPresConnected 3 {f = fst} c λ x →
        isConnectedRetractFromIso 3 (invIso (fiberProjIso _ (λ _ → typ Y) x)) d

  i = π'∘∙Hom n j
  l = π'∘∙Hom n a
  r = π'∘∙Hom n b
  first = compGroupHom i l
  second = compGroupHom i r
  private
    module A where
      V = fst (π'Gr n P)
      Same : V → V → Type₀
      Same x y = fst l x ≡ fst l y → fst r x ≡ fst r y → x ≡ y
      abstract
        agree : (x y : V) → Same x y
        agree = S.elim2 {C = Same} (λ _ _ → isSetΠ λ _ → isSetΠ λ _ → S.isSetPathImplicit) λ g h p q →
          T.rec2 (S.squash₂ _ _) (λ u v → pointed connected g h
            (funExt λ t → ≡-× (cong (λ z → fst z t) u) (cong (λ z → fst z t) v)))
            (Iso.fun S.PathIdTrunc₀Iso p) (Iso.fun S.PathIdTrunc₀Iso q)

  abstract
    joint : isInjective i → (x y : fst (π'Gr n D)) → fst first x ≡ fst first y →
      fst second x ≡ fst second y → x ≡ y
    joint mono x y p q = isInjective→isMono i mono (A.agree (fst i x) (fst i y) p q)

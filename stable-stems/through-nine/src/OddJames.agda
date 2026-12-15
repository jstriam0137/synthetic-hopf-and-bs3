{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddJames where

-- A James word is determined recursively by its initial value and
-- the based family obtained by adding a letter. Here changing the
-- basepoint uses homogeneity, so the argument needs no ring structure.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; _+_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
import Cubical.HITs.James.Base as J
import Cubical.HITs.James.LoopSuspEquiv as L
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; flipΩPath)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (IsoSphereMapΩ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; EM≃ΩEM+1∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomPointedElim)

module Letters (X : Pointed₀) (A : AbGroup ℓ-zero) (n : ℕ) where
  W = J.James X
  Y = EM∙ A (suc n)
  R : typ Y → Type₀
  R y = X →∙ (typ Y , y)
  slide : (y : typ Y) → R y ≃ (X →∙ Y)
  slide y = pathToEquiv (cong (X →∙_) (sym (isHomogeneousEM {G = A} (suc n) y)))

  prefix : (f : W → typ Y) (w : W) → R (f w)
  prefix f w = (λ x → f (x J.∷ w)) , sym (cong f (J.unit w))

  derive : (W → typ Y) → W → (X →∙ Y)
  derive f w = fst (slide (f w)) (prefix f w)

  module Recover (f g : W → typ Y) (q : derive f ≡ derive g) where
    step : (w : W) (p : f w ≡ g w) → PathP (λ i → R (p i)) (prefix f w) (prefix g w)
    step w p i = hcomp (λ j → λ
      { (i = i0) → retEq (slide (f w)) (prefix f w) j
      ; (i = i1) → retEq (slide (g w)) (prefix g w) j })
      (invEq (slide (p i)) (q i w))

    go : f J.[] ≡ g J.[] → (w : W) → f w ≡ g w
    go e J.[] = e
    go e (x J.∷ w) i = fst (step w (go e w) i) x
    go e (J.unit w j) i = snd (step w (go e w) i) (~ j)

  abstract
    injective : (a b : S.∥ (W → typ Y) ∥₂) → S.map derive a ≡ S.map derive b → a ≡ b
    injective = coHomPointedElim {G = A} n J.[] (λ _ → isPropΠ λ _ → isPropΠ λ _ → S.squash₂ _ _)
      λ f p → coHomPointedElim {G = A} n J.[] (λ _ → isPropΠ λ _ → S.squash₂ _ _)
        λ g r e → Iso.inv S.PathIdTrunc₀Iso
          (T.map (λ q → funExt (Recover.go f g q (p ∙ sym r))) (Iso.fun S.PathIdTrunc₀Iso e))

  vanish : isContr S.∥ (W → (X →∙ Y)) ∥₂ → isContr S.∥ (W → typ Y) ∥₂
  vanish c = S.∣ (λ _ → pt Y) ∣₂ , λ b → injective _ b (isContr→isProp c _ _)

module On (A : AbGroup ℓ-zero) where
  private
    loopEM : (d n : ℕ) → ((Ω^ d) (EM∙ A (d + n))) ≡ EM∙ A n
    loopEM zero n = refl
    loopEM (suc d) n = flipΩPath d
      ∙ cong (Ω^ d) (sym (EM≃ΩEM+1∙ {G = A} (d + n))) ∙ loopEM d n

  sphere : (d n : ℕ) → (S₊∙ d →∙ EM∙ A (d + n)) ≡ EM A n
  sphere d n = isoToPath (IsoSphereMapΩ d) ∙ cong typ (loopEM d n)

  H : ℕ → ℕ → Type₀
  H d n = S.∥ (J.James (S₊∙ d) → EM A n) ∥₂

  shift : (d n : ℕ) → isContr (H (suc d) n) → isContr (H (suc d) (suc (d + n)))
  shift d n c = Letters.vanish (S₊∙ (suc d)) A (d + n)
    (subst (λ Z → isContr S.∥ (J.James (S₊∙ (suc d)) → Z) ∥₂) (sym (sphere (suc d) n)) c)

  private
    initial : (d n : ℕ) → isProp (typ ((Ω^ d) (EM∙ A (suc n)))) → isContr (H d (suc n))
    initial d n prop = Letters.vanish (S₊∙ d) A n
      (S.∣ (λ _ → const∙ _ _) ∣₂ , S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong S.∣_∣₂ (funExt λ w → unique _ (f w)))
      where
      unique : isProp (S₊∙ d →∙ EM∙ A (suc n))
      unique = subst isProp (sym (isoToPath (IsoSphereMapΩ d))) prop

    odd₂ : (k : ℕ) → isContr (H 2 (suc (k · 2)))
    odd₂ zero = initial 2 0 (hLevelEM A 1 _ _ _ _)
    odd₂ (suc k) = shift 1 (suc (k · 2)) (odd₂ k)

    odd₄ : (k : ℕ) → isContr (H 4 (suc (k · 2)))
    odd₄ zero = initial 4 0 (isOfHLevelSuc 2 (isOfHLevelSuc 1 (hLevelEM A 1 _ _ _ _)) _ _ _ _)
    odd₄ (suc zero) = initial 4 2 (hLevelEM A 3 _ _ _ _ _ _ _ _)
    odd₄ (suc (suc k)) = shift 3 (suc (k · 2)) (odd₄ k)

  three : (k : ℕ) → isContr S.∥ (typ (Ω (S₊∙ 3)) → EM A (suc (k · 2))) ∥₂
  three k = subst (λ Z → isContr S.∥ (Z → EM A (suc (k · 2))) ∥₂)
    (isoToPath (equivToIso (L.J≃ΩΣ (S₊∙ 2) (isConnectedSubtr 2 1 (sphereConnected 2))))) (odd₂ k)

  five : (k : ℕ) → isContr S.∥ (typ (Ω (S₊∙ 5)) → EM A (suc (k · 2))) ∥₂
  five k = subst (λ Z → isContr S.∥ (Z → EM A (suc (k · 2))) ∥₂)
    (isoToPath (equivToIso (L.J≃ΩΣ (S₊∙ 4) (isConnectedSubtr 2 3 (sphereConnected 4))))) (odd₄ k)

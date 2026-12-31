{-# OPTIONS --safe --cubical --guardedness --syntactic-equality=1 --lossy-unification #-}
module LoopInverseAction where

-- Reversing the loops induces inversion on every homotopy group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open IsGroupHom
open S using (∣_∣₂)

module At (A : Pointed₀) (n : ℕ) where
  private
    L = Ω A
    P : Pointed₀
    P = (typ L × typ L) , (refl , refl)
    μ : P →∙ L
    μ = (λ x → fst x ∙ snd x) , sym (rUnit refl)
    D = S₊∙ (suc n)
    H = π'Gr n L
    K = π'Gr n P
    module X = GroupStr (snd H)
    module Y = GroupStr (snd K)
    p = π'∘∙Hom {A = P} {B = L} n (fst , refl)
    q = π'∘∙Hom {A = P} {B = L} n (snd , refl)
    m = π'∘∙Hom n μ

    pair : fst H → fst H → fst K
    pair = S.rec2 Y.is-set λ f g →
      ∣ (λ x → fst f x , fst g x) , (λ i → snd f i , snd g i) ∣₂

    abstract
      recover : (y : fst K) → pair (fst p y) (fst q y) ≡ y
      recover = S.elim (λ _ → S.isSetPathImplicit) λ g → cong ∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousProd (isHomogeneousPath _ _) (isHomogeneousPath _ _)) refl)

      same : {u v : D →∙ L} → fst u ≡ fst v → ∣ u ∣₂ ≡ ∣ v ∣₂
      same h = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) h)

  reverse = π'∘∙Hom {A = L} {B = L} n (sym , refl)
  abstract
    action : (x : fst H) → fst reverse x ≡ X.inv x
    action = S.elim (λ _ → S.isSetPathImplicit) λ f →
      let x = ∣ f ∣₂
          y = fst reverse x
          a = pair x X.1g
          b = pair X.1g y
          decompose : a Y.· b ≡ pair x y
          decompose = sym (recover _) ∙ cong₂ pair
            (pres· (snd p) a b ∙ cong₂ X._·_ (same refl) (same refl) ∙ X.·IdR _)
            (pres· (snd q) a b ∙ cong₂ X._·_ (same refl) (same refl) ∙ X.·IdL _)
          inverse : x X.· y ≡ X.1g
          inverse = sym (cong₂ X._·_ (same (funExt λ t → sym (rUnit (fst f t))))
            (same (funExt λ t → sym (lUnit (sym (fst f t))))))
            ∙ sym (pres· (snd m) a b) ∙ cong (fst m) decompose
            ∙ same (funExt λ t → rCancel (fst f t))
      in sym (X.·IdL y) ∙ cong (X._· y) (sym (X.·InvL x)) ∙ sym (X.·Assoc _ _ _)
        ∙ cong (X.inv x X.·_) inverse ∙ X.·IdR _

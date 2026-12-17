{-# OPTIONS --safe --cubical --guardedness --syntactic-equality=1 --lossy-unification #-}
module AdditiveAdjunction where

-- The suspension adjunction is additive for an arbitrary pointed target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'Gr≅πGr; GrIso-πΩ-π)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupIso; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupIso; invGroupIso; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·)
open IsGroupHom

open import Cubical.HITs.Sn using (ptSn)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rCancel; ∙∙lCancel)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Homotopy.Group.Base using (∙Π)
open import Cubical.HITs.Susp using (Susp∙; ΩSuspAdjointIso; merid; fromSusp→toΩ)

module On (A : Pointed₀) where
  L = Ω A

  private
    P : Pointed₀
    P = (typ L × typ L) , (refl , refl)
    μ : P →∙ L
    μ = (λ x → fst x ∙ snd x) , sym (rUnit refl)

    module Products (n : ℕ) where
      D = S₊∙ (suc n)
      H = π'Gr n L
      K = π'Gr n P
      module H = GroupStr (snd H)
      module K = GroupStr (snd K)
      p = π'∘∙Hom {A = P} {B = L} n (fst , refl)
      q = π'∘∙Hom {A = P} {B = L} n (snd , refl)
      m = π'∘∙Hom n μ

      pair : fst H → fst H → fst K
      pair = S.rec2 K.is-set λ f g →
        S.∣ (λ x → fst f x , fst g x) , (λ i → snd f i , snd g i) ∣₂

      abstract
        recover : (y : fst K) → pair (fst p y) (fst q y) ≡ y
        recover = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousProd (isHomogeneousPath _ _) (isHomogeneousPath _ _)) refl)

        law : (f g : D →∙ L) →
          S.∣ (λ t → fst f t ∙ fst g t) , (cong₂ _∙_ (snd f) (snd g) ∙ sym (rUnit refl)) ∣₂ ≡
          S.∣ f ∣₂ H.· S.∣ g ∣₂
        law f g = same {v = μ ∘∙ ((λ t → fst f t , fst g t) , (λ i → snd f i , snd g i))} refl
          ∙ cong (fst m) (sym decompose) ∙ pres· (snd m) a b
          ∙ cong₂ H._·_ left right
          where
          x y : fst H
          x = S.∣ f ∣₂
          y = S.∣ g ∣₂
          a : fst K
          a = S.∣ (λ t → fst f t , refl) , (λ i → snd f i , refl) ∣₂
          b : fst K
          b = S.∣ (λ t → refl , fst g t) , (λ i → refl , snd g i) ∣₂
          same : {u v : D →∙ L} → fst u ≡ fst v → S.∣ u ∣₂ ≡ S.∣ v ∣₂
          same e = cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) e)
          left : fst m a ≡ x
          left = same (funExt λ t → sym (rUnit (fst f t)))
          right : fst m b ≡ y
          right = same (funExt λ t → sym (lUnit (fst g t)))
          decompose : a K.· b ≡ pair x y
          decompose = sym (recover _) ∙ cong₂ pair
            (pres· (snd p) a b ∙ cong₂ H._·_ (same refl) (same refl) ∙ H.·IdR x)
            (pres· (snd q) a b ∙ cong₂ H._·_ (same refl) (same refl) ∙ H.·IdL y)

  module At (n : ℕ) where
    D = S₊∙ (suc n)
    E = S₊∙ (suc (suc n))

    down : E →∙ A → D →∙ L
    down = fromSusp→toΩ

    private
      module P = Products n

      normalize : (f g : E →∙ A) →
        fst (down (∙Π f g)) ≡ (λ x → fst (down f) x ∙ fst (down g) x)
      normalize f g =
           (funExt (λ x → (sym (rUnit (cong (fst (∙Π f g)) (merid x ∙ sym (merid (ptSn _))))))
                             ∙∙ cong-∙ (fst (∙Π f g)) (merid x) (sym (merid (ptSn _)))
                             ∙∙ cong (cong (fst (∙Π f g)) (merid x) ∙_) (cong sym lem)
                              ∙ sym (rUnit (cong (fst (∙Π f g)) (merid x)))))
         where
         lem : cong (fst (∙Π f g)) (merid (ptSn (suc n))) ≡ refl
         lem = (λ i → (sym (snd f) ∙∙ cong (fst f) (rCancel (merid (ptSn _)) i) ∙∙ snd f)
                     ∙ (sym (snd g) ∙∙ cong (fst g) (rCancel (merid (ptSn _)) i) ∙∙ snd g))
             ∙ (λ i → ∙∙lCancel (snd f) i ∙ ∙∙lCancel (snd g) i)
              ∙ sym (rUnit refl)

       -- We get that botᵣ⁻ (and hence botᵣ) is homomorphism

    abstract
      additive : (f g : E →∙ A) → S.∣ down (∙Π f g) ∣₂ ≡
        S.∣ down f ∣₂ P.H.· S.∣ down g ∣₂
      additive f g = cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) (normalize f g))
        ∙ P.law (down f) (down g)

    adj : GroupIso (π'Gr (suc n) A) (π'Gr n L)
    fst adj = S.setTruncIso (invIso ΩSuspAdjointIso)
    snd adj = makeIsGroupHom (S.elim2 (λ _ _ → S.isSetPathImplicit) additive)

{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereAddition where

-- On positive homotopy groups a unital binary operation induces
-- the ordinary addition. Pairing is defined on set truncations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SuspendedClasses using (pointed)
open IsGroupHom
open ST using (∣_∣₂)

module At (n : ℕ) (X : Pointed₀) (c : isConnected 3 (typ X))
  (m : typ X → typ X → typ X)
  (l : (x : typ X) → m (pt X) x ≡ x)
  (r : (x : typ X) → m x (pt X) ≡ x) where
  private
    S = S₊∙ (suc n)
    P : Pointed₀
    P = (typ X × typ X) , pt X , pt X
    G = π'Gr n X
    D = π'Gr n P
    module A = GroupStr (snd G)
    module B = GroupStr (snd D)
    p = π'∘∙Hom {A = P} {B = X} n (fst , refl)
    q = π'∘∙Hom {A = P} {B = X} n (snd , refl)
    u = π'∘∙Hom {A = P} {B = X} n ((λ z → m (fst z) (snd z)) , l (pt X))
    pair : (S →∙ X) → (S →∙ X) → S →∙ P
    fst (pair f g) a = fst f a , fst g a
    snd (pair f g) i = snd f i , snd g i
    both : fst G → fst G → fst D
    both = ST.rec2 ST.squash₂ (λ f g → ∣ pair f g ∣₂)
    abstract
      recover : (x : fst D) → both (fst p x) (fst q x) ≡ x
      recover = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ∣_∣₂ (λ i → fst f , λ j →
          rUnit (cong fst (snd f)) (~ i) j , rUnit (cong snd (snd f)) (~ i) j)

      left : (x y : fst G) → fst p (both x y) ≡ x
      left = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ f g →
        pointed c _ f refl
      right : (x y : fst G) → fst q (both x y) ≡ y
      right = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ f g →
        pointed c _ g refl

      parts : (x y : fst G) → both x y ≡ both x A.1g B.· both A.1g y
      parts x y = cong₂ both
        (sym (pres· (snd p) _ _ ∙ cong₂ A._·_ (left x A.1g) (left A.1g y) ∙ A.·IdR x))
        (sym (pres· (snd q) _ _ ∙ cong₂ A._·_ (right x A.1g) (right A.1g y) ∙ A.·IdL y))
        ∙ recover _
  abstract
    addition : (f g h : S →∙ X) → ((s : typ S) → fst h s ≡ m (fst f s) (fst g s)) →
      ∣ h ∣₂ ≡ ∣ f ∣₂ A.· ∣ g ∣₂
    addition f g h e = pointed c h _ (funExt e)
      ∙ cong (fst u) (parts ∣ f ∣₂ ∣ g ∣₂)
      ∙ pres· (snd u) (both ∣ f ∣₂ A.1g) (both A.1g ∣ g ∣₂)
      ∙ cong₂ A._·_ (pointed c _ f (funExt λ s → r (fst f s)))
        (pointed c _ g (funExt λ s → l (fst g s)))

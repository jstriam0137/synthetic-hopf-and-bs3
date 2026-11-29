{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.CircleTour where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Univalence
open import Cubical.Data.Nat using (zero; suc)
open import Cubical.Data.Int using (ℤ; pos; negsuc; _+_; -_; _·_; +Comm; ·Comm; -Cancel)
open import Cubical.Data.Sigma
open import Cubical.HITs.S1.Base hiding (_·_)
import Cubical.HITs.S1.Properties as S
import Cubical.HITs.PropositionalTruncation as PT

inverse-unique : {ℓ : Level} {X : Type ℓ} {x : X} (p q : x ≡ x)
  → p ∙ q ≡ refl → q ≡ sym p
inverse-unique p q h = lUnit q ∙ cong (_∙ q) (sym (lCancel p))
  ∙ sym (assoc (sym p) p q) ∙ cong (sym p ∙_) h ∙ sym (rUnit (sym p))

intLoop-negative : (m : ℤ) → sym (intLoop m) ≡ intLoop (- m)
intLoop-negative m = sym (inverse-unique (intLoop m) (intLoop (- m))
  (intLoop-hom m (- m) ∙ cong intLoop (-Cancel m)))

power : ℤ → S¹ → S¹
power m = S.rec base (intLoop m)

image-intLoop : (m n : ℤ) → cong (power m) (intLoop n) ≡ intLoop (n · m)
image-intLoop m (pos zero) = refl
image-intLoop m (pos (suc n)) = cong-∙ (power m) (intLoop (pos n)) loop
  ∙ cong (_∙ intLoop m) (image-intLoop m (pos n))
  ∙ intLoop-hom (pos n · m) m ∙ cong intLoop (+Comm (pos n · m) m)
image-intLoop m (negsuc zero) = intLoop-negative m
image-intLoop m (negsuc (suc n)) = cong-∙ (power m) (intLoop (negsuc n)) (sym loop)
  ∙ cong₂ _∙_ (image-intLoop m (negsuc n)) (intLoop-negative m)
  ∙ intLoop-hom (negsuc n · m) (- m) ∙ cong intLoop (+Comm (negsuc n · m) (- m))

powers-commute : (m n : ℤ) (x : S¹) → power m (power n x) ≡ power n (power m x)
powers-commute m n base = refl
powers-commute m n (loop i) j =
  (image-intLoop m n ∙ cong intLoop (·Comm n m) ∙ sym (image-intLoop n m)) j i

normal-rec : (y : S¹) → base ≡ y → (p : y ≡ y)
  → Σ[ m ∈ ℤ ] (S.rec y p ≡ power m)
normal-rec y k = J (λ y k → (p : y ≡ y) → Σ[ m ∈ ℤ ] (S.rec y p ≡ power m))
  (λ p → winding p , cong (S.rec base) (sym (decodeEncode base p))) k

rec-eta : {ℓ : Level} {X : Type ℓ} (f : S¹ → X) → f ≡ S.rec (f base) (cong f loop)
rec-eta f = funExt λ { base → refl ; (loop i) → refl }

normalize : (f : S¹ → S¹) → PT.∥ Σ[ m ∈ ℤ ] (f ≡ power m) ∥₁
normalize f = PT.map choose (S.isConnectedS¹ (f base))
  where
  choose : base ≡ f base → Σ[ m ∈ ℤ ] (f ≡ power m)
  choose k = fst n , (rec-eta f ∙ snd n)
    where
    n : Σ[ m ∈ ℤ ] (S.rec (f base) (cong f loop) ≡ power m)
    n = normal-rec (f base) k (cong f loop)

split-circle : (f r : S¹ → S¹) → ((x : S¹) → r (f x) ≡ x) → isEquiv f
split-circle f r section = PT.rec (isPropIsEquiv f) first (normalize f)
  where
  first : (Σ[ m ∈ ℤ ] (f ≡ power m)) → isEquiv f
  first (m , p) = PT.rec (isPropIsEquiv f) second (normalize r)
    where
    second : (Σ[ n ∈ ℤ ] (r ≡ power n)) → isEquiv f
    second (n , q) = isoToIsEquiv (iso f r reverse section)
      where
      reverse : (x : S¹) → f (r x) ≡ x
      reverse x = cong (λ g → g (r x)) p ∙ cong (power m) (funExt⁻ q x)
        ∙ powers-commute m n x ∙ sym (cong (power n) (funExt⁻ p x))
        ∙ sym (funExt⁻ q (f x)) ∙ section x

circle-split-equiv : {C : Type} → PT.∥ S¹ ≃ C ∥₁
  → (f : S¹ → C) (r : C → S¹) → ((x : S¹) → r (f x) ≡ x) → isEquiv f
circle-split-equiv {C} circle f r section = PT.rec (isPropIsEquiv f)
  (λ e → transport (λ i → Property (ua e i)) split-circle f r section) circle
  where
  Property : Type → Type
  Property C = (f : S¹ → C) (r : C → S¹) → ((x : S¹) → r (f x) ≡ x) → isEquiv f

-- The point and whole generating loop are retained in the certificate.
tour-by-collapse : {C : Type} → PT.∥ S¹ ≃ C ∥₁ → (y : C) (p : y ≡ y)
  → (r : C → S¹) (point : r y ≡ base)
  → PathP (λ i → point i ≡ point i) (cong r p) loop → isEquiv (S.rec y p)
tour-by-collapse circle y p r point generator = circle-split-equiv circle (S.rec y p) r
  (funExt⁻ (rec-eta (λ x → r (S.rec y p x))
    ∙ cong (λ (z : Σ[ x ∈ S¹ ] (x ≡ x)) → S.rec (fst z) (snd z)) (ΣPathP (point , generator))
    ∙ sym (rec-eta (λ x → x))))

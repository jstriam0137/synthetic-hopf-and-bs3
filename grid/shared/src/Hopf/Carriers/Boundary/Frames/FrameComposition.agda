{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Boundary.Frames.FrameComposition where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.GroupoidLaws using (rUnit)

module Construction {ℓ : Level} (A P : Type ℓ) (F : P → A → Type ℓ) where
  record Frame : Type ℓ where
    constructor frame
    field
      lower : A
      cells : (p : P) → F p lower
  open Frame public

  observe : (p : P) → Frame → Σ A (F p)
  observe p f = lower f , cells f p

  composite : {a b c : Frame} → a ≡ b → b ≡ c → a ≡ c
  composite p q i = frame (lower ((p ∙ q) i))
    (λ t → snd ((cong (observe t) p ∙ cong (observe t) q) i))

  pointwiseFill : {a b c : Frame} (p : a ≡ b) (q : b ≡ c) →
    PathP (λ k → a ≡ q k) p (composite p q)
  pointwiseFill p q k i = frame (lower (compPath-filler p q k i))
    (λ t → snd (compPath-filler (cong (observe t) p) (cong (observe t) q) k i))

  pointwiseRightUnit : {a b : Frame} (p : a ≡ b) → p ≡ composite p (λ _ → b)
  pointwiseRightUnit p j i = frame (lower (rUnit p j i))
    (λ t → snd (rUnit (cong (observe t) p) j i))

  abstract
    agrees : {a b c : Frame} (p : a ≡ b) (q : b ≡ c) → p ∙ q ≡ composite p q
    agrees {a = a} p q j i = hcomp
      (λ k → λ { (j = i0) → compPath-filler p q k i ; (j = i1) → pointwiseFill p q k i
               ; (i = i0) → a ; (i = i1) → q k }) (p i)


  abstract
    mapAgreement : {ℓ' : Level} {B : Type ℓ'} (f : Frame → B)
      {a b c : Frame} (p : a ≡ b) (q : b ≡ c) →
      cong f p ∙ cong f q ≡ cong f (composite p q)
    mapAgreement f {a = a} p q = cong fst
      (compPath-unique (refl {x = f a}) (cong f p) (cong f q)
        (cong f p ∙ cong f q , compPath-filler (cong f p) (cong f q))
        (cong f (composite p q) , (λ j i → f (pointwiseFill p q j i))))

{-# OPTIONS --safe --cubical --guardedness #-}
module OrderedJamesPairs where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; cong-∙)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; toSusp; toSuspPointed; toΩ→fromSusp)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Data.Nat using (ℕ)
import Cubical.HITs.James.Base as W
import Cubical.HITs.James.Inductive.Base as I

-- Forget the length bound, while computing literally on each letter.
flatten : {X : Pointed₀} {n : ℕ} → I.𝕁ames X n → W.James X
flatten I.[] = W.[]
flatten (x I.∷ w) = x W.∷ flatten w
flatten (I.incl w) = flatten w
flatten (I.incl∷ x w i) = x W.∷ flatten w
flatten (I.unit w i) = W.unit (flatten w) i
flatten (I.coh w i j) = W.unit (flatten w) (i ∨ j)

module Pairs (X Y : Pointed₀)
  (pair : typ X → typ X → typ (Ω Y))
  (right-base : (x : typ X) → pair x (pt X) ≡ refl)
  (left-base : (y : typ X) → pair (pt X) y ≡ refl) where
  private
    σ = toSuspPointed X
    read : W.James X → typ (Ω (Susp∙ (typ X)))
    read W.[] = refl
    read (x W.∷ w) = fst σ x ∙ read w
    read (W.unit w i) = (lUnit (read w) ∙ cong (_∙ read w) (sym (snd σ))) i

    row : typ X → X →∙ Ω Y
    row x = pair x , right-base x
    walk : typ X → Susp (typ X) → typ Y
    walk x = fst (toΩ→fromSusp (row x))
    prefix : typ X → W.James X → typ (Ω Y)
    prefix x w = cong (walk x) (read w)

    -- Read one prefix letter against a singleton suffix.
    prefix-one : (x y : typ X) → prefix x (y W.∷ W.[]) ≡ pair x y
    prefix-one x y = cong (cong (walk x)) (sym (rUnit (toSusp X y)))
      ∙ cong-∙ (walk x) (merid y) (sym (merid (pt X)))
      ∙ cong (pair x y ∙_) (cong sym (right-base x)) ∙ sym (rUnit (pair x y))

    erase : (t : Susp (typ X)) → walk (pt X) t ≡ pt Y
    erase north = refl
    erase south = refl
    erase (merid y j) i = left-base y i j
    prefix-base : (w : W.James X) → prefix (pt X) w ≡ refl
    prefix-base w i j = erase (read w j) i

  -- Each new letter contributes its pairs with the previous suffix.
  all-pairs : W.James X → typ (Ω Y)
  all-pairs W.[] = refl
  all-pairs (x W.∷ w) = prefix x w ∙ all-pairs w
  all-pairs (W.unit w i) = (lUnit (all-pairs w)
    ∙ cong (_∙ all-pairs w) (sym (prefix-base w))) i

  one-law : (x : typ X) → all-pairs (x W.∷ W.[]) ≡ refl
  one-law x = sym (rUnit refl)

  two-law : (x y : typ X) → all-pairs (x W.∷ y W.∷ W.[]) ≡ pair x y
  two-law x y = cong₂ _∙_ (prefix-one x y) (one-law y) ∙ sym (rUnit (pair x y))

{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.ChamberCovers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.SumFin.Base using (Fin)
open import Cubical.Relation.Nullary using (Discrete; yes; no; ¬_; Discrete→isSet)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.ChamberCollection as CC

private
  variable ℓF ℓG ℓX ℓT : Level

module Cover {F : Type ℓF} {G : Type ℓG} (decF : Discrete F) (decG : Discrete G)
  (p : F → G) (positive : G → Bool) (X : Pointed ℓX) where
  module Source = CC.Collection decF (λ f → positive (p f)) X
  module Target = CC.Collection decG positive X
  open Source using (Weight)
  module Lifts (r : G) (k : ℕ) (enum : Fin k ≃ fiber p r) where
    lifts : Fin k → F
    lifts i = fst (fst enum i)
    distinct : (i j : Fin k) → lifts i ≡ lifts j → i ≡ j
    distinct i j h = sym (retEq enum i)
      ∙ cong (invEq enum) (Σ≡Prop (λ f → Discrete→isSet decG (p f) r) h)
      ∙ retEq enum j
    copies-at-lift : (w : Weight) (i : Fin k)
      → Target.put r w Target.zero-faces (p (lifts i))
        ≡ Source.stack k lifts (λ _ → w) Source.zero-faces (lifts i)
    copies-at-lift w i = cong (Target.put r w Target.zero-faces) (snd (fst enum i))
      ∙ Target.put-at r w Target.zero-faces
      ∙ cong (λ g q → Target.oriented g w q ∙ refl) (sym (snd (fst enum i)))
      ∙ sym (funExt (Source.inside k lifts (λ _ → w) Source.zero-faces distinct i))
    copies : (w : Weight)
      → (λ f → Target.put r w Target.zero-faces (p f))
        ≡ Source.stack k lifts (λ _ → w) Source.zero-faces
    copies w = funExt at
      where
      at : (f : F) → Target.put r w Target.zero-faces (p f)
        ≡ Source.stack k lifts (λ _ → w) Source.zero-faces f
      at f with decG (p f) r
      ... | yes h = subst (λ f → Target.put r w Target.zero-faces (p f)
          ≡ Source.stack k lifts (λ _ → w) Source.zero-faces f)
        (cong fst (secEq enum (f , h))) (copies-at-lift w (invEq enum (f , h)))
      ... | no h = Target.put-away r (p f) w Target.zero-faces (λ q → h (sym q))
        ∙ sym (Source.outside k lifts (λ _ → w) Source.zero-faces f
          (λ i q → h (sym (cong p q) ∙ snd (fst enum i))))

  module Realize (T : Type ℓT) (realize : Source.Faces → T) (root : F)
    (move : (f : F) (w : Weight) (a : Source.Faces)
      → PT.∥ (realize (Source.put f w a) ≡ realize (Source.put root w a)) ∥₁) where
    module Collect = Source.Realize T realize root move
    restriction : (r : G) (k : ℕ) → PT.∥ Fin k ≃ fiber p r ∥₁ → (w : Weight)
      → PT.∥ (realize (λ f → Target.put r w Target.zero-faces (p f))
        ≡ realize (Source.put root (Source.sum-weights k (λ _ → w)) Source.zero-faces)) ∥₁
    restriction r k finite w = PT.rec PT.squash₁
      (λ en → PT.map (λ q → cong realize (Lifts.copies r k en w) ∙ q)
        (Collect.collect k (Lifts.lifts r k en) (λ _ → w) Source.zero-faces)) finite

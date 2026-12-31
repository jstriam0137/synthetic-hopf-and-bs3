{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TernarySquareDifference where

-- The choice of two fourth-power nullhomotopies is immaterial on
-- S¹⁰ × S¹⁹. Two integral-square nullhomotopies on which the secondary
-- operation vanishes thus differ by a loop annihilated after cup product.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (compPathr-cancel; compPathl-cancel)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; lCancel; cong-∙)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ; -ₖ_)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import TernarySecondary using (m; base; operation; Signs; SquareZero; Fourth; Choice)
open import TernaryWhiteheadAxes using (A; B; K; L; u; gap)
import ReducedFourthPower as P

sq : K → L
sq v = v ⌣ₖ v

pull : {v w : K} → v ≡ w → Signs w → Signs v
pull p (l , r) = (cong (fst P.operation) p ∙ l) ,
  (cong (λ z → fst P.operation (-ₖ z)) p ∙ r)

pull-square : {v w : K} → v ≡ w → SquareZero w → SquareZero v
pull-square p h = cong sq p ∙ h

private
  abstract
    invert : {Y : Type₀} {s t : Y} (p : s ≡ t) (q : t ≡ s) → p ∙ q ≡ refl → q ≡ sym p
    invert p q r = sym (compPathl-cancel (sym p) q) ∙ cong (sym p ∙_) r ∙ sym (rUnit _)

    paths : (v : A → B → typ P.V) (p q : (x : A) (y : B) → v x y ≡ refl) →
      T.∥ ((x : A) (y : B) → p x y ≡ q x y) ∥₁
    paths v p q = T.map (λ h x y → sym (invert (sym (p x y)) (q x y) (h x y)))
      (gap (λ x y → sym (p x y) ∙ q x y))

    agree : (p q : (x : A) (y : B) → Signs (u x)) →
      T.∥ ((x : A) (y : B) → p x y ≡ q x y) ∥₁
    agree p q = T.map2 (λ l r x y i → l x y i , r x y i)
      (paths (λ x _ → fst P.operation (u x)) (λ x y → fst (p x y)) (λ x y → fst (q x y)))
      (paths (λ x _ → fst P.operation (-ₖ u x)) (λ x y → snd (p x y)) (λ x y → snd (q x y)))

    compare : {Y : Type₀} {s : Y} (f : L → Y) {z : L}
      (p q : z ≡ 0ₖ 20) (a : f z ≡ s) (b : f (0ₖ 20) ≡ s) →
      sym a ∙ cong f p ∙ b ≡ refl → sym a ∙ cong f q ∙ b ≡ refl →
      cong f (sym p ∙ q) ≡ refl
    compare f p q a b l r = cong-∙ f (sym p) q
      ∙ cong (sym (cong f p) ∙_) (sym (compPathr-cancel (sym b) (cong f q))
        ∙ cong (_∙ sym b) (invert (sym a) _ r ∙ sym (invert (sym a) _ l))
        ∙ compPathr-cancel (sym b) (cong f p))
      ∙ lCancel _

module On (n : Choice) where
  abstract
    transport-test : (v w : K) (p : v ≡ w) (a : Signs w) (s : SquareZero w) →
      operation n (w , a , s) ≡ refl →
      operation n (v , pull p a , pull-square p s) ≡ refl
    transport-test v w = J (λ w p → (a : Signs w) (s : SquareZero w) →
      operation n (w , a , s) ≡ refl →
      operation n (v , pull p a , pull-square p s) ≡ refl)
      λ { (l , r) s e → cong (operation n)
        (λ i → v , (lUnit l (~ i) , lUnit r (~ i)) , lUnit s (~ i)) ∙ e }

    difference : (p q : (x : A) (y : B) → Signs (u x))
      (s t : (x : A) (y : B) → SquareZero (u x)) →
      ((x : A) (y : B) → operation n (u x , p x y , s x y) ≡ refl) →
      ((x : A) (y : B) → operation n (u x , q x y , t x y) ≡ refl) →
      T.∥ ((x : A) (y : B) → cong (m (u x)) (sym (s x y) ∙ t x y) ≡ refl) ∥₁
    difference p q s t l r = T.map (λ h x y → compare (m (u x)) (s x y) (t x y)
      (n (u x) (p x y)) (base (u x)) (l x y)
      (cong (λ z → operation n (u x , z , t x y)) (h x y) ∙ r x y)) (agree p q)

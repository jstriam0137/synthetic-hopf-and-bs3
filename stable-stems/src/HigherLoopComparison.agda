{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module HigherLoopComparison where

-- An extension into Ω⁷S⁹ annihilates the stabilized CP⁵ obstruction,
-- up to a factor of four, even when it agrees only on the line.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import StemSeven.ProjectiveExtension using (module CP; L; attach; total; obs; power)
open import StemSeven.ProjectiveThree using (power-times)
open import StemSeven.ProjectiveFour using (bottom)
open import HigherLoopTarget using (B)
import HigherLoopTarget as Target
open import HigherLoopSuspension using (j; j-power; stabilize; null; iterate)
import HigherLoopCell as Cells
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Homotopy.Loopspace using (Ω)

incl : CP.HP 1 → CP.HP 5
incl = CP.inclusion 4 ∘ bottom

module At (A : Pointed₀) (loose : (b : typ (Ω A)) → T.∥ b ≡ refl ∥₁)
  (J : L → typ (Ω A))
  (square : (x : L) → J (power 2 x) ≡ iterate A 2 (J x)) where
  W = typ (Ω A)
  open Cells.At A loose using (twice)

  chart = CP.Successor.successor 4
  quad : W → W
  quad = twice ∘ twice

  abstract
    double : (x : L) → J (power 2 x) ≡ twice (J x)
    double x = square x ∙ cong (J x ∙_) (sym (rUnit (J x)))

    four : (x : L) → J (power 4 x) ≡ quad (J x)
    four x = cong J (sym (power-times 2 2 x)) ∙ double (power 2 x) ∙ cong twice (double x)

    tip : (g : CP.HP 5 → W) → T.∥ ((x : S₊ 9) → g (CP.inclusion 4 (attach 4 x)) ≡ refl) ∥₁
    tip g = T.map (λ h x → cong g (sym (retEq chart (CP.inclusion 4 (attach 4 x)))
      ∙ cong (invEq chart) (P.push (invEq (total 4) x))) ∙ h)
      (loose (g (invEq chart (P.inr tt))))

    reduce : ((d : CP.HP 4 → W) → ((x : CP.HP 1) → d (bottom x) ≡ refl) →
        T.∥ ((a : S₊ 9) → twice (twice (d (attach 4 a))) ≡ refl) ∥₁) →
      (f : CP.HP 4 → L) (g : CP.HP 5 → W) →
      ((x : CP.HP 1) → J (f (bottom x)) ≡ g (incl x)) →
      T.∥ ((a : S₊ 9) → J (power 4 (f (attach 4 a))) ≡ refl) ∥₁
    reduce vanish f g agree = T.rec T.squash₁ (λ t →
      T.map (λ v a → four (f (attach 4 a)) ∙ cong quad (to-difference a (t a)) ∙ v a)
        (vanish d eq)) (tip g)
      where
      d : CP.HP 4 → W
      d z = J (f z) ∙ sym (g (CP.inclusion 4 z))
      eq : (x : CP.HP 1) → d (bottom x) ≡ refl
      eq x = cong (_∙ sym (g (incl x))) (agree x) ∙ rCancel (g (incl x))
      to-difference : (a : S₊ 9) → g (CP.inclusion 4 (attach 4 a)) ≡ refl →
        J (f (attach 4 a)) ≡ d (attach 4 a)
      to-difference a t = rUnit u ∙ cong (u ∙_) (cong sym (sym t))
        where
        u : W
        u = J (f (attach 4 a))

abstract
  compare : (e₄ : isContr (π' 11 (S₊∙ 7))) (f : CP.HP 4 → L) (g : CP.HP 5 → Target.W) →
    ((x : CP.HP 1) → j (f (bottom x)) ≡ g (incl x)) →
    stabilize (obs 4 (power 4 ∘ f)) ≡ 1π' 16
  compare e₄ f g agree = T.rec (ST.squash₂ _ _) (null (power 4 ∘ f ∘ attach 4))
    (At.reduce B Target.loose j (j-power 2) (Target.On.vanishing e₄) f g agree)

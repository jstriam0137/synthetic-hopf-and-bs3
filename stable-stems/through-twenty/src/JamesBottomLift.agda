{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesBottomLift where

-- The bottom letter of a James word lifts to the fibre of the
-- James–Hopf map. Its composite with the projection gives suspension.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Group.LES using (module π'LES)

-- A based nullhomotopy determines a based lift. The two sides of the
-- square at the basepoint agree via its diagonal.
module FibreLift {X A B : Pointed₀} (f : A →∙ B) (u : X →∙ A)
                 (q : f ∘∙ u ≡ const∙ X B) where
  private
    null : (x : typ X) → fst f (fst u x) ≡ pt B
    null x i = fst (q i) x

    based : null (pt X) ≡ cong (fst f) (snd u) ∙ snd f
    based = (λ k i → snd (q i) (k ∧ i)) ∙ (λ k i → snd (q (i ∧ ~ k)) i)

  lift : X →∙ π'LES.fib f
  fst lift x = fst u x , null x
  snd lift = cong (fst u (pt X) ,_) based
    ∙ (λ i → snd u i , compPath-filler' (cong (fst f) (snd u)) (snd f) (~ i))

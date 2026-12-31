{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeInclusion where

-- The previous Adams stage maps into the relative fibre. In slot
-- nine take the strict square of Sq⁴ with the ordinary projection.
-- This fixes the comparison on nullhomotopies, not just on classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool.Base using (Bool)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import StableProfiles using (P3)
open import TwentyRelativeSquare using (Spots)
import TwentyRelativeSquare as E

module On (l : Bool) (X : Pointed₀) (o : Spots P3 X) where
  module V = E.With l
  private module R = V.AtSpace X o
  module C = R.A
  module G = R.B

  private
    F = C.F.q
    u = V.ψ
    square : (x : typ X) → fst F (fst C.j x) ≡ fst u (fst G.q x)
    square x i = fst (R.square i) x
    component : (x : typ X) (k : E.L.Idx) → fst F (fst C.j x) k ≡ fst u (fst G.q x) k
    component x (9 , _) = refl
    component x k = λ i → square x i k

  α : (x : typ X) → fst F (fst C.j x) ≡ fst u (fst G.q x)
  α x i k = component x k i

  private
    path = cong (fst u) (snd G.q) ∙ snd u
    base : square (pt X) ∙ path ≡ snd F
    base = cong fst (compPath-unique (square (pt X)) path refl
      (_ , compPath-filler' (square (pt X)) path)
      (_ , λ i → snd (R.square (~ i)))) ∙ sym (lUnit (snd F))

    agree : (k : E.L.Idx) →
      component (pt X) k ∙ (λ i → path i k) ≡ (λ i → snd F i k)
    agree (9 , _) = cong (λ z → refl ∙ (cong (fst (Sq⁺∙ 60 4)) (snd C.m) ∙ z))
      (sym (lUnit (snd (Sq⁺∙ 60 4))))
    agree k@(0 , _) = λ i j → base i j k
    agree k@(1 , _) = λ i j → base i j k
    agree k@(2 , _) = λ i j → base i j k
    agree k@(3 , _) = λ i j → base i j k
    agree k@(4 , _) = λ i j → base i j k
    agree k@(5 , _) = λ i j → base i j k
    agree k@(6 , _) = λ i j → base i j k
    agree k@(7 , _) = λ i j → base i j k
    agree k@(8 , _) = λ i j → base i j k

  φ : G.next →∙ C.next
  φ .fst z = fst C.j (fst z) , α (fst z) ∙ (cong (fst u) (snd z) ∙ snd u)
  φ .snd i = pt C.B , λ j k → agree k i j

  formula : (z : typ G.next) → fst φ z ≡
    (fst C.j (fst z) , α (fst z) ∙ (cong (fst V.ψ) (snd z) ∙ snd V.ψ))
  formula z = refl

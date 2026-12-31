{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFrontMotion where

-- After base change every allowed change of the four paths is
-- induced by one loop of the input on U⁺.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as T
open import MarkedHighNull using (B)
import MarkedSecondLayer as Layer
open import ProbeFront using (module At-point)
open import ProbeWideMark using (to-U)
open import PointwiseProbeNull using (module P)
open P using (U⁺)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import ProbeFrontCore using (Vector)
open import ProbeFrontInput using (s; module Frame)
open import ProbeMatchRule using (Move; module By; module Along)
open import ProbeProjectiveRestriction using (W′; restrict)
import ProbeMatchDecode as Decode

motion : Move → typ U⁺ → Vector
motion a x = 0ₖ 50 , By.m4 a x , By.m5 a x , By.m6 a x
act : Move → (x : typ U⁺) → fst s x ≡ fst s x
act a x = At-point.shift (fst s x) (motion a x)
w₀ = fst restrict
u : typ W′ → typ U⁺
u w = fst to-U (w₀ w)

module At (l : B →∙ Ω Layer.H) where
  module A = Frame l using (Match; module S; delta; route; accept)
  open A using (Match; route)
  module Pair (p q : Match) where
    module V = Along l p q using (Data; obtain)
    module D = Decode.At-line.Pair l p q using (Pin)
    Effect : Move → Type
    Effect a = (w : typ W′) → act a (u w) ∙ route q (w₀ w) ≡ route p (w₀ w)
    private
      abstract
        combined : (a : Move) → V.Data a → (w : typ W′) →
          A.delta (w₀ w) p q ≡ motion a (u w)
        combined a (_ , v , x , y , z) w i =
          v w i , x (w₀ w) i , y (w₀ w) i , z w i
        moves : (a : Move) → V.Data a → Effect a
        moves a d w = A.S.With.apply (w₀ w) (A.accept (w₀ w)) p q (motion a (u w)) (combined a d w)
    abstract
      obtain : D.Pin → T.∥ Σ[ a ∈ Move ] Effect a ∥₁
      obtain h = T.map (λ { (a , d) → a , moves a d }) (V.obtain h)

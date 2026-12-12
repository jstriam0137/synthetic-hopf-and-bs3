{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesReading where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import StemSeven.JamesBottomLift public
import StemSeven.JamesStage as S
module M = S.At 2

identity : stage →∙ M.stage
identity = (λ z → z) , snd M.bottom

read-word : stage →∙ Ω (S₊∙ 5)
read-word = M.read ∘∙ identity

realize : Q.fib →∙ Ω (S₊∙ 5)
realize = read-word ∘∙ (fst , refl)

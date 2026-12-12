{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module JoinCross where

-- A genuine CP⁴ family at dimension fifteen. Its bottom degree
-- divides twice the input power for every pair of charts.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed using (pt)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (abs)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (Susp)
open import StemSeven.ProjectiveExtension using (module CP)
open import JoinDegree using (degree)
open import JoinSlots using (Q'; four; src; e)
open import JoinPower using (scale; stabilize; up-equiv)
open import CrossPower using (Loops)
open import BS3Diagonal using (Line; T; o)
import BS3Cross as X
import JoinConvert as J

S W : T → Type₀
S z = Q' 14 (Line z)
W z = four (Q' 2 (Line z))

Family : Type₀
Family = (u : CP.HP 4) → S (fst u) → W (fst u)

private
  U : T → Type₀
  U z = Susp (J.A z) → Loops (CP.coordinates 3 z)

  lift : (z : T) → U z → S z → W z
  lift z v = fst (e (Line z)) ∘ stabilize v ∘ fst (up-equiv 8 (src (Line z)))

abstract
  derive : (a : S o ≃ S₊ 15) (b : W o ≃ S₊ 15) (n : ℕ) → X.Result n →
    Σ[ C ∈ Family ] Σ[ k ∈ ℕ ]
      k · abs (degree 15 (fst b ∘ C (pt (CP.HP∙ 4)) ∘ invEq a)) ≡ 2 · n
  derive a b n u = (λ x → lift (fst x) (J.g n u x)) ,
    subst (λ v → Σ[ k ∈ ℕ ] k · abs (degree 15 (fst b ∘ lift o v ∘ invEq a)) ≡ 2 · n)
      (sym (J.base n u)) (scale n J.f J.r (fst J.q) J.two
         (compEquiv (invEquiv a) (up-equiv 8 (src (Line o))))
         (compEquiv (e (Line o)) b))

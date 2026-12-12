{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedKanCellComparison where

-- The next cell step takes the full local tail square as an argument.
-- This form retains its faces for higher ambient coherence.
open import Cubical.Foundations.Prelude
import Hopf.Foundations.NormalizedKan as Kan
import Hopf.Foundations.NormalizedKanCongruence as Congruence

private
  variable ℓX ℓS ℓT ℓA ℓB ℓE : Level

module Structure {X : Type ℓX} {S : Type ℓS} {E : Type ℓE}
  (unit : X → S) (constant : X → E) where
  module N = Kan.Structure unit constant
  module G = Congruence.Structure unit constant

  comparison : {A : Type ℓA} {B : Type ℓB}
    (before : A → N.Map) (interpret : B → N.Map) (program : A → B)
    (lower : (a : A) → before a ≡ interpret (program a))
    {a b : A} {c : B} (path : a ≡ b) (tail : program b ≡ c)
    (local : before b ≡ interpret c)
    (movingTail : PathP (λ i → lower b i ≡ interpret c) local (cong interpret tail)) →
    PathP (λ i → lower a i ≡ interpret c)
      (N.concatenate (cong before path) local)
      (cong interpret (cong program path ∙ tail))
  comparison before interpret program lower {a = a} {c = c}
    path tail local movingTail i j = outS (N.compose
      {φ = i ∨ ~ i ∨ j ∨ ~ j}
      (λ k → λ { (i = i0) → middle i0 j
                 ; (i = i1) → G.congruence interpret (cong program path) tail (~ k) j
                 ; (j = i0) → lower a i
                 ; (j = i1) → interpret c })
      (inS (middle i j)))
    where
    middle : (i : I) → lower a i ≡ interpret c
    middle i = N.concatenate (λ k → lower (path k) i) (movingTail i)

module Precompose {X : Type ℓX} {S : Type ℓS} {T : Type ℓT} {E : Type ℓE}
  (unit : X → S) (pre : S → T) (constant : X → E) where
  module Before = Structure (λ x → pre (unit x)) constant
  module After = Structure unit constant
  module P = Kan.Precompose unit pre constant

  inputNatural : {A : Type ℓA} {B : Type ℓB}
    (before : A → Before.N.Map) (interpret : B → Before.N.Map) (program : A → B)
    (lower : (a : A) → before a ≡ interpret (program a))
    {a b : A} {c : B} (path : a ≡ b) (tail : program b ≡ c)
    (local : before b ≡ interpret c)
    (movingTail : PathP (λ i → lower b i ≡ interpret c) local (cong interpret tail))
    (i j : I) →
    P.map (Before.comparison before interpret program lower path tail local movingTail i j)
    ≡ After.comparison (λ a → P.map (before a)) (λ b → P.map (interpret b)) program
        (λ a → cong P.map (lower a)) path tail (cong P.map local)
        (λ i j → P.map (movingTail i j)) i j
  inputNatural before interpret program lower path tail local movingTail i j = refl

{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ElevenIncidence where

-- The circle bundle through its incidence-eleven Moore pair.
-- Keep the next cell for the continuation of the filtration.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.TwoCells using (Two)
open import StemSeven.WordBundle using (Rstage)
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.MiddleOrder using (Degree)
import StemSeven.MiddleOrder as Order
import NineIncidence as Nine

import TenIncidence as Ten
open import CircleEleventhPower using (module TwentyTwo)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension)

module Tenth (s : Ten.Model) where
  open Ten.Model s
  open Nine.Stages using (attach)

  abstract
    dim : Dimension ℓ-zero 20 (P.cofib a₁₉)
    dim = attach 19 a₁₉ (attach 18 (Nine.Model.a₁₈ previous) (Ten.Ninth.dim previous))

record Data (A B Y : Type₀) : Type₀ where
  constructor model
  field
    previous : Ten.Data A B
    a₂₁ : S₊ 21 → P.cofib (Ten.Model.a₂₀ previous)
    a₂₂ : S₊ 22 → P.cofib a₂₁
    compare : P.cofib a₂₂ ≃ Y
    pointed : T.∥ Σ[ p ∈ collapse (a₂₁ (ptSn 21)) ≡ ptSn 21 ]
      Degree 20 (collapse ∘ a₂₁ , p) 11 ∥₁

Model = Data (Rstage 9) (Rstage 10) (Rstage 11)
module Model = Data

module On (s : Model) where
  open Model s
  X = P.cofib a₂₁
  read : X → R
  read = Nine.Stages.read 11 compare ∘ P.inr

  abstract
    connected : isConnectedFun 23 read
    connected = isConnectedComp (Nine.Stages.read 11 compare) P.inr 23
      (isConnectedFunSubtr 23 1 (Nine.Stages.read 11 compare) (Nine.Stages.connected 11 compare))
      (inrConnected 23 (λ _ → tt) a₂₂ (isConnected→isConnectedFun 23 (sphereConnected 22)))

private
  open Nine.Stages using (step; attach; read; connected)
  extend : (s : Ten.Model) → Two 20 (P.cofib (Ten.Model.a₂₀ s)) (Rstage 11) → Model
  extend s (a , b , k , r , p) = model s a b k M.pointed
    where
    u = Ten.Model.a₂₀ s
    d = Tenth.dim s
    module M = Order.On 19 u d a (attach 20 u d) b r p
      (read 11 k) (connected 11 k) 9 TwentyTwo.equivalence TwentyTwo.annihilate

abstract
  stages : T.∥ Model ∥₁
  stages = T.rec T.squash₁ (λ s → T.map (extend s) (step 10 (Ten.Model.compare s))) Ten.stages

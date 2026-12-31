{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenIncidence where

-- The two cells of the tenth word stage have incidence ten.
-- Stopping before the last odd cell still computes πᵢ(S³) for i ≤ 20
-- and surjects in degree 21.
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
open import CircleTenthSquare using (module Twenty)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
import EightIncidence as Eight
import StemSeven.CellChain as Cells

module Ninth (s : Nine.Model) where
  open Nine.Model s using (previous; a₁₇)
  open Eight.Model previous using (earlier; a₁₅; a₁₆)
  open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
  open Enhanced e using (t; a₈; a₉; a₁₀)
  open Nine.Stages using (attach)

  abstract
    dim : Dimension ℓ-zero 18 (P.cofib a₁₇)
    dim = attach 17 a₁₇ (attach 16 a₁₆ (attach 15 a₁₅ (attach 14 a₁₄ (attach 13 a₁₃
      (attach 12 a₁₂ (attach 11 a₁₁ (attach 10 a₁₀ (attach 9 a₉ (attach 8 a₈ (Cells.On.dim t))))))))))

record Data (A Y : Type₀) : Type₀ where
  constructor model
  field
    previous : Nine.Data A
    a₁₉ : S₊ 19 → P.cofib (Nine.Model.a₁₈ previous)
    a₂₀ : S₊ 20 → P.cofib a₁₉
    compare : P.cofib a₂₀ ≃ Y
    pointed : T.∥ Σ[ p ∈ collapse (a₁₉ (ptSn 19)) ≡ ptSn 19 ]
      Degree 18 (collapse ∘ a₁₉ , p) 10 ∥₁

Model = Data (Rstage 9) (Rstage 10)
module Model = Data

module On (s : Model) where
  open Model s
  X = P.cofib a₁₉
  read : X → R
  read = Nine.Stages.read 10 compare ∘ P.inr

  abstract
    connected : isConnectedFun 21 read
    connected = isConnectedComp (Nine.Stages.read 10 compare) P.inr 21
      (isConnectedFunSubtr 21 1 (Nine.Stages.read 10 compare) (Nine.Stages.connected 10 compare))
      (inrConnected 21 (λ _ → tt) a₂₀ (isConnected→isConnectedFun 21 (sphereConnected 20)))

private
  open Nine.Stages using (step; attach; read; connected)
  extend : (s : Nine.Model) → Two 18 (P.cofib (Nine.Model.a₁₈ s)) (Rstage 10) → Model
  extend s (a , b , k , r , p) = model s a b k M.pointed
    where
    u = Nine.Model.a₁₈ s
    d = Ninth.dim s
    module M = Order.On 17 u d a (attach 18 u d) b r p
      (read 10 k) (connected 10 k) 8 Twenty.equivalence Twenty.annihilate

abstract
  stages : T.∥ Model ∥₁
  stages = T.rec T.squash₁ (λ s → T.map (extend s) (step 9 (Nine.Model.compare s))) Nine.stages

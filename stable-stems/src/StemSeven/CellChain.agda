{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CellChain where

-- Normal form for an eleven-dimensional total space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
import SyntheticGeometry.Cellular.HomotopyDimension as D
open import StemSeven.CellCollapse

record Chain (R : Type₀) : Type₀ where
  constructor chain
  field
    a₃ : S₊ 3 → S₊ 3
    a₄ : S₊ 4 → P.cofib a₃
    a₅ : S₊ 5 → P.cofib a₄
    a₆ : S₊ 6 → P.cofib a₅
    a₇ : S₊ 7 → P.cofib a₆
    a₈ : S₊ 8 → P.cofib a₇
    a₉ : S₊ 9 → P.cofib a₈
    a₁₀ : S₊ 10 → P.cofib a₉
    r : P.cofib a₁₀ → S₊ 10
    extends : (z : P.cofib a₉) → r (P.inr z) ≡ collapse z
    read : P.cofib a₁₀ → R
    connected : isConnectedFun 12 read

private
  point : (n : ℕ) → D.Dimension ℓ-zero n Unit
  point 0 = D.unit
  point (suc n) = D.weaken (point n)
  attach : (n : ℕ) {X : Type₀} (a : S₊ n → X) →
    D.Dimension ℓ-zero n X → D.Dimension ℓ-zero (suc n) (P.cofib a)
  attach n a d = D.pushout n (λ _ → tt) a (D.sphere n) (point (suc n)) (D.weaken d)

module On {R : Type₀} (t : Chain R) where
  open Chain t public
  X₄ = P.cofib a₃
  X₁₀ = P.cofib a₉
  link : X₁₀ → R
  link = read ∘ P.inr
  abstract
    dim : D.Dimension ℓ-zero 8 (P.cofib a₇)
    dim = attach 7 a₇ (attach 6 a₆ (attach 5 a₅ (attach 4 a₄
      (attach 3 a₃ (D.sphere 3)))))
    covers : isConnectedFun 10 link
    covers = isConnectedComp read _ 10 (isConnectedFunSubtr 10 2 _ connected)
      (isConnectedFunSubtr 10 1 _ (inrConnected 11 (λ _ → tt) a₁₀
        (isConnected→isConnectedFun 11 (sphereConnected 10))))

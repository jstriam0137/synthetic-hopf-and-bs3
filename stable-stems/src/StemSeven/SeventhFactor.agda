{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SeventhFactor where

-- A homotopy out of the six-skeleton suffices to descend a
-- degree-seven cohomology representative to the top sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
import SyntheticGeometry.Cellular.HomotopyDimension as D
open import StemSeven.PairCollapse using (inc; collapse)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.MooreJamesCell using (R)
import StemSeven.CellChain as Cells
open import StemSeven.NineRunLift using (module On)

private
  point : (n : ℕ) → D.Dimension ℓ-zero n Unit
  point 0 = D.unit
  point (suc n) = D.weaken (point n)
  attach : (n : ℕ) {X : Type₀} (a : S₊ n → X) →
    D.Dimension ℓ-zero n X → D.Dimension ℓ-zero (suc n) (P.cofib a)
  attach n a d = D.pushout n (λ _ → tt) a (D.sphere n) (point (suc n)) (D.weaken d)

module At (e : Enhanced) where
  open Enhanced e
  open On e using (X₆; X₇; X₈; g)
  open Cells.On t using (link; covers)
  abstract
    six : D.Dimension ℓ-zero 6 X₆
    six = attach 5 a₅ (attach 4 a₄ (attach 3 a₃ (D.sphere 3)))
    seven : D.Dimension ℓ-zero 7 X₇
    seven = attach 6 a₆ six
    covers₈ : isConnectedFun 9 g
    covers₈ = isConnectedComp link (λ x → P.inr (P.inr x)) 9 (isConnectedFunSubtr 9 1 _ covers)
      (isConnectedComp (inc a₉) (inc a₈) 9
        (inrConnected 9 (λ _ → tt) a₉
          (isConnected→isConnectedFun 9 (isConnectedSubtr 9 1 (sphereConnected 9))))
        (inrConnected 9 (λ _ → tt) a₈ (isConnected→isConnectedFun 9 (sphereConnected 8))))

  module To {A : Type₀} (f : X₇ → A) (a : A) where
    private
      module Descent (p : (x : X₆) → f (P.inr x) ≡ a) where
        h : S₊ 7 → A
        h north = f (P.inl tt)
        h south = a
        h (merid x i) = (cong f (P.push x) ∙ p (a₆ x)) i
        q : (x : X₇) → f x ≡ h (collapse x)
        q (P.inl tt) = refl
        q (P.inr x) = p x
        q (P.push z i) j = compPath-filler (cong f (P.push z)) (p (a₆ z)) j i
    abstract
      lift-top : isConnected 8 A → T.∥ Σ[ h ∈ (S₊ 7 → A) ] f ≡ h ∘ collapse ∥₁
      lift-top c = T.map (λ p → Descent.h p , funExt (Descent.q p))
        (six (λ x → f (P.inr x) ≡ a) (λ x → isConnectedPath 7 c _ _))

{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TopQuotient where

-- The quotient by a low dimensional subcomplex detects nullhomotopies
-- into any sufficiently connected type, and represents every class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

module Cell (n : ℕ) (A B : Type₀) (p : B → A) (d : Dim.Dimension ℓ-zero n A) where
  C = P.Pushout p (λ _ → tt)
  Q : C → Susp B
  Q (P.inl _) = north
  Q (P.inr _) = south
  Q (P.push b i) = merid b i

  module In (Y : Type₀) (c : isConnected (suc (suc (suc n))) Y) where
    abstract
      detect : (f g : Susp B → Y) → ((x : C) → f (Q x) ≡ g (Q x)) →
        T.∥ ((z : Susp B) → f z ≡ g z) ∥₁
      detect f g h = T.rec T.squash₁ (λ w → T.map (build w)
        (d (λ a → w ≡ h (P.inl a)) (λ a →
          isConnectedPath (suc n) (isConnectedPath (suc (suc n)) c _ _) _ _)))
        (Dim.inhabited (isConnectedSubtr' (suc n) 1
          (isConnectedPath (suc (suc n)) c (f north) (g north))))
        where
        build : (w : f north ≡ g north) → ((a : A) → w ≡ h (P.inl a)) →
          (z : Susp B) → f z ≡ g z
        build w r north = w
        build w r south = h (P.inr tt)
        build w r (merid b i) =
          (_◁_ {A = λ j → f (merid b j) ≡ g (merid b j)} (r (p b))
            (λ j → h (P.push b j))) i

      onto : (f : C → Y) (y : Y) → T.∥ Σ[ g ∈ (Susp B → Y) ] ((x : C) → f x ≡ g (Q x)) ∥₁
      onto f y = T.map build (d (λ a → f (P.inl a) ≡ y)
        (λ a → isConnectedSubtr (suc n) 1 (isConnectedPath (suc (suc n)) c _ _)))
        where
        build : ((a : A) → f (P.inl a) ≡ y) →
          Σ[ g ∈ (Susp B → Y) ] ((x : C) → f x ≡ g (Q x))
        build r = g , agree
          where
          g : Susp B → Y
          g north = y
          g south = f (P.inr tt)
          g (merid b i) = (sym (r (p b)) ∙ cong f (P.push b)) i
          agree : (x : C) → f x ≡ g (Q x)
          agree (P.inl a) = r a
          agree (P.inr _) = refl
          agree (P.push b i) j = compPath-filler' (sym (r (p b))) (cong f (P.push b)) j i

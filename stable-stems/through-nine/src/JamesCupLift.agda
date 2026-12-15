{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module JamesCupLift where

-- A representative of the external cup on Sⁿ × Sⁿ lifts to S²ⁿ by
-- dimension. The two axes contract independently, which is exactly
-- what is needed to read the ordered pairs of a reduced word.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp; toSuspPointed)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.James.Base as J
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr; isConnectedSubtr')
open import Cubical.ZCohomology.Base using (coHomK)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; sphere)
open import SyntheticGeometry.Cellular.DimensionFibrations using (sigma-dimension)
import OrderedJamesPairs as Pairs

-- The alphabet has dimension n = d + 2. Write 2n as required by the
-- positive-degree cup product so the comparison uses no transport.
module At (d : ℕ) where
  private
    n = 2 + d
    m = 2 + (suc d + suc d)
    S = S₊ n
    X = S₊∙ n
    Y = S₊∙ (suc m)
    V = typ (Ω Y)
    σ = toSuspPointed X

    product : S → S → coHomK m
    product x y = _⌣ₖ_ {n = n} {m = n} Tr.∣ x ∣ₕ Tr.∣ y ∣ₕ

  James = Ω (S₊∙ (suc n)) →∙ Ω (S₊∙ (suc m))
  Agreement : (typ (Ω (S₊∙ (suc n))) ≃ J.James X) → (V → coHomK m) → James → Type₀
  Agreement e v h = (h ∘∙ σ ≡ const∙ X (Ω Y)) ×
    ((x y : S) → v (fst h (invEq e (x J.∷ y J.∷ J.[]))) ≡ product x y)

  private
    LiftCup : S × S → Type₀
    LiftCup (x , y) = fiber (Tr.∣_∣ₕ {A = S₊ m} {n = 2 + m}) (product x y)

    abstract
      lift-product : PT.∥ ((p : S × S) → LiftCup p) ∥₁
      lift-product = dim LiftCup
        (λ p → isConnectedSubtr (suc m) 1 (truncation-unit-connected (2 + m) (product (fst p) (snd p))))
        where
        dim : Dimension ℓ-zero m (S × S)
        dim = subst (λ k → Dimension ℓ-zero k (S × S)) (cong suc (+-suc (suc d) (suc d)))
          (sigma-dimension n n (sphere n) (λ _ → sphere n))

      contract-axis : (f : S → V) → PT.∥ ((x : S) → f x ≡ refl) ∥₁
      contract-axis f = sphere n (λ x → f x ≡ refl) (λ x →
        isConnectedPath (suc n) (isConnectedPath (2 + n)
          (isConnectedSubtr' (suc d) (3 + n) (sphereConnected (suc m))) _ _) _ _)

    module With (e : typ (Ω (S₊∙ (suc n))) ≃ J.James X)
                (unit : (x : S) → fst e (fst σ x) ≡ x J.∷ J.[])
                (v : V → coHomK m)
                (rule : (x : S₊ m) → v (toSusp (S₊∙ m) x) ≡ Tr.∣ x ∣ₕ)
                (lifted : (p : S × S) → LiftCup p) where
      Witness = Σ[ h ∈ James ] Agreement e v h

      pair : S → S → V
      pair x y = toSusp (S₊∙ m) (fst (lifted (x , y)))

      module Axes (right : (x : S) → pair x (pt X) ≡ refl)
                  (left : (y : S) → pair (pt X) y ≡ refl) where
        module P = Pairs.Pairs X Y pair right left
        read : typ (Ω (S₊∙ (suc n))) → V
        read x = P.all-pairs (fst e x)

        bottom : (x : S) → read (fst σ x) ≡ refl
        bottom x = cong P.all-pairs (unit x) ∙ P.one-law x

        h : James
        h = read , cong read (sym (snd σ)) ∙ bottom (pt X)

        abstract
          read-two : (x y : S) → read (invEq e (x J.∷ y J.∷ J.[])) ≡ pair x y
          read-two x y = cong P.all-pairs (secEq e (x J.∷ y J.∷ J.[])) ∙ P.two-law x y

          witness : Witness
          witness = h , →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt bottom) ,
            λ x y → cong v (read-two x y) ∙ rule (fst (lifted (x , y))) ∙ snd (lifted (x , y))

      build : PT.∥ Witness ∥₁
      build = PT.rec PT.squash₁ (λ right → PT.map (Axes.witness right)
        (contract-axis (pair (pt X)))) (contract-axis (λ x → pair x (pt X)))

  abstract
    extension : (e : typ (Ω (S₊∙ (suc n))) ≃ J.James X)
      → ((x : S) → fst e (fst σ x) ≡ x J.∷ J.[])
      → (v : V → coHomK m) → ((x : S₊ m) → v (toSusp (S₊∙ m) x) ≡ Tr.∣ x ∣ₕ)
      → PT.∥ Σ[ h ∈ James ] Agreement e v h ∥₁
    extension e unit v rule = PT.rec PT.squash₁ (With.build e unit v rule) lift-product

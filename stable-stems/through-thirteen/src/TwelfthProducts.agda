{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthProducts where

-- All eleven ordered products of positive degrees adding to 12 vanish.
-- Each has a factor killed by two, and both inputs desuspend five times.
-- The target need not be known to vanish.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; invGroupEquiv; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import SphereSections using (πˢ; sphere≤; from-base)
open import SuspensionComposition using (S; iterate)
open import ThreeByThree using (send; Period)
open import SpectrumDescent using (module From; outer; read-at)
open import MuClassification using (C₂; exists)
open import SixClassification using (P)
import NineClassification
import StableStemsThroughSeven as Low
import TwelfthSection
import TwelfthLifts as L

private
  Two : Group₀ → Type₀
  Two G = (x : fst G) → Period 2 G x

  abstract
    transfer : {A B : Group₀} → GroupEquiv A B → Two A → Two B
    transfer {B = B} e h x = cong (pos 2 ℤ[ B ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) _ (h (invEq (fst e) x))

    trivial : {G : Group₀} → isContr (fst G) → Two G
    trivial h x = isContr→isProp h _ _

    cube : Two P
    cube (x , y , z) = ≡-× (bit x) (≡-× (bit y) (bit z))
      where
      bit : Two C₂
      bit = Chart.period 1 C₂ idGroupEquiv

    ninth : Two (Stem.G 9 0)
    ninth x = T.rec (GroupStr.is-set (snd (Stem.G 9 0)) _ _)
      (λ c → transfer (NineClassification.Basis.stable c) cube x) exists

module At (k : ℕ) where
  K : ℕ → Group₀
  K s = πˢ s (sphere≤ (k + 12))

  module Product (m : ℕ) {F G : Group₀}
    (left : GroupEquiv F (π'Gr (suc (5 + m)) (S 13)))
    (right : GroupEquiv G (π'Gr 24 (S (5 + m))))
    (a : isSurjective (outer m 8 5)) (b : isSurjective (iterate 19 m 5))
    (small : Two F ⊎ Two G) where

    open From m 19 8 5 left right (from-base 12 k) public
    abstract
      vanishes : (x : fst F) (y : fst G) → product x y ≡ GroupStr.1g (snd (K 12))
      vanishes x y = TwelfthSection.At.killed k 1 (product x y) (period small)
        (factors x y (a _) (b _))
        where
        period : Two F ⊎ Two G → Period 2 (K 12) (product x y)
        period (inl p) = send {n = 2} (by-right y) x (p x)
        period (inr p) = cong (pos 2 ℤ[ K 12 ]·_) (agrees x y)
          ∙ send {n = 2} (by-left x) y (p y)

  private
    at : (s t d : ℕ) → t + s ≡ 12 → GroupEquiv (K s) (Stem.G s d)
    at s t d = read-at s t 12 k d
    abstract
      first : Two (K 1)
      first = transfer (invGroupEquiv (at 1 11 0 refl)) (Chart.period 1 _ (Low.first 0))
      second : Two (K 2)
      second = transfer (invGroupEquiv (at 2 10 0 refl)) (Chart.period 1 _ (Low.second-stem 0))
      fourth : Two (K 4)
      fourth = transfer (invGroupEquiv (at 4 8 0 refl)) (trivial {G = Stem.G 4 0} (Low.fourth-stem 0))
      fifth : Two (K 5)
      fifth = transfer (invGroupEquiv (at 5 7 0 refl)) (trivial {G = Stem.G 5 0} (Low.fifth-stem 0))
      sixth : Two (K 6)
      sixth = transfer (invGroupEquiv (at 6 6 0 refl)) (Chart.period 1 _ (Low.sixth-stem 0))
      ninth-at : Two (K 9)
      ninth-at = transfer (invGroupEquiv (at 9 3 0 refl)) ninth

  -- Both inputs and the output belong to the same section sphere≤ (k + 12).
  module one-eleven = Product 8 (at 1 11 11 refl) (at 11 1 1 refl)
    (L.stable 1 6) L.eleven (inl first)
  module two-ten = Product 9 (at 2 10 10 refl) (at 10 2 3 refl)
    (L.stable 2 5) L.ten-inner (inl second)
  module three-nine = Product 10 (at 3 9 9 refl) (at 9 3 5 refl)
    (L.stable 3 4) (L.stable 9 0) (inr ninth-at)
  module four-eight = Product 11 (at 4 8 8 refl) (at 8 4 7 refl)
    (L.stable 4 3) (L.stable 8 2) (inl fourth)
  module five-seven = Product 12 (at 5 7 7 refl) (at 7 5 9 refl)
    (L.stable 5 2) (L.stable 7 4) (inl fifth)
  module six-six = Product 13 (at 6 6 6 refl) (at 6 6 11 refl)
    (L.stable 6 1) (L.stable 6 6) (inl sixth)
  module seven-five = Product 14 (at 7 5 5 refl) (at 5 7 13 refl)
    (L.stable 7 0) (L.stable 5 8) (inr fifth)
  module eight-four = Product 15 (at 8 4 4 refl) (at 4 8 15 refl)
    L.eight (L.stable 4 10) (inr fourth)
  module nine-three = Product 16 (at 9 3 3 refl) (at 3 9 17 refl)
    L.nine (L.stable 3 12) (inl ninth-at)
  module ten-two = Product 17 (at 10 2 2 refl) (at 2 10 19 refl)
    L.ten (L.stable 2 14) (inr second)
  module eleven-one = Product 18 (at 11 1 1 refl) (at 1 11 21 refl)
    L.eleven (L.stable 1 16) (inr first)

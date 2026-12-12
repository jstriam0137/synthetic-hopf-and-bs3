{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module LineCalibration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; lUnit)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp∙; toSuspPointed; ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→; Ω→pres∙)
import CofiberLoopPower
import IteratedReading as I
open import HigherLoopTarget using (W; B)
open import HigherLoopSuspension using (raise; times)

source = S₊∙ 2
bottom = S₊∙ 8
top = S₊∙ 9
unit = fst (raise 7 source)

private
  R : (bottom →∙ Ω top) → source →∙ Ω B
  R = I.read {source} {top} 6

  up : {A D : Pointed₀} → (Susp∙ (typ A) →∙ D) → (A →∙ Ω D)
  up {A} f = Ω→ f ∘∙ toSuspPointed A

  abstract
    r-step : (k : ℕ) (A D : Pointed₀) (h : I.tower (suc k) A →∙ Ω D) →
      I.read {A} {D} (suc k) h ≡ up {A} (I.read {Susp∙ (typ A)} {D} k h)
    r-step k A D h = refl

    u-step : (k : ℕ) (A : Pointed₀) →
      up {A} (raise k (Susp∙ (typ A))) ≡ raise (suc k) A
    u-step k A = refl

    fix : (A : Pointed₀) → toSuspPointed A ≡ raise 1 A
    fix A = →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ x i → doubleCompPath-filler refl (fst (toSuspPointed A) x) refl i)

    align1 : I.read {S₊∙ 7} {top} 1 (toSuspPointed bottom) ≡ raise 2 (S₊∙ 7)
    align1 = r-step 0 (S₊∙ 7) top (toSuspPointed bottom)
      ∙ cong (up {S₊∙ 7} {(Ω^ 1) top}) (fix bottom) ∙ u-step 1 (S₊∙ 7)

    align2 : I.read {S₊∙ 6} {top} 2 (toSuspPointed bottom) ≡ raise 3 (S₊∙ 6)
    align2 = r-step 1 (S₊∙ 6) top (toSuspPointed bottom)
      ∙ cong (up {S₊∙ 6} {(Ω^ 2) top}) align1 ∙ u-step 2 (S₊∙ 6)

    align3 : I.read {S₊∙ 5} {top} 3 (toSuspPointed bottom) ≡ raise 4 (S₊∙ 5)
    align3 = r-step 2 (S₊∙ 5) top (toSuspPointed bottom)
      ∙ cong (up {S₊∙ 5} {(Ω^ 3) top}) align2 ∙ u-step 3 (S₊∙ 5)

    align4 : I.read {S₊∙ 4} {top} 4 (toSuspPointed bottom) ≡ raise 5 (S₊∙ 4)
    align4 = r-step 3 (S₊∙ 4) top (toSuspPointed bottom)
      ∙ cong (up {S₊∙ 4} {(Ω^ 4) top}) align3 ∙ u-step 4 (S₊∙ 4)

    align5 : I.read {S₊∙ 3} {top} 5 (toSuspPointed bottom) ≡ raise 6 (S₊∙ 3)
    align5 = r-step 4 (S₊∙ 3) top (toSuspPointed bottom)
      ∙ cong (up {S₊∙ 3} {(Ω^ 5) top}) align4 ∙ u-step 5 (S₊∙ 3)

    align6 : I.read {S₊∙ 2} {top} 6 (toSuspPointed bottom) ≡ raise 7 (S₊∙ 2)
    align6 = r-step 5 (S₊∙ 2) top (toSuspPointed bottom)
      ∙ cong (up {S₊∙ 2} {(Ω^ 6) top}) align5 ∙ u-step 6 (S₊∙ 2)

    initial : (x : S₊ 2) → fst (R (toSuspPointed bottom)) x ≡ unit x
    initial x = cong (λ h → fst h x) align6

    add-times : (m n : ℕ) (x : W) → times m x ∙ times n x ≡ times (m + n) x
    add-times zero n x = sym (lUnit _)
    add-times (suc m) n x = sym (assoc x _ _) ∙ cong (x ∙_) (add-times m n x)

abstract
  scale : (m n : ℕ) (x : W) → times m (times n x) ≡ times (m · n) x
  scale zero n x = refl
  scale (suc m) n x = cong (times n x ∙_) (scale m n x) ∙ add-times n (m · n) x

-- The adjoint of the restricted power has the correct normalization
-- through all six additional loop coordinates.
module On (projection : S₊∙ 15 →∙ bottom) where
  module P = CofiberLoopPower.On 14 bottom projection
  abstract
    power : (n : ℕ) (x : S₊ 2) → fst (R (P.power n)) x ≡ times n (unit x)
    power zero x = cong (λ h → fst h x) (I.read-zero 6 {source} {top})
    power (suc n) x =
      I.add 6 {source} {top} (toSuspPointed bottom) (P.power n) (P.power (suc n)) (λ _ → refl) x
      ∙ cong₂ _∙_ (initial x) (power n x)

  module Via (Z : Pointed₀) (i : bottom →∙ Z) where
    S = Susp∙ (typ Z)
    loops = (Ω^ 6) S
    marked = toSuspPointed Z ∘∙ i
    entry : S₊ 2 → typ (Ω loops)
    entry = fst (I.read {source} {S} 6 marked)

    module Extend (n : ℕ) (f : typ Z → typ (Ω top))
      (along : (x : S₊ 8) → f (fst i x) ≡ fst (P.power n) x) where
      private
        r : Z →∙ Ω top
        r = f , (sym (cong f (snd i)) ∙ along (pt bottom) ∙ snd (P.power n))
        adj = ΩSuspAdjointIso {A = Z} {B = top}
        g = Iso.fun adj r

        abstract
          restrict : Ω→ g ∘∙ marked ≡ P.power n
          restrict = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x →
            cong (λ t → fst t (fst i x)) (Iso.ret adj r) ∙ along x)

      project : loops →∙ B
      project = Ω^→ 6 g

      abstract
        value : (x : S₊ 2) → fst (Ω→ project) (entry x) ≡ times n (unit x)
        value x = cong (λ t → fst t x) (sym (I.natural 6 {source} g marked) ∙ cong R restrict)
          ∙ power n x

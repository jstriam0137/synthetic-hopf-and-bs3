{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenExponent where

private
  module OddPeriod where
    -- Record an annihilator up to a power of two. Keeping the
    -- exponent abstract avoids constructing very large numerals.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _^_; _·_; ·-identityˡ; ·-assoc)
    open import Cubical.Data.Int.Base using (pos)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import BinaryExponent using (commute)
    open import ThreeByThree using (send; Period)

    OddPart : (G : Group₀) → ℕ → fst G → Type₀
    OddPart G m x = T.∥ Σ[ k ∈ ℕ ] Period (2 ^ k) G (pos m ℤ[ G ]· x) ∥₁

    private
      abstract
        power : (a n : ℕ) → 2 ^ (a + n) ≡ (2 ^ a) · (2 ^ n)
        power zero n = sym (·-identityˡ _)
        power (suc a) n = cong (2 ·_) (power a n) ∙ ·-assoc 2 (2 ^ a) (2 ^ n)

        grow : (G : Group₀) (a n : ℕ) (x : fst G) → Period (2 ^ n) G (pos (2 ^ a) ℤ[ G ]· x) →
          Period (2 ^ (a + n)) G x
        grow G a n x p = cong (λ k → pos k ℤ[ G ]· x) (power a n)
          ∙ multiply G x (2 ^ a) (2 ^ n) ∙ commute G (2 ^ a) (2 ^ n) x ∙ p

    abstract
      start : (G : Group₀) (m : ℕ) (x : fst G) → Period m G x → OddPart G m x
      start G m x p = T.∣ zero , GroupStr.·IdR (snd G) _ ∙ p ∣₁

      remove : (G : Group₀) (m a d : ℕ) (x : fst G) →
        OddPart G m (pos ((2 ^ a) · d) ℤ[ G ]· x) → OddPart G (m · d) x
      remove G m a d x = T.map (λ { (n , p) → a + n , grow G a n _ (cong (pos (2 ^ n) ℤ[ G ]·_)
        (cong (pos (2 ^ a) ℤ[ G ]·_) (multiply G x m d)
          ∙ commute G (2 ^ a) m _ ∙ cong (pos m ℤ[ G ]·_) (sym (multiply G x (2 ^ a) d))) ∙ p) })

      along : {A B : Group₀} (f : GroupHom A B) (m : ℕ) (x : fst A) (y : fst B) →
        fst f x ≡ y → OddPart A m x → OddPart B m y
      along {B = B} f m x y t = T.map (λ { (k , p) → k , cong (pos (2 ^ k) ℤ[ B ]·_)
        (cong (pos m ℤ[ B ]·_) (sym t) ∙ sym (homPresℤ· f x (pos m))) ∙ send {n = 2 ^ k} f _ p })

-- The integral cubic estimate and the exponent on S³ leave
-- only a power of two after multiplying by 63.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.Third using (third-stem)
open import StemThree.TwoPrimaryReadout using (multiply)
open OddPeriod using (OddPart; start; remove; along)
open import ThreeByThree using (Period)
open import ElevenCubic using (A; D; R; bottom)
open import ElevenStability using (Stable; stabilize; onto)
import CubicBound
import FiveLow
import ElevenPrimary
import RimThree as L
import ThreeOnThree
import ElevenTwoPrimary as Two

private
  module P = ElevenPrimary.Strip L.D (π'-comm 12 {A = S₊∙ 3})

  abstract
    low : (u : fst L.D) → OddPart L.D 21 u
    low u = remove L.D 21 6 1 u (remove L.D 3 6 7 (pos 64 ℤ[ L.D ]· u)
      (start L.D 3 (fst P.clean u) (ThreeOnThree.period _ (P.strip u (FiveLow.bound u)))))

    stage : (v : fst R) → OddPart R 21 v
    stage v = remove R 21 4 1 v (T.rec T.squash₁
      (λ { (u , t) → along L.lift 21 u _ t (low u) }) (L.cover v))

    middle : (h : GroupHom A D) →
      ((x : fst A) → isInKer h x → isInIm bottom (pos 4 ℤ[ A ]· x)) →
      (x : fst A) → OddPart A 63 x
    middle h lifts x = remove A 21 3 3 x (remove A 21 2 1 (pos 24 ℤ[ A ]· x)
      (T.rec T.squash₁ (λ { (v , t) → along bottom 21 v _ t (stage v) })
        (lifts _ (homPresℤ· h x (pos 24) ∙ Chart.period 23 D (third-stem 8) (fst h x)))))

abstract
  at-five : (x : fst A) → OddPart A 63 x
  at-five x = T.rec T.squash₁ (λ { (h , p) → middle h p x }) CubicBound.upper

  odd : (y : fst Stable) → OddPart Stable 63 y
  odd y = T.rec T.squash₁ (λ { (x , t) → along stabilize 63 x y t (at-five x) }) (onto y)

  period : (y : fst Stable) → Period 504 Stable y
  period y = multiply Stable y 8 63 ∙ T.rec (S.squash₂ _ _)
    (λ { (k , r) → Two.Stable.reduce 0 k (pos 63 ℤ[ Stable ]· y) r }) (odd y)

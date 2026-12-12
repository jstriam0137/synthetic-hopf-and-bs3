{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveFour where

-- Tensor squaring acts by sixteen on the attaching sphere. Loop
-- squaring acts by two on the target. Their restrictions agree on
-- the projective line, so four times their difference vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; _·_; ·-comm)
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.ProjectiveExtension using (module CP; L; obs; power; basis; extend'; Extension)
open import StemSeven.ProjectiveThree using (Section; power-times; build)
import StemSeven.ProjectiveThree as Third
open import StemSeven.ProjectiveDifference using (agree)
open import StemSeven.ProjectiveDouble using (square)
open import StemSeven.ProjectiveAddition using (scale)

G = π'Gr 7 (S₊∙ 3)
OnLine : Type₀
OnLine = (x : CP.HP 1) → basis (square 1 x) ≡ power 2 (basis x)
OnSphere : Type₀
OnSphere = (f : CP.HP 3 → L) → obs 3 (f ∘ square 3) ≡ pos 16 ℤ[ G ]· obs 3 f

bottom : CP.HP 1 → CP.HP 4
bottom x = CP.inclusion 3 (Third.bottom x)

Result : Type₀
Result = Σ[ g ∈ (CP.HP 4 → L) ] ((z : CP.HP 1) → g (bottom z) ≡ power 56 (power 24 (basis z)))

private
  module H = GroupStr (snd G)

  annihilate : (x : fst G) →
    pos 4 ℤ[ G ]· (pos 16 ℤ[ G ]· x) ≡ pos 4 ℤ[ G ]· (pos 2 ℤ[ G ]· x) →
    pos 56 ℤ[ G ]· x ≡ H.1g
  annihilate x p = GroupTheory.·CancelR G (pos 8 ℤ[ G ]· x)
    (sym (distrℤ· G x (pos 56) (pos 8)) ∙ multiply G x 4 16
      ∙ p ∙ sym (multiply G x 4 2) ∙ sym (H.·IdL _))

  compare : OnLine → (n : ℕ) → (v : Section n) → (z : CP.HP 1) →
    fst v (square 3 (Third.bottom z)) ≡ power 2 (fst v (Third.bottom z))
  compare twice n (f , e) z = e (square 1 z)
    ∙ cong (power n) (twice z) ∙ power-times n 2 (basis z)
    ∙ cong (λ k → power k (basis z)) (·-comm n 2) ∙ sym (power-times 2 n (basis z))
    ∙ cong (power 2) (sym (e z))

abstract
  kills : EtaOnto → OnLine → OnSphere → (n : ℕ) → (v : Section n) →
    pos 56 ℤ[ G ]· obs 3 (fst v) ≡ 1π' 8
  kills eta twice degree n v = annihilate (obs 3 (fst v))
    (cong (pos 4 ℤ[ G ]·_) (sym (degree (fst v)))
      ∙ agree eta (fst v ∘ square 3) (power 2 ∘ fst v) (compare twice n v)
      ∙ cong (pos 4 ℤ[ G ]·_) (scale 3 2 (fst v)))

  construct : EtaOnto → OnLine → OnSphere → T.∥ Result ∥₁
  construct eta twice degree = T.rec T.squash₁ extend build
    where
    extend : Section 24 → T.∥ Result ∥₁
    extend v = T.map (λ { (g , p) → g , λ x →
      p (Third.bottom x) ∙ cong (power 56) (snd v x) })
      (extend' 3 56 (fst v) (kills eta twice degree 24 v))

{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryComparisonRows where

-- Move through a cofiber row, or across its rotation.
open import Cubical.Foundations.Prelude hiding (lower; lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv; iso)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (Susp; Susp^')
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import TernaryCohomology
open import TernaryCone using (module Along)
open import TernarySuspension using (module Shift)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (isContr-Hᵐ⁺ⁿ[Sⁿ,G])
open import Cubical.HITs.Pushout using (inr; cofib)
open import HopfInvariantOne.Geometry.CofiberRotation using (module Rotation)

abstract
  high : (n k : ℕ) → Quiet (S₊ (suc n)) (suc k + suc n)
  high n k A _ = isContr-Hᵐ⁺ⁿ[Sⁿ,G] A n k

  low : {X : Type₀} (n : ℕ) → isConnected (3 + n) X → Quiet X (suc n)
  low {X} n c A _ = S.∣ (λ _ → pt (EM∙ A (suc n))) ∣₂ , S.elim (λ _ → S.isSetPathImplicit) λ g →
    Tr.rec {n = 1} (S.squash₂ _ _) (λ e → cong S.∣_∣₂ (funExt λ x → e ∙ path g x))
      (fst (isConnectedPath 1 (isConnectedSubtr' n 2 (isConnectedEM (suc n))) _ _))
    where
    path : (g : X → EM A (suc n)) (x : X) → Tr.rec (hLevelEM A (suc n)) g (fst c) ≡ g x
    path g x = cong (Tr.rec (hLevelEM A (suc n)) g) (snd c Tr.∣ x ∣ₕ)

  through : {X Y : Type₀} (n : ℕ) (f : X → Y) → isConnectedFun (2 + n) f → Bij f n
  through n f c A a = isoToIsEquiv (S.setTruncIso (elim.isIsoPrecompose f
    (2 + n) (λ _ → EM A n , hLevelEM A n) c))

  via : (n : ℕ) {X Y : Type₀} → X ≃ Y → Quiet X n → Quiet Y n
  via n e v = subst (λ Z → Quiet Z n) (ua e) v

  place : (n : ℕ) {X Y : Type₀} → X ≃ Y → Line X n → Line Y n
  place n e v = subst (λ Z → Line Z n) (ua e) v

  carry : (n : ℕ) {X Y : Type₀} (f : X → Y) → Bij f n → Quiet X n → Quiet Y n
  carry n f b v A a = isOfHLevelRespectEquiv 0 (invEquiv (pull {n = n} {A} f , b A a)) (v A a)

module Step {X Y : Type₀} (f : X → Y) (x : X) (n : ℕ) where
  d = 2 + n
  module A = Along f d
  private module R = Rotation {A = X , x} {B = Y , f x} (f , refl)
  Z = cofib f
  q : Y → Z
  q = inr
  module B = Along q d
  e : cofib q ≃ Susp X
  e = fst R.rotation-equivalence

  abstract
    drop : Quiet X (suc n) → Quiet X d → Bij q d
    drop a b = B.bij (via d (invEquiv e) (Shift.forward X n a))
      (via (suc d) (invEquiv e) (Shift.forward X (suc n) b))

    quiet : Quiet Y d → Quiet X (suc n) → Quiet Z d
    quiet y h = B.reduce y (via d (invEquiv e) (Shift.forward X n h))

  module Above {W : Type₀} (u : Z ≃ W) where
    abstract
      down : Line W d → Quiet X (suc n) → Quiet X d → Line Y d
      down l p r = B.right (drop p r) (place d (invEquiv u) l)
      lower : Line Y d → Quiet X (suc n) → Quiet X d → Line W d
      lower l p r = place d u (B.left (drop p r) l)
      vanish : Quiet W d → Quiet X d → Quiet Y d
      vanish v p = A.reduce p (via d (invEquiv u) v)
      both : Quiet W d → Quiet W (suc d) → Line X d → Line Y d
      both h k l = A.left (A.bij (via d (invEquiv u) h) (via (suc d) (invEquiv u) k)) l
      right : Quiet W d → Quiet W (suc d) → Line Y d → Line X d
      right h k l = A.right (A.bij (via d (invEquiv u) h) (via (suc d) (invEquiv u) k)) l

abstract
  shifted : (r n : ℕ) (X : Type₀) → Quiet X (suc n) → Quiet (Susp^' r X) (suc (r + n))
  shifted zero n X h = h
  shifted (suc r) n X h = Shift.forward (Susp^' r X) (r + n) (shifted r n X h)

  lift : (r n : ℕ) (X : Type₀) → Line X (suc n) → Line (Susp^' r X) (suc (r + n))
  lift zero n X h = h
  lift (suc r) n X h = Shift.move (Susp^' r X) (r + n) (lift r n X h)

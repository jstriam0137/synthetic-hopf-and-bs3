{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CofiberLoopPower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed; Susp∙; north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣ⁻; botᵣIso; hom-botᵣ⁻)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)

-- A suspension multiple vanishes precisely when its pointwise loop power
-- extends across the unsuspended cofiber. Keep the specific map on the bottom.
module On (n : ℕ) (B : Pointed₀) (h : S₊∙ (suc n) →∙ B) where
  Y = Susp∙ (typ B)
  K = Ω Y
  G = π'Gr (suc n) Y
  f = suspMap n h
  σ = toSuspPointed B

  power : ℕ → B →∙ K
  power zero = const∙ B K
  power (suc k) .fst x = σ .fst x ∙ power k .fst x
  power (suc k) .snd = cong₂ _∙_ (σ .snd) (power k .snd) ∙ sym (rUnit refl)

  Extension : ℕ → Type₀
  Extension k = Σ[ r ∈ (P.cofib (h .fst) → typ K) ]
    ((b : typ B) → r (P.inr b) ≡ power k .fst b)

  Null : ℕ → Type₀
  Null k = pos k ℤ[ G ]· ST.∣ f ∣₂ ≡ 1π' (suc (suc n))

  private
    adj = botᵣ⁻ {A = B} (suc n)
    bot = Iso.fun (botᵣIso {A = B} (suc n))
    one : (a : S₊ (suc n)) → fst (adj f) a ≡ σ .fst (h .fst a)
    one a = cong (λ m → m .fst a) (Iso.ret (botᵣIso {A = B} (suc n)) (σ ∘∙ h))

    zero-loop : (a : S₊ (suc n)) → adj (const∙ _ Y) .fst a ≡ refl
    zero-loop a i = doubleCompPath-filler refl refl refl (~ i)

    read : (k : ℕ) (a : S₊ (suc n)) → adj (pinchMultiple k f) .fst a ≡ power k .fst (h .fst a)
    read zero = zero-loop
    read (suc k) a = cong (λ m → m .fst a) (hom-botᵣ⁻ {A = B} (suc n) f (pinchMultiple k f))
      ∙ cong₂ _∙_ (one a) (read k a)

  null→extension : (k : ℕ) → Null k → PT.∥ Extension k ∥₁
  null→extension k z = PT.map extend (Iso.fun ST.PathIdTrunc₀Iso
    (sym (pinchMultiple-class (suc n) k f) ∙ z))
    where
    extend : pinchMultiple k f ≡ const∙ _ Y → Extension k
    extend p = r , (λ _ → refl)
      where
      r : P.cofib (h .fst) → typ K
      r (P.inl _) = refl
      r (P.inr b) = power k .fst b
      r (P.push a i) = (sym (zero-loop a) ∙ cong (λ m → adj m .fst a) (sym p) ∙ read k a) i

  extension→null : (k : ℕ) → Extension k → Null k
  extension→null k (r , bottom) = pinchMultiple-class (suc n) k f ∙ cong ST.∣_∣₂
    (sym (Iso.sec (botᵣIso {A = B} (suc n)) _) ∙ cong bot
      (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ a →
        read k a ∙ sym (bottom _) ∙ cong r (sym (P.push a)) ∙ center ∙ sym (zero-loop a)))
      ∙ Iso.sec (botᵣIso {A = B} (suc n)) _)
    where
    a₀ = pt (S₊∙ (suc n))
    center : r (P.inl tt) ≡ refl
    center = cong r (P.push a₀) ∙ bottom (h .fst a₀) ∙ cong (power k .fst) (h .snd) ∙ power k .snd

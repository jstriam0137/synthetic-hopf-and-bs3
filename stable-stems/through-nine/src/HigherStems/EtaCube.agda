{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.EtaCube where

-- Use the common low product calculation η³ = 12ν. Suspend it in
-- the literal η family needed by the two higher bracket comparisons.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·)
open import SuspendedEtaChain using (η₄; η₅)
open import FiveSphereFactor using (five-four-square)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.TwoRims as Rims
import CayleyDicksonOrder as Order
import LowProducts
import HigherStems.HopfPrimary as Hopf

module Three = Hopf.Three

-- eta k is eta_(5+k), with exactly the representatives used in TwoRims.
eta : (k : ℕ) → S₊∙ (6 + k) →∙ S₊∙ (5 + k)
eta zero = η₅
eta (suc k) = suspMap (5 + k) (eta k)

cube : (k : ℕ) → S₊∙ (8 + k) →∙ S₊∙ (5 + k)
cube k = eta k ∘∙ (eta (suc k) ∘∙ eta (suc (suc k)))

private
  module Double (A : Group₀) where
    open GroupStr (snd A)
    Two : fst A → Type₀
    Two x = x · x ≡ 1g

  send : {A B : Group₀} (f : GroupHom A B) (x : fst A) →
    Double.Two A x → Double.Two B (fst f x)
  send f x p = sym (IsGroupHom.pres· (snd f) x x)
    ∙ cong (fst f) p ∙ IsGroupHom.pres1 (snd f)

  abstract
    eta-square : (k : ℕ) → Double.Two (π'Gr (5 + k) (S₊∙ (5 + k))) ST.∣ eta k ∣₂
    eta-square zero = send (suspMapπ'Hom {A = S₊∙ 4} 4) ST.∣ η₄ ∣₂
      (five-four-square ST.∣ η₄ ∣₂)
    eta-square (suc k) = send (suspMapπ'Hom {A = S₊∙ (5 + k)} (5 + k))
      ST.∣ eta k ∣₂ (eta-square k)

abstract
  -- Stay in this literal eta family, avoiding comparisons between two
  -- deeply iterated suspension constructions at large concrete indices.
  two-eta : (k : ℕ) → pos 2 ℤ[ π'Gr (5 + k) (S₊∙ (5 + k)) ]· ST.∣ eta k ∣₂
    ≡ GroupStr.1g (snd (π'Gr (5 + k) (S₊∙ (5 + k))))
  two-eta k = cong (ST.∣ eta k ∣₂ H.·_) (H.·IdR ST.∣ eta k ∣₂) ∙ eta-square k
    where module H = GroupStr (snd (π'Gr (5 + k) (S₊∙ (5 + k))))

  at-base : ST.∣ cube 0 ∣₂ ≡ pos 12 ℤ[ Three.G 0 ]· ST.∣ Hopf.ν 0 ∣₂
  at-base = LowProducts.η³≡12ν

suspended-cube : (k : ℕ) → Three.Representative k
suspended-cube = Three.suspend (cube 0)

abstract
  stable-twelve : (k : ℕ) → ST.∣ suspended-cube k ∣₂
    ≡ pos 12 ℤ[ Three.G k ]· ST.∣ Hopf.ν k ∣₂
  stable-twelve k = sym (Three.on-representative (cube 0) k)
    ∙ cong (fst (fst (Three.stabilize k))) at-base
    ∙ homPresℤ· (GroupEquiv→GroupHom (Three.stabilize k)) ST.∣ Hopf.ν 0 ∣₂ (pos 12)
    ∙ cong (pos 12 ℤ[ Three.G k ]·_) (Three.on-representative (Hopf.ν 0) k)

private
  abstract
    period : (k : ℕ) → pos 24 ℤ[ Three.G k ]· ST.∣ Hopf.ν k ∣₂
      ≡ GroupStr.1g (snd (Three.G k))
    period k = cong (pos 24 ℤ[ Three.G k ]·_)
        (sym (Three.on-representative (Hopf.ν 0) k))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom (Three.stabilize k)) ST.∣ Hopf.ν 0 ∣₂ (pos 24))
      ∙ cong (fst (fst (Three.stabilize k))) Order.period
      ∙ IsGroupHom.pres1 (snd (Three.stabilize k))

    four-to-twelve : (k : ℕ) → pos 4 ℤ[ Three.G k ]· ST.∣ Hopf.ν₂ k ∣₂
      ≡ pos 12 ℤ[ Three.G k ]· ST.∣ Hopf.ν k ∣₂
    four-to-twelve k = cong (pos 4 ℤ[ Three.G k ]·_) (Hopf.ν₂-class k)
      ∙ sym (multiply (Three.G k) ST.∣ Hopf.ν k ∣₂ 4 9)
      ∙ distrℤ· (Three.G k) ST.∣ Hopf.ν k ∣₂ (pos 24) (pos 12)
      ∙ cong (V._· (pos 12 ℤ[ Three.G k ]· ST.∣ Hopf.ν k ∣₂)) (period k)
      ∙ V.·IdL _
      where module V = GroupStr (snd (Three.G k))

abstract
  stable-four : (k : ℕ) → ST.∣ suspended-cube k ∣₂
    ≡ pos 4 ℤ[ Three.G k ]· ST.∣ Hopf.ν₂ k ∣₂
  stable-four k = stable-twelve k ∙ sym (four-to-twelve k)

private
  -- This indexing makes the literal composition comparison transparent.
  -- At a numeral it agrees definitionally with Three.suspend.
  raise : (S₊∙ 8 →∙ S₊∙ 5) → (k : ℕ) → S₊∙ (8 + k) →∙ S₊∙ (5 + k)
  raise f zero = f
  raise f (suc k) = suspMap (7 + k) (raise f k)

  abstract
    cube-step : (k : ℕ) → suspMap (7 + k) (cube k) ≡ cube (suc k)
    cube-step k = suspend-composite-at (5 + k) (7 + k)
      (eta k) (eta (suc k) ∘∙ eta (suc (suc k)))
      ∙ cong (eta (suc k) ∘∙_)
        (suspend-composite-at (6 + k) (7 + k) (eta (suc k)) (eta (suc (suc k))))

    raise-cube : (k : ℕ) → raise (cube 0) k ≡ cube k
    raise-cube zero = refl
    raise-cube (suc k) = cong (suspMap (7 + k)) (raise-cube k) ∙ cube-step k

abstract
  -- The left side is literally eta_13 ∘ (eta_14 ∘ eta_15).
  at-eight : ST.∣ cube 8 ∣₂ ≡ pos 4 ℤ[ Three.G 8 ]· ST.∣ Hopf.ν₂ 8 ∣₂
  at-eight = cong ST.∣_∣₂ (sym (raise-cube 8)) ∙ stable-four 8

  -- The right map of the eleventh-stem bracket is a literal suspension
  -- of nu_2 at stage 14.  Keep that representative in this comparison.
  at-fifteen-suspended : ST.∣ cube 15 ∣₂ ≡ pos 4 ℤ[ Three.G 15 ]·
    ST.∣ suspMap 21 (Hopf.ν₂ 14) ∣₂
  at-fifteen-suspended = cong ST.∣_∣₂ (sym (raise-cube 15))
    ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 19} 21)) (stable-four 14)
    ∙ homPresℤ· (suspMapπ'Hom {A = S₊∙ 19} 21) ST.∣ Hopf.ν₂ 14 ∣₂ (pos 4)

  nonzero-suspended : (k : ℕ) → ¬ (ST.∣ suspended-cube k ∣₂
    ≡ GroupStr.1g (snd (Three.G k)))
  nonzero-suspended k null = Rims.eta-cube
    (sym (retEq (fst (Three.stabilize k)) ST.∣ cube 0 ∣₂)
      ∙ cong (invEq (fst (Three.stabilize k)))
        (Three.on-representative (cube 0) k ∙ null
          ∙ sym (IsGroupHom.pres1 (snd (Three.stabilize k))))
      ∙ retEq (fst (Three.stabilize k)) (GroupStr.1g (snd (Three.G 0))))

  -- The collapse of the companion's Moore-space eta-square lift lands here.
  nonzero-at-sixteen : ¬ (ST.∣ cube 16 ∣₂ ≡ GroupStr.1g (snd (Three.G 16)))
  nonzero-at-sixteen null = nonzero-suspended 16
    (cong ST.∣_∣₂ (raise-cube 16) ∙ null)

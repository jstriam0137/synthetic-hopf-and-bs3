{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DoubleTransport where

-- A doubled composite can be transported through any number of
-- ordinary suspensions, even outside the Freudenthal range.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.DegreeTwoSquareDetection using (doubling)
open import SuspendedClasses using (S; up∙; normalize)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open IsGroupHom

abstract
  twice : (n : ℕ) {B : Pointed₀} (w : S₊∙ (suc n) →∙ B) →
    ∣ w ∘∙ doubling n ∣₂ ≡ pos 2 ℤ[ π'Gr n B ]· ∣ w ∣₂
  twice n {B} w = pres· (snd (π'∘∙Hom n w)) ∣ idfun∙ (S₊∙ (suc n)) ∣₂ ∣ idfun∙ (S₊∙ (suc n)) ∣₂
    ∙ cong₂ (GroupStr._·_ (snd (π'Gr n B))) unit
      (unit ∙ sym (GroupStr.·IdR (snd (π'Gr n B)) ∣ w ∣₂))
    where
    unit : ∣ w ∘∙ idfun∙ (S₊∙ (suc n)) ∣₂ ≡ ∣ w ∣₂
    unit = cong ∣_∣₂ (∘∙-idˡ w)

module At (n : ℕ) {B : Pointed₀} (u v : S₊∙ (suc n) →∙ B)
  (eq : ∣ u ∣₂ ≡ pos 2 ℤ[ π'Gr n B ]· ∣ v ∣₂) where
  private
    G : ℕ → Group₀
    G = λ k → π'Gr (k + n) (S k B)
    rep : (k : ℕ) (f : S₊∙ (suc n) →∙ B) → S₊∙ (suc (k + n)) →∙ S k B
    rep zero f = f
    rep (suc k) f = up∙ 1 (rep k f)

    abstract
      preserves : (k : ℕ) → ∣ rep k u ∣₂ ≡ pos 2 ℤ[ G k ]· ∣ rep k v ∣₂
      preserves zero = eq
      preserves (suc k) = cong ∣_∣₂ (normalize (k + n) (rep k u))
        ∙ cong (fst φ) (preserves k)
        ∙ homPresℤ· φ ∣ rep k v ∣₂ (pos 2)
        ∙ cong (pos 2 ℤ[ G (suc k) ]·_) (cong ∣_∣₂ (sym (normalize (k + n) (rep k v))))
        where
        φ : GroupHom (G k) (G (suc k))
        φ = suspMapπ'Hom {A = S k B} (k + n)

  abstract
    post : (k : ℕ) {C : Pointed₀} (z : S k B →∙ C) →
      ∣ z ∘∙ rep k u ∣₂ ≡ ∣ (z ∘∙ rep k v) ∘∙ doubling (k + n) ∣₂
    post k {C} z = cong (fst φ) (preserves k)
      ∙ homPresℤ· φ ∣ rep k v ∣₂ (pos 2) ∙ sym (twice (k + n) (z ∘∙ rep k v))
      where
      φ : GroupHom (G k) (π'Gr (k + n) C)
      φ = π'∘∙Hom (k + n) z

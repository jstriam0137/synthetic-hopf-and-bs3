{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelEMMonomialValues where

-- Evaluate a commutative monomial of tagged mod-two cohomology classes.
-- The degree transport of graded commutativity is part of the equality.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_; 1ₕ-⌣; ⌣-1ₕDep; assoc⌣Dep; comm⌣ℤ/2)
import Cubical.HITs.FreeComMonoids.Base as FCM
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Serre.BorelFiberTaggedCup as Cup
import HopfInvariantOne.Serre.BorelCupWordValues as Values
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)

module At (X : Type₀) where
  module P = Cup.Classes X using (Class; one; mul)
  H : ℕ → Type₀
  H n = coHom n ℤ/2 X
  tag : (n : ℕ) → H n → P.Class
  tag n x = n , x
  raw : P.Class → P.Class → P.Class
  raw (n , x) (m , y) = tag (n PlusBis.+' m) (_⌣_ {G'' = ℤ/2Ring} {A = X} {n} {m} x y)
  convert : ∀ x y → raw x y ≡ P.mul x y
  convert (n , x) (m , y) = ΣPathP (PlusBis.+'≡+ n m , subst-filler H (PlusBis.+'≡+ n m) (_⌣_ {G'' = ℤ/2Ring} {A = X} {n} {m} x y))
  comm : ∀ x y → raw x y ≡ raw y x
  comm (n , x) (m , y) = cong (tag (n PlusBis.+' m)) (comm⌣ℤ/2 n m x y)
    ∙ sym (ΣPathP (PlusBis.+'-comm m n , subst-filler H (PlusBis.+'-comm m n) (_⌣_ {G'' = ℤ/2Ring} {A = X} {m} {n} y x)))
  idr : ∀ x → raw x P.one ≡ x
  idr (n , x) = ΣPathP (sym (PlusBis.+'-comm 0 n) , ⌣-1ₕDep {G'' = ℤ/2Ring} {A = X} n x)
  idl : ∀ x → raw P.one x ≡ x
  idl (n , x) = cong (tag n) (1ₕ-⌣ {G'' = ℤ/2Ring} {A = X} n x)
  assoc : ∀ x y z → raw x (raw y z) ≡ raw (raw x y) z
  assoc (n , x) (m , y) (d , z) = sym (ΣPathP (sym (PlusBis.+'-assoc n m d) , assoc⌣Dep {G'' = ℤ/2Ring} {A = X} n m d x y z))
  evaluate : {V : Type₀} → (V → P.Class) → FCM.FreeComMonoid V → P.Class
  evaluate v = FCM.Rec.f (isSetΣ isSetℕ (λ _ → ST.squash₂)) v P.one raw comm idr idl assoc
  power : ℕ → P.Class → P.Class
  power zero u = P.one
  power (suc n) u = raw u (power n u)
  add-power : ∀ a b u → raw (power a u) (power b u) ≡ power (a + b) u
  add-power zero b u = idl (power b u)
  add-power (suc a) b u = sym (assoc u (power a u) (power b u)) ∙ cong (raw u) (add-power a b u)
  iterated-square : ℕ → P.Class → P.Class
  iterated-square zero x = x
  iterated-square (suc n) x = raw (iterated-square n x) (iterated-square n x)
  binary : ∀ s x → iterated-square s x ≡ power (twoPower s) x
  binary zero x = sym (idr x)
  binary (suc s) x = cong₂ raw (binary s x) (binary s x) ∙ add-power (twoPower s) (twoPower s) x

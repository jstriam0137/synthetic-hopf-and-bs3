{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RimRunMod where

-- Restriction to the critical skeleton and the last attaching sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ; isOfHLevelPath')
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; 0ₕ)
import SyntheticGeometry.Cellular.HomotopyDimension as D
open import StemSeven.PairCollapse using (inc; collapse)

H : ℕ → Type₀ → Type₀
H n = coHom n ℤ/2

private
  point : (n : ℕ) → D.Dimension ℓ-zero n Unit
  point 0 = D.unit
  point (suc n) = D.weaken (point n)

  module Cone (n : ℕ) {X : Type₀} (a : S₊ n → X)
    (f : P.cofib a → EM ℤ/2 (suc n)) (h : (x : X) → f (P.inr x) ≡ 0ₖ (suc n)) where
    g : Susp (S₊ n) → EM ℤ/2 (suc n)
    g north = f (P.inl tt)
    g south = 0ₖ (suc n)
    g (merid x i) = (cong f (P.push x) ∙ h (a x)) i
    agree : (x : P.cofib a) → f x ≡ g (collapse x)
    agree (P.inl _) = refl
    agree (P.inr x) = h x
    agree (P.push x i) j = compPath-filler (cong f (P.push x)) (h (a x)) j i

abstract
  attach : (n : ℕ) {X : Type₀} (a : S₊ n → X) →
    D.Dimension ℓ-zero n X → D.Dimension ℓ-zero (suc n) (P.cofib a)
  attach n a d = D.pushout n (λ _ → tt) a (D.sphere n) (point (suc n)) (D.weaken d)

  conn : (n : ℕ) {X : Type₀} (a : S₊ n → X) → isConnectedFun (suc n) (inc a)
  conn n a = inrConnected (suc n) (λ _ → tt) a (isConnected→isConnectedFun _ (sphereConnected n))

  via : (n : ℕ) {X : Type₀} (a : S₊ n → X) → D.Dimension ℓ-zero n X →
    (x : H (suc n) (P.cofib a)) → T.∥ Σ[ g ∈ H (suc n) (Susp (S₊ n)) ]
      x ≡ coHomFun (suc n) collapse g ∥₁
  via n a d = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
    T.map (λ h → ST.∣ Cone.g n a f h ∣₂ , cong ST.∣_∣₂ (funExt (Cone.agree n a f h)))
      (d (λ x → f (P.inr x) ≡ 0ₖ (suc n))
        (λ x → isConnectedPath (suc n) (isConnectedEM {G' = ℤ/2} (suc n)) _ _))

  faithful : (n : ℕ) {A B : Type₀} (i : A → B) → isConnectedFun (suc n) i →
    (x y : H n B) → coHomFun n i x ≡ coHomFun n i y → x ≡ y
  faithful n i c = ST.elim2 (λ _ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
    λ f g p → Iso.inv ST.PathIdTrunc₀Iso (T.map (λ q →
      funExt (Iso.inv (elim.isIsoPrecompose i (suc n)
        (λ z → (f z ≡ g z) , isOfHLevelPath' (suc n) (hLevelEM ℤ/2 n) _ _) c)
        (funExt⁻ q))) (Iso.fun ST.PathIdTrunc₀Iso p))

  onto : (n : ℕ) {A B : Type₀} (i : A → B) → isConnectedFun (suc (suc n)) i →
    (x : H n A) → Σ[ y ∈ H n B ] coHomFun n i y ≡ x
  onto n i c x = let e = ST.setTruncIso (elim.isIsoPrecompose i (suc (suc n))
                       (λ _ → EM ℤ/2 n , hLevelEM ℤ/2 n) c)
    in Iso.inv e x , Iso.sec e x


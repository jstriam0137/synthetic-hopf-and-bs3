{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesModThreeCross where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as PT
import StemSeven.JamesModThree as Mod

private
  module JamesModThreeKernel where
    -- Exactness at integral cohomology on arbitrary spaces of dimension
    -- at most twelve, with no choice principle for the fibres.
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Data.Unit using (Unit; tt)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
    open import Cubical.ZCohomology.GroupStructure using (0ₖ; rUnitₖ)
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open Mod.Twelve
    open import StemSeven.JamesDimension using (Dimension)

    private
      term : K → Unit
      term _ = tt
      module BM = BlakersMassey□ term three 12 11
        (isConnected→isConnectedFun 13 (isConnectedKn 11)) tripling
      gap = BM.toPullback
      high : isConnectedFun 13 gap
      high = isConnectedFunSubtr 13 10 gap BM.isConnected-toPullback
      point : C
      point = P.inl tt
      inj : K → C
      inj = P.inr
      τ : C → Z
      τ = Tr.∣_∣ₕ
      unit-connected : isConnectedFun 14 τ
      unit-connected = elim.isConnectedPrecompose τ 14
        (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , (λ s → refl))

      zero = 0ₖ 12
      start : τ point ≡ ρ zero
      start = cong τ (P.push zero) ∙ cong ρ (rUnitₖ 12 _ ∙ rUnitₖ 12 _)

    module On (A : Type₀) (dim : Dimension 12 A) (f : A → K) where
      private
        direct : ((a : A) → point ≡ inj (f a)) → PT.∥ Σ[ g ∈ (A → K) ] ((a : A) → three (g a) ≡ f a) ∥₁
        direct p = PT.map (λ s → (λ a → fst (s a)) , (λ a → cong (λ v → snd (fst v)) (snd (s a))))
          (dim (λ a → fiber gap ((tt , f a) , p a)) (λ a → high _))

      divisible : ((a : A) → ρ (f a) ≡ ρ zero) → PT.∥ Σ[ g ∈ (A → K) ] ((a : A) → three (g a) ≡ f a) ∥₁
      divisible p = PT.rec PT.squash₁ (λ s → direct (λ a → fst (s a)))
        (dim (λ a → fiber (cong {x = point} {y = inj (f a)} τ) (start ∙ sym (p a)))
          (λ a → isConnectedCong 13 τ unit-connected {a₀ = point} {a₁ = inj (f a)} _))

-- An integral functional sending the cross to 1 rules out a lift of
-- twice that class along multiplication by 3.
open import Cubical.Data.Int using (ℤ; pos; _+_; _·_; abs; abs·)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz; injSuc)
import Cubical.Data.Nat as N
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import StemSeven.JamesDimension using (Dimension; section-connectivity; dim-sphere)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemSeven.JamesPairing as P
import StemSeven.JamesProductUnit as Product
open import StemSeven.JamesAdemCube using (Detects; double)

open Mod.Twelve

private
  A = S₊ 4 × S₊ 8
  dim : Dimension 12 A
  dim F conn = PT.map (λ h p → h (fst p) (snd p))
    (dim-sphere (λ x → (y : S₊ 8) → F (x , y)) (λ x → section-connectivity 8
      (Dim.sphere 8) 5 (λ y → F (x , y)) (λ y → conn (x , y))))

  small : (n : ℕ) → n N.· 3 ≡ 2 → ⊥
  small zero p = snotz (sym p)
  small (suc n) p = snotz (injSuc (injSuc p))
  impossible : (z : ℤ) → z + (z + z) ≡ pos 2 → ⊥
  impossible z p = small (abs z) (N.·-comm (abs z) 3 ∙ sym (abs· (pos 3) z) ∙ cong abs p)

  eval = fst Product.read-cross
  split : (x y : coHom 12 A) → eval (x +ₕ y) ≡ eval x + eval y
  split = IsGroupHom.pres· (snd Product.read-cross)
  cross = ST.∣ Product.cross ∣₂
  target : eval (cross +ₕ cross) ≡ pos 2
  target = split cross cross ∙ cong₂ _+_ Product.read-cross-unit Product.read-cross-unit
  bad : (g : A → K) → ((w : A) → three (g w) ≡ double (P.cross w)) → ⊥
  bad g e = impossible (eval a) (sym step ∙ cong eval (cong ST.∣_∣₂ (funExt e)) ∙ target)
    where
    a = ST.∣ g ∣₂
    step : eval (a +ₕ (a +ₕ a)) ≡ eval a + (eval a + eval a)
    step = split a (a +ₕ a) ∙ cong (eval a +_) (split a a)

abstract
  detects : Detects ρ
  detects p = PT.rec isProp⊥ (λ { (g , e) → bad g e })
    (JamesModThreeKernel.On.divisible A dim (λ w → double (P.cross w)) p)

{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FiveKernel where

-- Exactness of the looped coefficient map in dimension sixteen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.Algebra.Group.Base using (GroupStr)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import StemSeven.FiveReduction
open import StemSeven.FiveSuspension using (module On; Div)
open import StemSeven.HopfLoopPower using (Coefficients; module Action)

private
  term : K → Unit
  term _ = tt
  module BM = BlakersMassey□ term five 17 16
    (isConnected→isConnectedFun 18 (isConnectedKn 16)) high
  gap = BM.toPullback
  connected-gap : isConnectedFun 18 gap
  connected-gap = isConnectedFunSubtr 18 15 gap BM.isConnected-toPullback
  point : C
  point = P.inl tt
  inj : K → C
  inj = P.inr
  τ : C → Z
  τ = Tr.∣_∣ₕ
  unit-connected : isConnectedFun 19 τ
  unit-connected = elim.isConnectedPrecompose τ 19
    (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , (λ s → refl))
  seam : (x : K) → τ point ≡ ρ (five x)
  seam x i = Tr.∣ P.push x i ∣ₕ

  abstract
    exact₁₇ : (A : Type₀) → Dim.Dimension ℓ-zero 17 A → (f : A → K) →
      ((a : A) → ρ (f a) ≡ pt T) → Div 17 ST.∣ f ∣₂
    exact₁₇ A dim f p = PT.rec PT.squash₁ (λ s → direct (λ a → fst (s a)))
      (dim (λ a → fiber (cong {x = point} {y = inj (f a)} τ) (seam (0ₖ 17) ∙ sym (p a)))
        (λ a → isConnectedCong 18 τ unit-connected {a₀ = point} {a₁ = inj (f a)} _))
      where
      direct : ((a : A) → point ≡ inj (f a)) → Div 17 ST.∣ f ∣₂
      direct r = PT.map (λ s → ST.∣ (λ a → fst (s a)) ∣₂ ,
        cong ST.∣_∣₂ (funExt (λ a → cong (λ v → snd (fst v)) (snd (s a)))))
        (dim (λ a → fiber gap ((tt , f a) , r a)) (λ a → connected-gap _))

mod-five = Action.operation 16 T reduce add

module For (A : Type₀) where
  B = Coefficients T A
  module H = GroupStr (snd B)
  red = fst (mod-five A)
  abstract
    kills : (x : coHom 16 A) → red (x +ₕ (x +ₕ (x +ₕ (x +ₕ x)))) ≡ H.1g
    kills = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ f → cong ST.∣_∣₂ (λ j i a → kill (f a) j i))

  module With (d : Dim.Dimension ℓ-zero 16 A) where
    private
      abstract
        exact₁₆ : (f : A → coHomK 16) → ((x : A) → reduce (f x) ≡ refl) → Div 16 ST.∣ f ∣₂
        exact₁₆ f p = On.down 15 A f (exact₁₇ (Susp A) (Dim.suspension 16 d)
          (On.up 15 A f) vanish)
          where
          vanish : (x : Susp A) → ρ (On.up 15 A f x) ≡ pt T
          vanish north = refl
          vanish south = refl
          vanish (merid a i) j = p a j i
    abstract
      exact : (x : coHom 16 A) → red x ≡ H.1g → Div 16 x
      exact = ST.elim (λ _ → isProp→isSet
        (Cubical.Foundations.HLevels.isPropΠ (λ _ → PT.squash₁)))
        (λ f z → PT.rec PT.squash₁ (λ q → exact₁₆ f (λ a j i → q j i a))
          (Iso.fun ST.PathIdTrunc₀Iso z))

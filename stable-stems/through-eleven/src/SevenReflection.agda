{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenReflection where

-- In degree twelve, free nullhomotopies lift first through the
-- principal circle bundle and then through its thirteen-skeleton.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (pt)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels using (isOfHLevelPlus; isOfHLevelPath')
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected; sphereElim)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.MooreJamesCell using (R; b)
open import CellObstruction using (Null)
open import SevenIncidence using (Long)

private
  S = S₊ 12
  F : L → Type₀
  F y = pt BT ≡ b y

  abstract
    fibre : (y : L) (u : S → F y) → (s : S) → u s ≡ u (ptSn 12)
    fibre y u = sphereElim 11 {A = λ s → u s ≡ u (ptSn 12)}
      (λ _ → isOfHLevelPlus 10 (isOfHLevelPath' 2 (isOfHLevelPath' 3
        (hLevelEM ℤAbGroup 2) _ _) _ _)) refl

    circle : (y : L) (g : S → L) → (λ _ → y) ≡ g → (u : (s : S) → F (g s)) →
      (s : S) → Path R (g s , u s) (g (ptSn 12) , u (ptSn 12))
    circle y g = J (λ h _ → (u : (s : S) → F (h s)) →
      (s : S) → Path R (h s , u s) (h (ptSn 12) , u (ptSn 12)))
      (λ u s → cong (y ,_) (fibre y u s))

module On (t : Long) where
  open Long t
  X₁₃ = P.cofib a₁₂
  to-R : X₁₃ → R
  to-R x = read (P.inr (P.inr x))
  project : X₁₃ → L
  project = fst ∘ to-R

  abstract
    covers : isConnectedFun 14 to-R
    covers = isConnectedComp (read ∘ P.inr) P.inr 14
      (isConnectedFunSubtr 14 1 _ (isConnectedComp read P.inr 15
        (isConnectedFunSubtr 15 1 read connected)
        (inrConnected 15 (λ _ → tt) a₁₄ (isConnected→isConnectedFun 15 (sphereConnected 14)))))
      (inrConnected 14 (λ _ → tt) a₁₃ (isConnected→isConnectedFun 14 (sphereConnected 13)))

    at-point : (g : S → X₁₃) (y : L) → ((s : S) → project (g s) ≡ y) →
      T.∥ ((s : S) → g s ≡ g (ptSn 12)) ∥₁
    at-point g y p = T.map (λ lift → λ s → fst (lift s))
      (Dim.sphere 12 (λ s → fiber (cong to-R) (h s)) λ s → isConnectedCong 13 to-R covers (h s))
      where
      h : (s : S) → to-R (g s) ≡ to-R (g (ptSn 12))
      h = circle y (project ∘ g) (sym (funExt p)) (snd ∘ to-R ∘ g)

    reflect : (g : S → X₁₃) → Null (project ∘ g) → Null g
    reflect g = T.rec T.squash₁ λ { (y , p) → T.map
      (λ h → g (ptSn 12) , funExt h) (at-point g y (funExt⁻ p)) }

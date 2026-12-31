{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbePlusIntoWide where

-- Pull the compatible lift back to the measuring space via the new integral coordinate.

open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import SuspendedProjectiveClass using (K)

private module SuccessiveFibreLift where
  -- A lift through two homotopy fibres, keeping the projection to
  -- the original base fixed. The second lift only needs a nullhomotopy
  -- on the source, without making any choice on the first fibre.
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousProd; →∙Homogeneous≡)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  import Cubical.HITs.SetTruncation as ST
  open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)

  module Rows (a b : ℕ) {G S : Pointed₀} (x : G →∙ K a) (y : G →∙ K b) (p : S →∙ G) where
    z : G →∙ Product∙ (K a) (K b)
    z = (λ g → fst x g , fst y g) , (λ i → snd x i , snd y i)

    abstract
      combine : ST.∣ x ∘∙ p ∣₂ ≡ 0ₕ∙ a → ST.∣ y ∘∙ p ∣₂ ≡ 0ₕ∙ b → T.∥ z ∘∙ p ≡ const∙ _ _ ∥₁
      combine m n = T.map2 join (Iso.fun ST.PathIdTrunc₀Iso m) (Iso.fun ST.PathIdTrunc₀Iso n)
        where
        join : x ∘∙ p ≡ const∙ _ _ → y ∘∙ p ≡ const∙ _ _ → z ∘∙ p ≡ const∙ _ _
        join q r = →∙Homogeneous≡
          (isHomogeneousProd (isHomogeneousEM {G = ℤ/2} a) (isHomogeneousEM {G = ℤ/2} b))
          (funExt λ u i → fst (q i) u , fst (r i) u)

  module Along {G Y Z R S : Pointed₀} (f : G →∙ Y) (p : Z →∙ G) (d : S →∙ fiber∙ (f ∘∙ p))
    (z : G →∙ R) where
    π : fiber∙ f →∙ G
    π = fst , refl
    j = idfun∙ G ∘∙ π
    a = z ∘∙ j
    q : fiber∙ a →∙ fiber∙ f
    q = fst , refl
    i : fiber∙ (f ∘∙ p) →∙ Z
    i = fst , refl
    h = (p ∘∙ i) ∘∙ d

    private
      zero : f ∘∙ h ≡ const∙ _ _
      zero = constantPointed≡ (f ∘∙ h) (funExt λ s → snd (fst d s))
      s = PointedLift.pointed-lift f h zero
      square : j ∘∙ s ≡ h
      square = cong (_∘∙ s) (∘∙-idˡ π) ∙ PointedLift.lift-square f h zero

    abstract
      lift-along : T.∥ z ∘∙ h ≡ const∙ _ _ ∥₁ →
        T.∥ Σ[ u ∈ (S →∙ fiber∙ a) ] (j ∘∙ q) ∘∙ u ≡ h ∥₁
      lift-along = T.map go
        where
        go : z ∘∙ h ≡ const∙ _ _ → Σ[ u ∈ (S →∙ fiber∙ a) ] (j ∘∙ q) ∘∙ u ≡ h
        go n = m , ∘∙-assoc j q m ∙ cong (j ∘∙_) (PointedLift.lift-square a s e) ∙ square
          where
          e : a ∘∙ s ≡ const∙ _ _
          e = ∘∙-assoc z j s ∙ cong (z ∘∙_) square ∙ n
          m : S →∙ fiber∙ a
          m = PointedLift.pointed-lift a s e

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Nat using (zero)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H)
open IsGroupHom

open import TowerProbeEquations using (module I; module C)
open import TowerProbe using (G; v)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
import ProbeWideKernel
import ProbeAdem

open import Cubical.Foundations.Isomorphism using (Iso)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
import ProbeWideEquations as Wide
import ProbePlus
import TowerProbeFibres
module L = SuccessiveFibreLift
import ProbeFifthShift
import ProbeRestriction
import ProbeIntegralOnFibre

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open ProbePlus.On c e

  private module F = ProbeFifthShift.On c e using (matches)
  module R = ProbeRestriction.On c e
  private module W = Wide.On c e using (U; to-G)
  private module H₀ = ProbeWideKernel.On c e using (f)
  module B = AbGroupStr (snd (H U 64))

  private
    abstract
      closed : SqRed⁺ 63 1 (coHomFun∙ 63 d ∣ Q ∣₂) ≡ 0ₕ∙ 64
      closed = cong (SqRed⁺ 63 1) (sym Q⁺reads)
        ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64) refl)
        ∙ cong (coHomFun∙ 64 Q⁺lift) (ProbePlus.Top.gap (Sq⁺∙ 63 1 ∘∙ ProbePlus.Top.s))
        ∙ pres1 (snd (coHomHom∙ 64 Q⁺lift))

      fourth₀ : R.pull 64 (SqRed⁺ 60 4 C.augmented) ≡ SqRed⁺ 63 1 ∣ Q ∣₂
      fourth₀ = cong (R.pull 64) (pres· (snd (SqRed⁺Hom {A = G} 60 4))
        (SqRed⁺ 59 1 (SqRed⁺ 51 8 ∣ v ∣₂)) C.m
        ∙ cong (λ z → AbGroupStr._+_ (snd (H G 64)) (SqRed⁺ 60 4 z) (SqRed⁺ 60 4 C.m))
          (ProbeAdem.Sixth.ninth G ∣ v ∣₂))
        ∙ pres· (snd (coHomHom∙ {G = ℤ/2} 64 to-G)) (SqRed⁺ 60 4 ProbeFifthShift.ninth)
          (SqRed⁺ 60 4 C.m)
        ∙ cong₂ B._+_ (SqRed⁺-natural 60 4 to-G ProbeFifthShift.ninth) R.fourth
        ∙ B.+IdR _ ∙ sym (F.matches true)

      fourth : ∣ (Sq⁺∙ 60 4 ∘∙ Wide.aux) ∘∙ project ∣₂ ≡ 0ₕ∙ 64
      fourth = cong (λ z → coHomFun∙ 64 project (SqRed⁺ 60 4 z)) Wide.aux-class
        ∙ sym (Functor.compose ℤ/2 64 d to-G (SqRed⁺ 60 4 C.augmented))
        ∙ cong (coHomFun∙ 64 d) fourth₀ ∙ SqRed⁺-natural 63 1 d ∣ Q ∣₂ ∙ closed

      seventh : ∣ Wide.equation ∘∙ project ∣₂ ≡ 0ₕ∙ 63
      seventh = cong (coHomFun∙ 63 project) Wide.equation-class
        ∙ sym (Functor.compose ℤ/2 63 d to-G C.seventh)
        ∙ cong (coHomFun∙ 63 d) (ProbeIntegralOnFibre.On.zero-seventh c e)
        ∙ pres1 (snd (coHomHom∙ 63 d))

  abstract
    exists : T.∥ Σ[ s ∈ (U⁺ →∙ W.U) ] W.to-G ∘∙ s ≡ project ∥₁
    exists = L.Along.lift-along H₀.f TowerProbeFibres.p d Wide.extra
      (L.Rows.combine 63 64 Wide.equation (Sq⁺∙ 60 4 ∘∙ Wide.aux) project seventh fourth)

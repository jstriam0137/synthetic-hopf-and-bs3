{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeSecondaryClass where

-- The only extra degree-53 class on the comparison fibre is a pullback
-- from a universal two-coordinate problem. Its fifth square after the
-- Bockstein descends to the base by the relation Sq⁵ Sq¹ Sq² Sq¹ = 0.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom; Sq⁺∙)
import FibreBoundaryNaturality as Natural

private module FibreSecondaryBoundary where
  -- If a transgression dies after Sq⁵ Sq¹, the same composite on its
  -- antecedent is the pullback of a class on the base.

  import StableFiberCohomology as LES

  import Cubical.Algebra.AbGroup.Base
  open IsGroupHom
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)

  private
    H : (X : Pointed₀) (d : ℕ) → Cubical.Algebra.AbGroup.Base.AbGroup ℓ-zero
    H X d = coHomRedGr d ℤ/2 X

  module On {A B : Pointed₀} (f : A →∙ B) (a : isConnected 42 (typ A)) (b : isConnected 43 (typ B))
    (top : fst (H B 54)) where
    private
      module N = Natural.Over f using (Boundary; square)
      module L = LES.At 40 f a b using (module Range; F; p)
      module Low = L.Range ℤ/2 53 (28 , refl) using (module High; boundary; realize; δ)
      module High = L.Range ℤ/2 59 (22 , refl)
      open L using (p; F)

      abstract
        descends : (x : fst (H F 53)) → N.Boundary 53 x top →
          SqRed⁺ 55 5 (SqRed⁺ 54 1 top) ≡ 0ₕ∙ 60 →
          T.∥ Σ[ t ∈ fst (H A 59) ] coHomFun∙ 59 p t ≡ SqRed⁺ 54 5 (SqRed⁺ 53 1 x) ∥₁
        descends x e t = High.D.kernel-connecting-image-restriction (SqRed⁺ 54 5 (SqRed⁺ 53 1 x)) (sym
          (cong High.High.pull (sym t)
            ∙ N.square 54 5 (SqRed⁺ 53 1 x) (SqRed⁺ 54 1 top) (N.square 53 1 x top e))
          ∙ pres1 (snd High.High.iso))

    Family = Σ[ x ∈ fst (H F 53) ] Σ[ t ∈ fst (H A 59) ]
      N.Boundary 53 x top × (coHomFun∙ 59 p t ≡ SqRed⁺ 54 5 (SqRed⁺ 53 1 x))

    abstract
      exists : coHomFun∙ 54 f top ≡ 0ₕ∙ 54 → SqRed⁺ 55 5 (SqRed⁺ 54 1 top) ≡ 0ₕ∙ 60 → T.∥ Family ∥₁
      exists z t = T.rec T.squash₁ step (Low.realize top z)
        where
        step : Σ[ x ∈ fst (H F 53) ] fst Low.δ x ≡ top → T.∥ Family ∥₁
        step (x , e) = T.map (λ { (v , h) → x , v , bnd , h }) (descends x bnd t)
          where
          bnd : N.Boundary 53 x top
          bnd = cong Low.High.pull (sym e) ∙ Low.boundary x

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open import TwentyRelativeDomain using (add)
import ProbeAdem

import SphereReductionDomain
open IsGroupHom

module I = SphereReductionDomain.At 46
module J₀ = SphereReductionDomain.At 50
Z = Product∙ J₀.Z I.Z
left : Z →∙ J₀.Z
left = fst , refl
right : Z →∙ I.Z
right = snd , refl

w = J₀.s ∘∙ left
c = I.s ∘∙ right
q = add 51 w (Sq⁺∙ 47 4 ∘∙ c)
F = fiber∙ q
p : F →∙ Z
p = fst , refl
u = ∣ idfun∙ (K 51) ∣₂
top = SqRed⁺ 52 2 (SqRed⁺ 51 1 u)
module N = Natural.Over q

private
  module A = ProbeAdem.Comparison Z using (right)
  module G = AbGroupStr (snd (H Z 54))

  abstract
    right-first : SqRed⁺ 47 1 ∣ c ∣₂ ≡ 0ₕ∙ 48
    right-first = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl)
      ∙ cong (coHomFun∙ 48 right) (I.gap (Sq⁺∙ 47 1 ∘∙ I.s))
      ∙ pres1 (snd (coHomHom∙ 48 right))

    left-first : SqRed⁺ 51 1 ∣ w ∣₂ ≡ 0ₕ∙ 52
    left-first = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl)
      ∙ cong (coHomFun∙ 52 left) (J₀.gap (Sq⁺∙ 51 1 ∘∙ J₀.s))
      ∙ pres1 (snd (coHomHom∙ 52 left))

    restricts : coHomFun∙ 54 q top ≡ 0ₕ∙ 54
    restricts = SqRed⁺-natural 52 2 q (SqRed⁺ 51 1 u)
      ∙ cong (SqRed⁺ 52 2) (SqRed⁺-natural 51 1 q u
        ∙ cong (SqRed⁺ 51 1) reads ∙ pres· (snd (SqRed⁺Hom 51 1)) ∣ w ∣₂ (SqRed⁺ 47 4 ∣ c ∣₂))
      ∙ pres· (snd (SqRed⁺Hom 52 2)) (SqRed⁺ 51 1 ∣ w ∣₂) (SqRed⁺ 51 1 (SqRed⁺ 47 4 ∣ c ∣₂))
      ∙ cong₂ G._+_ (cong (SqRed⁺ 52 2) left-first ∙ pres1 (snd (SqRed⁺Hom 52 2)))
        (A.right ∣ c ∣₂ ∙ cong (SqRed⁺ 48 6) right-first ∙ pres1 (snd (SqRed⁺Hom 48 6))) ∙ G.+IdL _
      where
      reads : coHomFun∙ 51 q u ≡ ∣ w ∣₂ +ₕ∙ SqRed⁺ 47 4 ∣ c ∣₂
      reads = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM _) refl)

    connected : isConnected 42 (typ Z)
    connected = connected-sigma 42 (isConnectedSubtr 42 10 (isConnectedKn 50))
      (λ _ → isConnectedSubtr 42 6 (isConnectedKn 46))

private module Step = FibreSecondaryBoundary.On q connected (isConnectedSubtr 43 9 (isConnectedEM 51)) top
open Step public using (Family)

abstract
  exists : T.∥ Family ∥₁
  exists = Step.exists restricts (ProbeAdem.Comparison.secondary (K 51) u)

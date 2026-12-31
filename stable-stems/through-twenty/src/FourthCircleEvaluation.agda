{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourthCircleEvaluation where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (isInIm)

-- Evaluating a circle-bundle representative after suspension factors
-- E⁴ through a fivefold suspension.
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ)
open import StemSeven.NineRunExcision using (up; compose)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.SphereAction using (module Read)
open import SuspensionComposition using (iterate; module Along)
open import SuspendedPairDivision using (S)
open import RelativeMultiple using (Divisible)
open import StemSeven.MooreJamesCell using (R)
import CircleReach
import ScalarDivision
import SuspendedClasses

module At (n p : ℕ) where
  G = π'Gr (3 + n) (S₊∙ 3)
  E = iterate (3 + n) 2 4

  private
    eval : Susp L → S₊ 3
    eval north = north
    eval south = north
    eval (merid u i) = u i

    abstract
      unbased : (v : S₊ (3 + n) → L) → Sphere.value (2 + n) v ≡ ST.∣ (eval ∘ suspFun v , refl) ∣₂
      unbased v = Tr.rec (ST.squash₂ _ _) (λ p →
        Read.pointed (2 + n) (v , p) ∙ SuspendedClasses.pointed (isConnectedSubtr 3 1 (sphereConnected 3))
          (botᵣ {A = S₊∙ 2} (3 + n) (v , p)) (eval ∘ suspFun v , refl)
          (funExt λ { north → refl ; south → refl ; (merid x i) → refl }))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPath 3 (sphereConnected 3) _ _))
          (v (ptSn (3 + n))) refl))

  module Via {X : Type₀} (h : X → L)
      (reach : (x : fst G) → T.∥ Σ[ v ∈ (S₊ (3 + n) → X) ] Sphere.value (2 + n) (h ∘ v) ≡ x ∥₁) where
    f : S X →∙ S₊∙ 7
    f = up 4 (eval ∘ suspFun h) , refl
    send = π'∘∙Hom (7 + n) f

    abstract
      check : (v : S₊ (3 + n) → X) →
        fst send ST.∣ (up 5 v , refl) ∣₂ ≡ fst E (Sphere.value (2 + n) (h ∘ v))
      check v = sym (cong (fst E) (unbased (h ∘ v))
        ∙ Along.computes (3 + n) 2 4 (eval ∘ suspFun (h ∘ v) , refl)
        ∙ SuspendedClasses.pointed (isConnectedSubtr 3 5 (sphereConnected 7))
          (Along.ordinary (3 + n) 2 4 (eval ∘ suspFun (h ∘ v) , refl))
          (f ∘∙ (up 5 v , refl))
          (cong (λ w → up 4 (eval ∘ w)) (compose 1 h v)
            ∙ compose 4 (eval ∘ suspFun h) (suspFun v)))

      factors : (x : fst G) → isInIm send (fst E x)
      factors x = T.map (λ { (v , p) → ST.∣ (up 5 v , refl) ∣₂ , check v ∙ cong (fst E) p }) (reach x)

  H = π'Gr (7 + n) (S₊∙ 7)
  module D = ScalarDivision.At H (π'-comm (6 + n) {A = S₊∙ 7}) p

  module Through {X : Type₀} (i : X → R) (c : isConnectedFun (4 + n) i) where
    module V = Via (fst ∘ i) (CircleReach.From.reach n i c)

    abstract
      divide : Divisible p (π'Gr (7 + n) (S X)) → (x : fst G) → D.Has (fst E x)
      divide h x = T.rec T.squash₁ (λ { (v , t) → subst D.Has t (D.along V.send h v) })
        (V.factors x)

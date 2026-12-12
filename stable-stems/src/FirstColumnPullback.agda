{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module FirstColumnPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber; _≃_; invEquiv; compEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (fiberProjEquiv; ΣPathP)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
import BoundaryLift as L

-- For h the Hopf projection and f the composite of h with the reflection
-- of its base, the second column lies over the reflected image of the first.
module Columns {Y X B : Pointed₀} (h : Y →∙ B) (f : X →∙ B) where
  SecondOver : typ X → Type₀
  SecondOver x = fiber (fst h) (fst f x)

  private
    base-law = (refl ∙ snd h) ∙ sym (refl ∙ snd f)

  Frames : Pointed₀
  Frames = Σ (typ X) SecondOver , (pt X , pt Y , base-law)

  first : Frames →∙ X
  first = fst , refl

  second : Frames →∙ Y
  second = (λ t → fst (snd t)) , refl

  frame-square : h ∘∙ second ≡ f ∘∙ first
  frame-square = funExt∙ {f = h ∘∙ second} {g = f ∘∙ first}
    ((λ t → snd (snd t)) , refl)

  first-fibre : (x : typ X) → fiber (fst first) x ≃ fiber (fst h) (fst f x)
  first-fibre x = invEquiv (fiberProjEquiv (typ X) SecondOver x)

  module Assembly {T : Pointed₀} (u : T →∙ X) (v : T →∙ Y)
                  (p : h ∘∙ v ≡ f ∘∙ u) where
    private
      sq = funExt∙⁻ {f = h ∘∙ v} {g = f ∘∙ u} p
      canonical : (i : I) → fst h (snd v i) ≡ fst f (snd u i)
      canonical i = (cong (fst h) (λ j → snd v (i ∨ j)) ∙ snd h)
                  ∙ sym (cong (fst f) (λ j → snd u (i ∨ j)) ∙ snd f)

    frame : T →∙ Frames
    fst frame t = fst u t , fst v t , fst sq t
    fst (snd frame i) = snd u i
    fst (snd (snd frame i)) = snd v i
    snd (snd (snd frame i)) j = hcomp
      (λ k → λ { (i = i0) → snd sq (~ k) j
               ; (i = i1) → base-law j
               ; (j = i0) → fst h (snd v i)
               ; (j = i1) → fst f (snd u i) })
      (canonical i j)

    first-computes : first ∘∙ frame ≡ u
    first-computes = ΣPathP (refl , sym (rUnit (snd u)))

    second-computes : second ∘∙ frame ≡ v
    second-computes = ΣPathP (refl , sym (rUnit (snd v)))

  module Completion {T : Pointed₀} (u : T →∙ X) where
    FirstLift = Σ[ c ∈ (T →∙ Frames) ] (first ∘∙ c ≡ u)
    SecondLift = Σ[ v ∈ (T →∙ Y) ] (h ∘∙ v ≡ f ∘∙ u)

    extract : FirstLift → SecondLift
    extract (c , q) = second ∘∙ c ,
      sym (∘∙-assoc h second c) ∙ cong (_∘∙ c) frame-square
      ∙ ∘∙-assoc f first c ∙ cong (f ∘∙_) q

    assemble : SecondLift → FirstLift
    assemble (v , q) = Assembly.frame u v q , Assembly.first-computes u v q

    completion : PT.∥ FirstLift ∥₁ ≃ PT.∥ SecondLift ∥₁
    completion = propBiimpl→Equiv PT.squash₁ PT.squash₁ (PT.map extract) (PT.map assemble)

module FirstColumn {Y B : Pointed₀} (h : Y →∙ B) (f : S₊∙ 7 →∙ B) where
  open Columns h f public
  module FirstLES = L.Lifting first 5 (idfun∙ (S₊∙ 7))
  module ReflectedLES = L.Lifting h 5 f

  module Multiple (k : ℕ) where
    private
      id₇ = idfun∙ (S₊∙ 7)
      u = L.pinchMultiple k id₇
      module C = Completion u
      post = π'∘∙Hom 6 f

      -- The chosen representatives need only agree up to pointed homotopy.
      distribute : PT.∥ f ∘∙ u ≡ L.pinchMultiple k f ∥₁
      distribute = Iso.fun ST.PathIdTrunc₀Iso
        (cong (fst post) (sym (L.pinchMultiple-class 6 k id₇))
        ∙ homPresℤ· post ST.∣ id₇ ∣₂ (pos k)
        ∙ cong (pos k ℤ[ π'Gr 6 B ]·_) (cong ST.∣_∣₂ (∘∙-idˡ f))
        ∙ L.pinchMultiple-class 6 k f)

    lift→reflected : FirstLES.PointedLift k → ReflectedLES.PointedLift k
    lift→reflected t = PT.rec2 PT.squash₁
      (λ c p → let v , q = C.extract c in PT.∣ v , q ∙ p ∣₁) t distribute

    reflected→lift : ReflectedLES.PointedLift k → FirstLES.PointedLift k
    reflected→lift t = PT.rec2 PT.squash₁
      (λ { (v , q) p → PT.∣ C.assemble (v , q ∙ sym p) ∣₁ }) t distribute

    first→reflected-zero : FirstLES.Zero k → ReflectedLES.Zero k
    first→reflected-zero p = ReflectedLES.lift→zero k
      (lift→reflected (FirstLES.zero→lift k p))

    reflected→first-zero : ReflectedLES.Zero k → FirstLES.Zero k
    reflected→first-zero p = FirstLES.lift→zero k
      (reflected→lift (ReflectedLES.zero→lift k p))

    boundary-zero-equiv : FirstLES.Zero k ≃ ReflectedLES.Zero k
    boundary-zero-equiv = propBiimpl→Equiv (ST.squash₂ _ _) (ST.squash₂ _ _)
      first→reflected-zero reflected→first-zero

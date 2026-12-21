{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourfoldExtension where

-- The zero test for the full outer orbit. The last attaching map a
-- depends on the inner filler, but is independent of the outer filler.
-- The fourfold word is zero for some outer filler exactly when the
-- first arrow extends across the resulting three successive cones.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import FourfoldComparison using (parallel)
import FourfoldFactor
import ConeRecovery

module For {W A B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) (k : W →∙ A)
  (p : f ∘∙ g ≡ const∙ _ _) (q : g ∘∙ h ≡ const∙ _ _) (r : h ∘∙ k ≡ const∙ _ _) where
  module P = FourfoldFactor.For f g h k p q r
  module N = P.N
  module First = PointedArrow g
  module Second = PointedArrow P.J
  Outer = P.outer ≡ const∙ _ _
  Inner = P.inner ≡ const∙ _ _
  private
    L : N.n ∘∙ P.M ≡ N.u ∘∙ P.J
    L = cong (_∘∙ P.M) N.factor ∙ ∘∙-assoc N.u N.j P.M
    before : N.u ∘∙ P.J ≡ P.outer
    before = sym L ∙ sym P.high

  module At (s : Outer) (t : Inner) where
    module A₀ = P.At s t
    module Last = PointedArrow A₀.a
    Complex = Last.Cofiber
    bottom : C →∙ Complex
    bottom = Last.quotient ∘∙ (Second.quotient ∘∙ First.quotient)
    Extends = T.∥ Σ[ v ∈ (Complex →∙ D) ] v ∘∙ bottom ≡ f ∥₁
    HitsZero = T.∥ Σ[ s′ ∈ Outer ] P.F.value (p , q , r , s′ , t) ≡ S.∣ const∙ _ _ ∣₂ ∥₁

    private
      module L₀ = ConeRecovery.For A₀.a
      module M₀ = ConeRecovery.For P.J
      module N₀ = ConeRecovery.For g
      restrict : (v : Complex →∙ D) → ((v ∘∙ Last.quotient) ∘∙ Second.quotient) ∘∙ First.quotient
        ≡ v ∘∙ bottom
      restrict v = ∘∙-assoc (v ∘∙ Last.quotient) Second.quotient First.quotient
        ∙ ∘∙-assoc v Last.quotient (Second.quotient ∘∙ First.quotient)

      extend : (s′ : Outer) → P.At.U s′ t ∘∙ A₀.a ≡ const∙ _ _ → Extends
      extend s′ z = T.∣ v , sym (restrict v)
        ∙ cong (λ u → (u ∘∙ Second.quotient) ∘∙ First.quotient)
          (Last.specified-extension-codomain M.U z)
        ∙ cong (_∘∙ First.quotient) M.P.Cone.restrict
        ∙ First.specified-extension-codomain f p ∣₁
        where
        module M = P.At s′ t
        v : Complex →∙ D
        v = Last.specified-extension M.U z

      recover-outer : (v : Second.Cofiber →∙ D) → v ∘∙ Second.quotient ≡ N.u →
        Σ[ s′ ∈ Outer ] P.At.U s′ t ≡ v
      recover-outer v e = let y , z = M₀.recover v N.u e
        in inverse y , cong (Second.specified-extension N.u) (section y) ∙ z
        where
        inverse : (N.u ∘∙ P.J ≡ const∙ _ _) → Outer
        inverse y = sym before ∙ y
        section : (y : N.u ∘∙ P.J ≡ const∙ _ _) →
          P.ForPaths.left (inverse y) A₀.v ≡ y
        section y = assoc _ _ _ ∙ assoc before (sym before) y
          ∙ cong (_∙ y) (rCancel before) ∙ sym (lUnit y)

    module Test
      (small : isContr S.∥ Susp∙ (typ B) →∙ D ∥₂)
      (zero : (w : Susp∙ (typ P.X) →∙ C) → S.∣ f ∘∙ w ∣₂ ≡ S.∣ const∙ _ _ ∣₂) where
      private
        gives : (v : Complex →∙ D) → v ∘∙ bottom ≡ f → HitsZero
        gives v a = T.map (λ e →
          let s′ , b = recover-outer u (sym y ∙ cong (First.specified-extension f) e)
          in s′ , P.At.factor s′ t zero ∙ cong S.∣_∣₂
            (cong (_∘∙ A₀.a) b ∙ L₀.killed v)) (parallel small w p)
          where
          u : Second.Cofiber →∙ D
          u = v ∘∙ Last.quotient
          w : f ∘∙ g ≡ const∙ _ _
          w = fst (N₀.recover (u ∘∙ Second.quotient) f (restrict v ∙ a))
          y : First.specified-extension f w ≡ u ∘∙ Second.quotient
          y = snd (N₀.recover (u ∘∙ Second.quotient) f (restrict v ∙ a))

      abstract
        criterion : HitsZero ≡ Extends
        criterion = hPropExt T.squash₁ T.squash₁
          (T.rec T.squash₁ λ { (s′ , e) → T.rec T.squash₁ (extend s′)
            (Iso.fun S.PathIdTrunc₀Iso (sym (P.At.factor s′ t zero) ∙ e)) })
          (T.rec T.squash₁ λ { (v , e) → gives v e })

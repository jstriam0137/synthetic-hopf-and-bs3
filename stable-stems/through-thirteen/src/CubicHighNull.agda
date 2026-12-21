{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicHighNull where

-- Transfer an actual join nullhomotopy to the composite of any two
-- three-primary third-stem representatives, retaining a component.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (∙Π; -Π; ∙Π-assoc; ∙Π-lCancel; ∙Π-rCancel; ∙Π-lUnit; π'∘∙Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import UnstableClient using (fourth-stem)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import ThirdEndpoints using (module Axis)
import CubicNullComponents as Components
import CubicJoinAlpha as Geom

module Paths {n : ℕ} {Y : Pointed₀}
  (c : isContr ∥ S₊∙ (suc (suc n)) →∙ Y ∥₂) (f g : S₊∙ (suc n) →∙ Y) where
  private
    u = ∙Π (-Π g) f
    module Null = Components.Unique {A = S₊∙ (suc n)} {D = Y} c u
    translate : u ≡ const∙ _ _ → f ≡ g
    translate p = sym (∙Π-assoc g (-Π g) f ∙ cong (λ z → ∙Π z f) (∙Π-rCancel g) ∙ ∙Π-lUnit f)
      ∙ cong (∙Π g) p ∙ Cubical.Homotopy.Group.Base.∙Π-rUnit g

  choose : ∣ f ∣₂ ≡ ∣ g ∣₂ → ∥ f ≡ g ∥₂
  choose p = ST.map translate (Null.canonical
    (cong (ST.map (∙Π (-Π g))) p ∙ cong ∣_∣₂ (∙Π-lCancel g)))

private
  module T = Stem 3
  module U = Axis 14
  module V = Axis 17

  abstract
    post : (n : ℕ) → ∣ degree 18 n ∘∙ Geom.α ∣₂ ≡ pos n ℤ[ U.G ]· ∣ Geom.α ∣₂
    post n = prove ∣ Geom.α ∣₂
      where
      prove : (x : fst U.G) → fst (π'∘∙Hom 21 (degree 18 n)) x ≡ pos n ℤ[ U.G ]· x
      prove x = subst (λ u → fst (π'∘∙Hom 21 (degree 18 n)) u ≡ pos n ℤ[ U.G ]· u)
        (secEq (fst (T.step 13)) x)
        (ST.elim {B = λ v → fst (π'∘∙Hom 21 (degree 18 n)) (fst (fst (T.step 13)) v) ≡
          pos n ℤ[ U.G ]· fst (fst (T.step 13)) v}
          (λ _ → ST.isSetPathImplicit) (λ v → target-degree v n) (invEq (fst (T.step 13)) x))

    outside : (n m : ℕ) →
      (degree 18 n ∘∙ Geom.α) ∘∙ (Geom.β ∘∙ degree 24 m) ≡ const∙ _ _
    outside n m = ∘∙-assoc a Geom.α (Geom.β ∘∙ b)
      ∙ cong (a ∘∙_) (sym (∘∙-assoc Geom.α Geom.β b)
        ∙ cong (_∘∙ b) Geom.αβ ∙ ΣPathP (refl , sym (rUnit refl)))
      ∙ snd (post∘∙ _ a)
      where
      a : S₊∙ 19 →∙ S₊∙ 19
      a = degree 18 n
      b : S₊∙ 25 →∙ S₊∙ 25
      b = degree 24 m

module At (f : S₊∙ 22 →∙ S₊∙ 19) (g : S₊∙ 25 →∙ S₊∙ 22)
  (p : U.Killed ∣ f ∣₂) (q : V.Killed ∣ g ∣₂) where
  private
    a = U.multiple ∣ Geom.α ∣₂ ∣ f ∣₂ Geom.first p
    b = V.multiple ∣ Geom.β ∣₂ ∣ g ∣₂ Geom.middle q
    l = degree 18 (fst a) ∘∙ Geom.α
    r = Geom.β ∘∙ degree 24 (fst b)

    abstract
      left : ∥ l ≡ f ∥₂
      left = Paths.choose {n = 21} {Y = S₊∙ 19} (fourth-stem 13) l f (post (fst a) ∙ snd a)

      right : ∥ r ≡ g ∥₂
      right = Paths.choose {n = 24} {Y = S₊∙ 22} (fourth-stem 16) r g
        (source-degree 24 (fst b) Geom.β ∙ snd b)

  abstract
    selected : ∥ f ∘∙ g ≡ const∙ _ _ ∥₂
    selected = ST.rec2 ST.squash₂ (λ x y → ∣ sym (cong₂ _∘∙_ x y) ∙ outside (fst a) (fst b) ∣₂) left right

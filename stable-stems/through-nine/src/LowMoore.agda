{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowMoore where

-- Moore spaces for testing divisibility and annihilation separately.
-- For M = Sⁿ ∪ₖ eⁿ⁺¹ the top map tests divisibility by k in πₙ₊₁.
-- Extension across the bottom map tests k-torsion in πₙ.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFunIdFun)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import BoundaryLift using (pinchMultiple; pinchMultiple-class)
open import HopfInvariantOne.Geometry.CofiberCounit using
  (module PointedArrow; connecting∙)
open import Puppe using (Maps; module Boundary)
import StemSeven.EtaPre as Pre

private
  unit : (n : ℕ) → S₊∙ (suc n) →∙ S₊∙ (suc n)
  unit n = idfun∙ _

  abstract
    scale : {Y : Pointed₀} (n k : ℕ) (u : S₊∙ (suc n) →∙ Y)
      (d : S₊∙ (suc n) →∙ S₊∙ (suc n))
      → ∣ d ∣₂ ≡ pos k ℤ[ π'Gr n (S₊∙ (suc n)) ]· ∣ unit n ∣₂
      → ∣ u ∘∙ d ∣₂ ≡ pos k ℤ[ π'Gr n Y ]· ∣ u ∣₂
    scale {Y} n k u d mark = cong (fst (π'∘∙Hom n u)) mark
      ∙ homPresℤ· (π'∘∙Hom n u) ∣ unit n ∣₂ (pos k)
      ∙ cong (pos k ℤ[ π'Gr n Y ]·_) (cong ∣_∣₂ (∘∙-idˡ u))

module Space (n k : ℕ) where
  S = S₊∙ (suc n)
  degree : S →∙ S
  degree = pinchMultiple k (unit n)
  module Cone = PointedArrow degree
  M = Cone.Cofiber
  bottom : S →∙ M
  bottom = Cone.quotient
  top : M →∙ S₊∙ (suc (suc n))
  top = connecting∙ (fst degree)

  abstract
    mark : ∣ degree ∣₂ ≡ pos k ℤ[ π'Gr n S ]· ∣ unit n ∣₂
    mark = sym (pinchMultiple-class n k (unit n))

    suspended : ∣ Pre.With.straight degree ∣₂ ≡
      pos k ℤ[ π'Gr (suc n) (S₊∙ (suc (suc n))) ]· ∣ unit (suc n) ∣₂
    suspended = cong ∣_∣₂ (Pre.With.to-normal degree)
      ∙ cong (fst hom) mark ∙ homPresℤ· hom ∣ unit n ∣₂ (pos k)
      ∙ cong (pos k ℤ[ π'Gr (suc n) (S₊∙ (suc (suc n))) ]·_)
        (cong ∣_∣₂ (sym (Pre.With.to-normal (unit n)) ∙ ΣPathP (suspFunIdFun , refl)))
      where
      hom : GroupHom (π'Gr n S) (π'Gr (suc n) (S₊∙ (suc (suc n))))
      hom = suspMapπ'Hom {A = S} n

  module Into (Y : Pointed₀) where
    module B = Boundary degree Y
    low = π'Gr n Y
    high = π'Gr (suc n) Y
    image : Maps M Y → fst low
    image = ST.map (_∘∙ bottom)

    Extends : fst low → Type₀
    Extends x = PT.∥ Σ[ v ∈ Maps M Y ] image v ≡ x ∥₁

    Divisible : fst high → Type₀
    Divisible x = PT.∥ Σ[ y ∈ fst high ] pos k ℤ[ high ]· y ≡ x ∥₁

    Null = B.Null

    extension : (u : S →∙ Y) → u ∘∙ degree ≡ const∙ S Y → M →∙ Y
    extension = Cone.specified-extension

    abstract
      restriction : (u : S →∙ Y) (p : u ∘∙ degree ≡ const∙ S Y) →
        extension u p ∘∙ bottom ≡ u
      restriction = Cone.specified-extension-codomain

      action : (u : S →∙ Y) → ∣ u ∘∙ degree ∣₂ ≡ pos k ℤ[ low ]· ∣ u ∣₂
      action u = scale n k u degree mark

      obstruction : (x : fst low) → Extends x → pos k ℤ[ low ]· x ≡ 1π' (suc n)
      obstruction x = PT.rec (ST.squash₂ _ _) (λ { (v , p) →
        cong (pos k ℤ[ low ]·_) (sym p) ∙ vanishes v })
        where
        vanishes : (v : Maps M Y) → pos k ℤ[ low ]· image v ≡ 1π' (suc n)
        vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          sym (action (f ∘∙ bottom))
          ∙ cong ∣_∣₂ (∘∙-assoc f bottom degree ∙ cong (f ∘∙_) Cone.quotient-null
            ∙ constantPointed≡ _ (funExt λ _ → snd f))

      extend : (x : fst low) → pos k ℤ[ low ]· x ≡ 1π' (suc n) → Extends x
      extend = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → PT.squash₁ _ _))
        λ u e → PT.map (λ p → ∣ extension u p ∣₂ , cong ∣_∣₂ (restriction u p))
          (Iso.fun ST.PathIdTrunc₀Iso (action u ∙ e))

      times : (x : fst high) → B.suspend x ≡ pos k ℤ[ high ]· x
      times = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        scale (suc n) k u (Pre.With.straight degree) suspended

      divisible : (x : fst high) → Null x → Divisible x
      divisible x e = PT.map (λ { (y , p) → y , sym (times y) ∙ p }) (B.to-image x e)

      killed : (x : fst high) → Divisible x → Null x
      killed x e = B.to-null x (PT.map (λ { (y , p) → y , times y ∙ p }) e)

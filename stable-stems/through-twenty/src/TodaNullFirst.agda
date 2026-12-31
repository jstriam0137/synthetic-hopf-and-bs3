{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TodaNullFirst where

-- When the first map is null, only the suspended last map
-- contributes to a Toda bracket. For a degree map the whole
-- bracket therefore consists of multiples of that degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (suspended-source-degree)
import StemSeven.EtaPre as Pre
import HigherStems.Toda as Toda
import TodaFixedRight

module At {m n : ℕ} {C Y : Pointed₀} (f : C →∙ Y)
  (g : S₊∙ (suc n) →∙ C) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  module A = Toda.Bracket f g h
  pre = Pre.With.At.by h Y
  private
    c = const∙ Y Y
    module B = TodaFixedRight.Compare f f g h (idfun∙ Y) c
    module H = GroupStr (snd (π'Gr (suc m) Y))
    point : {X : Pointed₀} (v : X →∙ Y) → c ∘∙ v ≡ const∙ _ _
    point v = ΣPathP (refl , sym (rUnit refl))

  abstract
    factors : ∣ f ∣₂ ≡ ∣ const∙ C Y ∣₂ → (y : A.Classes) → A.Member y → isInIm pre y
    factors z y = T.rec T.squash₁ λ { ((p , q) , e) → T.map
      (λ { (v , t) → v ,
        sym (H.·IdR _) ∙ cong (fst pre v H.·_) (sym (cong ∣_∣₂ (point (A.representative p q))))
        ∙ t ∙ cong ∣_∣₂ (∘∙-idʳ (A.representative p q)) ∙ e })
      (B.send (cong ∣_∣₂ (∘∙-idʳ f) ∙ z ∙ sym (cong ∣_∣₂ (point f))) p p q) }

module Degree {n : ℕ} {C Y : Pointed₀} (f : C →∙ Y)
  (g : S₊∙ (suc n) →∙ C) (k : ℕ) where
  module B = At f g (degree n k)
  G = π'Gr (suc n) Y
  private
    abstract
      value : (x : fst G) → fst B.pre x ≡ pos k ℤ[ G ]· x
      value = S.elim (λ _ → S.isSetPathImplicit) (suspended-source-degree n k)

  abstract
    divides : ∣ f ∣₂ ≡ ∣ const∙ C Y ∣₂ → (y : fst G) → B.A.Member y →
      T.∥ Σ[ x ∈ fst G ] pos k ℤ[ G ]· x ≡ y ∥₁
    divides z y p = T.map (λ { (x , t) → x , sym (value x) ∙ t }) (B.factors z y p)

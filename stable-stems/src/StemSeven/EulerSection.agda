{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EulerSection where

-- Every representative of the circle Euler class has a mere section.
-- The sign measured on the bottom line is absorbed in the section.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isOfHLevelPath')
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (module CP; line; basis)
open import StemSeven.FifthRead using (bottom; bottom-unit; read)
open import StemSeven.CircleFifth using (c)
open import StemSeven.ProjectiveCoordinate using (sign; t; incl5)

B = typ BT
K = coHomK 2
Section : (B → K) → Type₀
Section u = Σ[ g ∈ (K → B) ] ((x : K) → u (g x) ≡ x)

private
  base : K → B
  base = Tr.rec (Tr.isOfHLevelTrunc 4) (λ x → fst (invEq line x))

  module On (u : B → K) (p : ST.∣ u ∣₂ ≡ c) where
    at : ST.∣ (λ (z : CP.HP 1) → u (fst z)) ∣₂ ≡ coHomFun 2 incl5 t
    at = cong (λ v → coHomFun 2 incl5 (coHomFun 2 (CP.classifier 5) v)) p

    extend : (f : K → K) → ((z : CP.HP 1) → u (fst z) ≡ f (bottom (basis z))) →
      (x : K) → u (base x) ≡ f x
    extend f h = Tr.elim (λ _ → isOfHLevelPath' 4
      (Cubical.Foundations.HLevels.isOfHLevelSuc 4 (Tr.isOfHLevelTrunc 4)) _ _)
      (λ x → h (invEq line x) ∙ cong f
        (bottom-unit (fst line (invEq line x)) ∙ cong Tr.∣_∣ₕ (secEq line x)))

    abstract
      positive : coHomFun 2 incl5 t ≡ read basis → T.∥ Section u ∥₁
      positive eq = T.map (λ a → base , extend (λ x → x) (funExt⁻ a))
        (Iso.fun ST.PathIdTrunc₀Iso (at ∙ eq))

      negative : coHomFun 2 incl5 t ≡ -ₕ read basis → T.∥ Section u ∥₁
      negative eq = T.map (λ a → (λ x → base (-ₖ x)) , λ x →
        extend (-ₖ_ {n = 2}) (funExt⁻ a) (-ₖ x) ∙ -ₖ^2 x)
        (Iso.fun ST.PathIdTrunc₀Iso (at ∙ eq))

abstract
  section : (u : B → K) → ST.∣ u ∣₂ ≡ c → T.∥ Section u ∥₁
  section u p with sign
  ... | inl e = On.positive u p e
  ... | inr e = On.negative u p e

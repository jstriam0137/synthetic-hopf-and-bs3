{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarReverseAction where

-- The ambiguity π₂₆(S¹⁵) · 2σ₂₆ becomes invisible after suspension.
-- Move the σ past an eleventh-stem representative based on S⁷.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; -Π; ∙Π)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import SuspensionComposition using (raise; iterate; module Along)
open import JoinInterchange using (normalize-many)
open import ReadSuspensions using (on-map)
import GradedInterchange as Sign
import RightSuspension
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)
open IsGroupHom

twice : (A : Group₀) → fst A → fst A
twice A x = GroupStr._·_ (snd A) x x

X = π'Gr 32 (S₊∙ 15)
Z = π'Gr 33 (S₊∙ 16)
U = π'Gr 25 (S₊∙ 15)
Y = π'Gr 33 (S₊∙ 23)
up = iterate 17 6 9
module At (σ : S₊∙ 15 →∙ S₊∙ 8) (down : isSurjective up)
    (clear : GroupHom Z Z) where
  s = raise 14 7 17 σ
  t = raise 14 7 8 σ
  post = π'∘∙Hom 33 t
  last = -Π (∙Π s s)
  before = Pre.With.At.by last (S₊∙ 15)
  rise = iterate 32 14 1
  test = compGroupHom rise clear

  private
    module A = GroupStr (snd X)
    module B = GroupStr (snd Z)
    module C = GroupStr (snd (π'Gr 32 (S₊∙ 26)))
    module R = RightSuspension.Along 24 31 14 s
    module Swap (g : S₊∙ 18 →∙ S₊∙ 7) = Sign.Square.Raised 14 7 17 6 σ g refl refl refl refl
      (fst (Along.ordinary 14 7 18 σ)) (fst (Along.ordinary 14 7 7 σ)) refl refl
      (normalize-many 14 7 19 σ) (normalize-many 14 7 8 σ)
    pre = R.after 1
    E = suspMapπ'Hom {A = S₊∙ 25} 31

    abstract
      crossed : (x : π' 27 (S₊∙ 16)) →
        T.∥ Σ[ v ∈ fst Y ] fst pre x ≡ B.inv (fst post v) ∥₁
      crossed x = T.rec T.squash₁ (λ { (v , p) → subst
        (λ z → T.∥ Σ[ w ∈ fst Y ] fst pre z ≡ B.inv (fst post w) ∥₁) p (on v) }) (down x)
        where
        on : (v : π' 18 (S₊∙ 7)) → T.∥ Σ[ w ∈ fst Y ] fst pre (fst up v) ≡ B.inv (fst post w) ∥₁
        on = ST.elim (λ _ → isProp→isSet T.squash₁) λ g →
          T.∣ ∣ raise 17 6 16 g ∣₂ , cong (fst pre) (on-map 17 6 9 g)
            ∙ Swap.negative-sign g 287 refl ∣₁

      effect : (x : fst U) → fst before x ≡ A.inv (twice X (fst R.by x))
      effect = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        let h = π'∘∙Hom 32 u
        in cong (fst h) (presinv (snd E) ∣ ∙Π s s ∣₂
             ∙ cong C.inv (pres· (snd E) ∣ s ∣₂ ∣ s ∣₂))
           ∙ presinv (snd h) (twice (π'Gr 32 (S₊∙ 26)) (fst E ∣ s ∣₂))
           ∙ cong A.inv (pres· (snd h) (fst E ∣ s ∣₂) (fst E ∣ s ∣₂))

  module Given (sigma : (x : fst Y) → isInKer clear (twice Z (fst post x))) where
    private
      abstract
        vanishes : (x : π' 27 (S₊∙ 16)) → isInKer clear (twice Z (fst pre x))
        vanishes x = T.rec (B.is-set _ _) (λ { (v , eq) →
          cong (fst clear) (cong (twice Z) eq ∙ sym (GroupTheory.invDistr Z (fst post v) (fst post v)))
            ∙ presinv (snd clear) _ ∙ cong B.inv (sigma v) ∙ GroupTheory.inv1g Z }) (crossed x)

        doubles : (x : fst U) → isInKer test (twice X (fst R.by x))
        doubles x = cong (fst clear) (pres· (snd rise) (fst R.by x) (fst R.by x)
          ∙ cong (twice Z) (R.natural 1 x)) ∙ vanishes _

    abstract
      kill : (x : fst U) → isInKer test (fst before x)
      kill x = cong (fst test) (effect x) ∙ presinv (snd test) _
         ∙ cong B.inv (doubles x) ∙ GroupTheory.inv1g Z

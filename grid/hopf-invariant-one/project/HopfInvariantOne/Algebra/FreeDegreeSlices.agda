{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FreeDegreeSlices where

-- The exact natural-degree part of a genuine free module is itself
-- a genuine free module on the degree fibre. Inclusion and extraction
-- are actual linear maps, and extraction is an explicit retraction.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (discreteℕ; isSetℕ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Relation.Nullary using (yes; no; ¬_)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.FreeModule as FM
import HopfInvariantOne.Algebra.DirectSumSelection as Selection

module Construction (R : Ring ℓ-zero) (I : Type₀) (degree : I → ℕ) where
  private
    module All = FM.Construction R I
    module S = Selection.Construction I (λ _ → Ring→AbGroup R)
    module RS = RingStr (R .snd)

  module At (q : ℕ) where
    Index : Type₀
    Index = Σ[ i ∈ I ] degree i ≡ q

    private
      module F = FM.Construction R Index
      module Small = Selection.Construction Index (λ _ → Ring→AbGroup R)
      module G = AbGroupStr (F.Group .snd)

    open F using (Free; Group; generator; inclusion; scalar) public

    include : AbGroupHom Group All.Group
    include = UP.⊕HIT→H-hom Index Small.Carrier Small.structure All.Group
      (λ i → All.inclusion (i .fst))

    private
      component : (i : I) → AbGroupHom (Ring→AbGroup R) Group
      component i with discreteℕ (degree i) q
      ... | yes p = inclusion (i , p)
      ... | no p = trivGroupHom

    extract : AbGroupHom All.Group Group
    extract = UP.⊕HIT→H-hom I S.Carrier S.structure Group component

    selected : (i : I) (p : degree i ≡ q) (r : R .fst)
      → extract .fst (All.inclusion i .fst r) ≡ inclusion (i , p) .fst r
    selected i p r with discreteℕ (degree i) q
    ... | yes p′ = cong (λ h → inclusion (i , h) .fst r) (isSetℕ (degree i) q p′ p)
    ... | no unequal = Empty.rec (unequal p)

    excluded : (i : I) → ¬ degree i ≡ q → (r : R .fst)
      → extract .fst (All.inclusion i .fst r) ≡ G.0g
    excluded i unequal r with discreteℕ (degree i) q
    ... | yes p = Empty.rec (unequal p)
    ... | no p = refl

    include-scalar : (r : R .fst) (x : Free .fst)
      → include .fst (scalar r .fst x) ≡ All.scalar r .fst (include .fst x)
    include-scalar r = Small.hom-agreement All.Group
      (compGroupHom (scalar r) include) (compGroupHom include (All.scalar r))
      (λ i a → refl)

    private
      component-scalar : (i : I) (r a : R .fst)
        → component i .fst (RS._·_ r a) ≡ scalar r .fst (component i .fst a)
      component-scalar i r a with discreteℕ (degree i) q
      ... | yes p = refl
      ... | no p = sym (IsGroupHom.pres1 (scalar r .snd))

    extract-scalar : (r : R .fst) (x : All.Free .fst)
      → extract .fst (All.scalar r .fst x) ≡ scalar r .fst (extract .fst x)
    extract-scalar r = S.hom-agreement Group
      (compGroupHom (All.scalar r) extract) (compGroupHom extract (scalar r))
      (λ i a → component-scalar i r a)

    include-linear : LeftModuleHom Free All.Free
    include-linear = FM.Maps.fromAdditive R include include-scalar

    extract-linear : LeftModuleHom All.Free Free
    extract-linear = FM.Maps.fromAdditive R extract extract-scalar

    extract-include : (x : Free .fst) → extract .fst (include .fst x) ≡ x
    extract-include = Small.hom-agreement Group (compGroupHom include extract) idGroupHom
      (λ i r → selected (i .fst) (i .snd) r)

    include-injective : {x y : Free .fst} → include .fst x ≡ include .fst y → x ≡ y
    include-injective {x} {y} same = sym (extract-include x)
      ∙ cong (extract .fst) same ∙ extract-include y

{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Comparison.FiniteF2Tensor where

-- A specified finite F₂ basis in the second factor suffices.  The first
-- factor is any abelian group of exponent two; it needs no basis or choice.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.AbGroup.Instances.Pi
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import HopfInvariantOne.Comparison.TensorEquivalences using (hom-ext)
import HopfInvariantOne.Comparison.TensorEquivalences as Tensor
import HopfInvariantOne.Comparison.TensorFiniteProduct as Finite

module Scalar {ℓ : Level} (H : AbGroup ℓ) where
  private
    module HS = AbGroupStr (H .snd)

  scalar : ℤ/2 .fst → H .fst → H .fst
  scalar = ℤ/2-elim (λ _ → HS.0g) (λ x → x)

  linear : (c : ℤ/2 .fst) (x y : H .fst)
    → scalar c (HS._+_ x y) ≡ HS._+_ (scalar c x) (scalar c y)
  linear = ℤ/2-elim (λ x y → sym (HS.+IdL HS.0g)) (λ x y → refl)

scalar-natural : ∀ {ℓH ℓK} {H : AbGroup ℓH} {K : AbGroup ℓK}
  (ϕ : AbGroupHom H K) (c : ℤ/2 .fst) (x : H .fst)
  → ϕ .fst (Scalar.scalar H c x) ≡ Scalar.scalar K c (ϕ .fst x)
scalar-natural ϕ = ℤ/2-elim (λ x → IsGroupHom.pres1 (ϕ .snd)) (λ x → refl)

module Unit {ℓ : Level} (H : AbGroup ℓ)
  (double-zero : (x : H .fst) → AbGroupStr._+_ (H .snd) x x ≡ AbGroupStr.0g (H .snd)) where

  open Scalar H
  private
    module HS = AbGroupStr (H .snd)
    module F₂ = AbGroupStr (ℤ/2 .snd)

  coefficient-additive : (c d : ℤ/2 .fst) (x : H .fst)
    → scalar (F₂._+_ c d) x ≡ HS._+_ (scalar c x) (scalar d x)
  coefficient-additive = ℤ/2-elim
    (ℤ/2-elim (λ x → sym (HS.+IdL HS.0g)) (λ x → sym (HS.+IdL x)))
    (ℤ/2-elim (λ x → sym (HS.+IdR x)) (λ x → sym (double-zero x)))

  forward : AbGroupHom (H ⨂ ℤ/2) H
  forward = ⨂→AbGroup-elim-hom H (λ (x , c) → scalar c x)
    (λ x c d → coefficient-additive c d x)
    (λ x y c → linear c x y)
    refl

  backward : AbGroupHom H (H ⨂ ℤ/2)
  backward .fst x = x ⊗ fone
  backward .snd = makeIsGroupHom λ x y → ⊗DistL+⊗ x y fone

  unit-iso : Iso (H ⨂₁ ℤ/2) (H .fst)
  unit-iso .Iso.fun = forward .fst
  unit-iso .Iso.inv = backward .fst
  unit-iso .Iso.sec x = refl
  unit-iso .Iso.ret = hom-ext (compGroupHom forward backward) idGroupHom
    (λ x → ℤ/2-elim (⊗AnnihilL fone ∙ sym (⊗AnnihilR x)) refl)

  equivalence : AbGroupEquiv (H ⨂ ℤ/2) H
  equivalence .fst = isoToEquiv unit-iso
  equivalence .snd = forward .snd

module Construction {ℓH ℓV : Level} (H : AbGroup ℓH) (V : AbGroup ℓV)
  (double-zero : (x : H .fst) → AbGroupStr._+_ (H .snd) x x ≡ AbGroupStr.0g (H .snd))
  (count : ℕ)
  (basis : AbGroupEquiv V (ΠAbGroup {X = Fin count} (λ _ → ℤ/2))) where

  module HUnit = Unit H double-zero
  module Distribute = Finite.Construction H ℤ/2

  equivalence : AbGroupEquiv (H ⨂ V) (ΠAbGroup {X = Fin count} (λ _ → H))
  equivalence = compGroupEquiv
    (Tensor.Equivalence.equivalence idGroupEquiv basis)
    (compGroupEquiv (Distribute.equivalence count)
      (Finite.pointwise-equivalence count HUnit.equivalence))

  pure-coordinate : (x : H .fst) (v : V .fst) (j : Fin count)
    → equivalence .fst .fst (x ⊗ v) j
      ≡ Scalar.scalar H (basis .fst .fst v j) x
  pure-coordinate x v j = refl

module Naturality {ℓH ℓK ℓV : Level}
  (H : AbGroup ℓH) (K : AbGroup ℓK) (V : AbGroup ℓV)
  (double-H : (x : H .fst) → AbGroupStr._+_ (H .snd) x x ≡ AbGroupStr.0g (H .snd))
  (double-K : (x : K .fst) → AbGroupStr._+_ (K .snd) x x ≡ AbGroupStr.0g (K .snd))
  (count : ℕ)
  (basis : AbGroupEquiv V (ΠAbGroup {X = Fin count} (λ _ → ℤ/2)))
  (ϕ : AbGroupHom H K) where

  module From = Construction H V double-H count basis
  module To = Construction K V double-K count basis

  coordinates : AbGroupHom (ΠAbGroup {X = Fin count} (λ _ → H))
    (ΠAbGroup {X = Fin count} (λ _ → K))
  coordinates .fst v j = ϕ .fst (v j)
  coordinates .snd = makeIsGroupHom λ v w →
    funExt λ j → IsGroupHom.pres· (ϕ .snd) (v j) (w j)

  natural : (x : H ⨂₁ V)
    → To.equivalence .fst .fst (inducedHom⨂ ϕ idGroupHom .fst x)
      ≡ coordinates .fst (From.equivalence .fst .fst x)
  natural = hom-ext
    (compGroupHom (inducedHom⨂ ϕ idGroupHom) (GroupEquiv→GroupHom To.equivalence))
    (compGroupHom (GroupEquiv→GroupHom From.equivalence) coordinates)
    (λ h v → funExt λ j → sym (scalar-natural ϕ (basis .fst .fst v j) h))


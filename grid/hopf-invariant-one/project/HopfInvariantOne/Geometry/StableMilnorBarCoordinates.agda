{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableMilnorBarCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_)
import Cubical.Data.List as L
open import Cubical.Data.Bool using (Bool; true; _and_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinSet.Base using (isFinSet; isFinOrd→isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSetUnit)
open import Cubical.Data.FinSet.Constructors using (isFinSet×)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteCoordinateDuality as Dual
import HopfInvariantOne.Algebra.FiniteDualTensorCoordinates as Tensor
import HopfInvariantOne.Geometry.StableProjectiveMilnorReaders as Readers
import HopfInvariantOne.Geometry.StableProjectiveMilnorDual as One

-- A fixed multidegree of the normalized bar. Each slot is represented
-- by its actual operation space, evaluated in its specified stable range.
record Slot : Type₀ where
  field
    k d : ℕ
    window : suc d < suc k
  module R = Readers.InWindow k (suc d) window
  module O = One.InWindow k (suc d) window
  Index = R.Milnor.Exponents
  finite : isFinSet Index
  finite = isFinOrd→isFinSet O.order

Indices : L.List Slot → Type₀
Indices L.[] = Unit
Indices (s L.∷ ss) = Slot.Index s × Indices ss

finite : ∀ ss → isFinSet (Indices ss)
finite L.[] = isFinSetUnit
finite (s L.∷ ss) = isFinSet× (_ , Slot.finite s) (_ , finite ss)

Bar : L.List Slot → AbGroup ℓ-zero
Bar L.[] = Scalars
Bar (s L.∷ ss) = Slot.R.H s ⨂ Bar ss

coordinates : ∀ ss → AbGroupEquiv (Bar ss) (ΠAbGroup {X = Indices ss} (λ _ → Scalars))
coordinates L.[] .fst = isoToEquiv (iso (λ b _ → b) (λ f → f tt) (λ f → funExt λ { tt → refl }) (λ _ → refl))
coordinates L.[] .snd = makeIsGroupHom λ _ _ → refl
coordinates (s L.∷ ss) = Tensor.At.From.chart (Slot.Index s) (Indices ss) (Slot.finite s) (finite ss)
  (Slot.R.H s) (Bar ss) (Slot.R.chart s) (coordinates ss)

Input : L.List Slot → Type₀
Input L.[] = Unit
Input (s L.∷ ss) = Slot.R.H s .fst × Input ss
pure : ∀ ss → Input ss → Bar ss .fst
pure L.[] _ = true
pure (s L.∷ ss) (x , xs) = x ⊗ pure ss xs

entry : ∀ ss → Input ss → Indices ss → Bool
entry L.[] _ _ = true
entry (s L.∷ ss) (x , xs) (j , js) = Slot.R.M.raw s (Slot.R.label s
    (Cubical.Foundations.Isomorphism.Iso.fun (Slot.R.Milnor.iso s) j)) (Slot.R.t s) .fst x and entry ss xs js

reads : ∀ ss (xs : Input ss) (js : Indices ss) → coordinates ss .fst .fst (pure ss xs) js ≡ entry ss xs js
reads L.[] _ _ = refl
reads (s L.∷ ss) (x , xs) (j , js) = Tensor.At.From.on-pure (Slot.Index s) (Indices ss) (Slot.finite s) (finite ss)
  (Slot.R.H s) (Bar ss) (Slot.R.chart s) (coordinates ss) x (pure ss xs) j js
  ∙ cong₂ _and_ (Slot.R.coordinate s x j) (reads ss xs js)

module Multidegree (ss : L.List Slot) where
  module C = Dual.At (Indices ss) (finite ss)
  module D = C.From (Bar ss) (coordinates ss)
  basis : AbGroupEquiv C.D.S.Total (HomAbGroup (Bar ss) Scalars)
  basis = D.equivalence
  on-pure : ∀ j xs → basis .fst .fst (C.D.S.basis j .fst true) .fst (pure ss xs) ≡ entry ss xs j
  on-pure j xs = cong (λ h → h .fst (pure ss xs)) (D.on-generator j) ∙ reads ss xs j

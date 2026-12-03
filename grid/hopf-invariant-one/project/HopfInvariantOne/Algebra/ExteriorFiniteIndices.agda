{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorFiniteIndices where

-- All finite-exterior mask words and all natural count vectors of a
-- fixed total degree are finite types. Count vectors are obtained as
-- an actual retract of finite ordered atomic words, using the explicit
-- representative constructed in ExteriorWordCounts.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.FinSet
open import Cubical.Data.FinSet.Constructors using (isFinSetΣ; isFinSet≡; isFinSet×)
open import Cubical.Data.FinData.FinSet using (isFinSetFinData)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Relation.Nullary using (Discrete)
import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis as Squarefree
import HopfInvariantOne.Algebra.ExteriorSquarefreeProduct as Product
import HopfInvariantOne.Algebra.ExteriorNormalizedWords as Normal
import HopfInvariantOne.Algebra.ExteriorWordCounts as Counts

private
  finite-retract : {A B : Type₀} → isFinSet A → (r : A → B) → (s : B → A)
    → ((b : B) → r (s b) ≡ b) → isFinSet B
  finite-retract {A} {B} finiteA r s section = EquivPresIsFinSet (invEquiv equivalence) finiteFixed
    where
    Fixed : Type₀
    Fixed = Σ[ a ∈ A ] s (r a) ≡ a
    forward : B → Fixed
    forward b = s b , cong s (section b)
    backward : Fixed → B
    backward a = r (a .fst)
    roundtrip : (a : Fixed) → forward (backward a) ≡ a
    roundtrip a = Σ≡Prop (λ x → isFinSet→isSet finiteA _ _) (a .snd)
    equivalence : B ≃ Fixed
    equivalence = isoToEquiv (iso forward backward roundtrip section)
    finiteFixed : isFinSet Fixed
    finiteFixed = isFinSetΣ (A , finiteA) (λ a → _ , isFinSet≡ (A , finiteA) (s (r a)) a)

mask-finite : (n : ℕ) → isFinSet (Squarefree.Mask n)
mask-finite zero = isFinSetUnit
mask-finite (suc n) = isFinSet× (Bool , isFinSetBool) (Squarefree.Mask n , mask-finite n)

nonempty-finite : (n : ℕ) → isFinSet (Product.Nonempty n)
nonempty-finite n = isFinSetΣ (Squarefree.Mask n , mask-finite n)
  (λ m → _ , isFinSet≡ (Bool , isFinSetBool) (Product.isEmpty n m) false)

module Construction (n : ℕ) where
  module N = Normal.Construction n
  module V = Counts.Construction n

  normal-finite : (q : ℕ) → isFinSet (N.Word q)
  normal-finite zero = isFinSetUnit
  normal-finite (suc q) = isFinSet× (Product.Nonempty n , nonempty-finite n) (N.Word q , normal-finite q)

  atomic-finite : (q : ℕ) → isFinSet (V.W.Word q)
  atomic-finite zero = isFinSetUnit
  atomic-finite (suc q) = isFinSet× (Fin.Fin n , isFinSetFinData) (V.W.Word q , atomic-finite q)

  count-finite : (q : ℕ) → isFinSet (V.Index q)
  count-finite q = finite-retract (atomic-finite q) (V.countIndex q)
    (λ a → V.representative q a .fst) (V.represented-index q)

  abstract
    normal-discrete : (q : ℕ) → Discrete (N.Word q)
    normal-discrete q = isFinSet→Discrete (normal-finite q)

    count-discrete : (q : ℕ) → Discrete (V.Index q)
    count-discrete q = isFinSet→Discrete (count-finite q)

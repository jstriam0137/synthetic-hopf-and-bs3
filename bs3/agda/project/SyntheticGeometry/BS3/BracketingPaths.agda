{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.BracketingPaths where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat.Base
import Cubical.Data.Equality.Base as E
import Cubical.Data.Equality.Conversion as EC

private
  variable
    ℓ : Level

-- The inductive identity here is an ordinary fibrant type in safe Cubical
-- Agda. It has the following proved equivalence with Path; no strict type,
-- reflection, UIP or K is used. It lets ordinary path induction retain its
-- constructor computation in the finite associahedron certificate.
identity-path-equiv : {A : Type ℓ} {x y : A} → (x E.≡ y) ≃ (x ≡ y)
identity-path-equiv = isoToEquiv (invIso EC.PathIsoEq)

identity-comp-path : {A : Type ℓ} {x y z : A}
  (p : x E.≡ y) (q : y E.≡ z)
  → EC.eqToPath (p E.∙ q) ≡ EC.eqToPath p ∙ EC.eqToPath q
identity-comp-path E.refl q = lUnit (EC.eqToPath q)

data Tree : ℕ → ℕ → Type₀ where
  leaf : (i : ℕ) → Tree i (suc i)
  branch : {i j k : ℕ} → Tree i j → Tree j k → Tree i k

infixl 20 _•_
_•_ : {i j k : ℕ} → Tree i j → Tree j k → Tree i k
_•_ = branch

data Route : {i j : ℕ} → Tree i j → Tree i j → Type₀ where
  stay : {i j : ℕ} (a : Tree i j) → Route a a
  rotate : {i j k l : ℕ} (a : Tree i j) (b : Tree j k) (c : Tree k l)
    → Route (a • (b • c)) ((a • b) • c)
  before : {i j k : ℕ} (a : Tree i j) {b c : Tree j k}
    → Route b c → Route (a • b) (a • c)
  after : {i j k : ℕ} {a b : Tree i j} (c : Tree j k)
    → Route a b → Route (a • c) (b • c)
  back : {i j : ℕ} {a b : Tree i j} → Route a b → Route b a
  then-move : {i j : ℕ} {a b c : Tree i j} → Route a b → Route b c → Route a c

module Reading {A : Type ℓ} (v : ℕ → A) (edge : (i : ℕ) → v i E.≡ v (suc i)) where
  evaluate : {i j : ℕ} → Tree i j → v i E.≡ v j
  evaluate (leaf i) = edge i
  evaluate (branch a b) = evaluate a E.∙ evaluate b

  travel : {i j : ℕ} {a b : Tree i j} → Route a b → evaluate a E.≡ evaluate b
  travel (stay a) = E.refl
  travel (rotate a b c) = E.sym (E.assoc (evaluate a) (evaluate b) (evaluate c))
  travel (before a p) = E.ap (evaluate a E.∙_) (travel p)
  travel (after c p) = E.ap (E._∙ evaluate c) (travel p)
  travel (back p) = E.sym (travel p)
  travel (then-move p q) = travel p E.∙ travel q

  -- Explicit ordinary Cubical paths for the evaluated word and each
  -- elementary/iterated rebracketing of its inductive presentation.
  evaluate-path : {i j : ℕ} (t : Tree i j) → v i ≡ v j
  evaluate-path t = EC.eqToPath (evaluate t)

  travel-path : {i j : ℕ} {a b : Tree i j} (r : Route a b)
    → evaluate-path a ≡ evaluate-path b
  travel-path r = cong EC.eqToPath (EC.eqToPath (travel r))

  branch-path : {i j k : ℕ} (a : Tree i j) (b : Tree j k)
    → evaluate-path (a • b) ≡ evaluate-path a ∙ evaluate-path b
  branch-path a b = identity-comp-path (evaluate a) (evaluate b)

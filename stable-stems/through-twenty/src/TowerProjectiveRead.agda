{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module TowerProjectiveRead where

-- Two axes suffice. The coefficient is read after restriction
-- along the integral Bockstein of each real projective line.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; _and_)
open import Cubical.Data.Nat using (module PlusBis; ℕ; _≡ᵇ_; _+_; _∸_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.Geometry.ProjectivePairingDefinition using (pair)
open import HopfInvariantOne.Geometry.ProjectivePairingProductLaw using (law)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Algebra.ProjectiveCartanFunctionals as F
import HopfInvariantOne.Geometry.TaggedExternalRead as T
import HopfInvariantOne.Geometry.ProjectivePowerCoordinates as P
import HopfInvariantOne.Geometry.ProjectiveMonomialCartan as M
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan
open M using (single; append)

axis : ℕ → T.Read RP.X
axis d j = compGroupHom (P.observe 0 j tt) (T.left-gate (j ≡ᵇ d))

abstract
  one : (d j : ℕ) → fst (axis d j) (RP.gen j) ≡ (j ≡ᵇ d)
  one d j = cong (fst (T.left-gate (j ≡ᵇ d))) (P.self 0 j tt)
    ∙ on (j ≡ᵇ d)
    where
    on : (b : Bool) → b and true ≡ b
    on true = refl
    on false = refl

X = RP.X × RP.X
p : Bool → X → RP.X
p false = fst
p true = snd
module B = M.At X Bool p
module A = Cartan.Construction X

coordinate : ℕ → ℕ → T.Read X
coordinate m n = pair 0 RP.X (axis m) (axis n)
read : T.Read X → ℕ → ℕ → Bool
read ρ b c = B.read ρ (append (single false b) true c)

abstract
  entry : (m n b c : ℕ) → read (coordinate m n) b c ≡ ((b ≡ᵇ m) and (c ≡ᵇ n))
  entry m n b c = cong (T.read X (coordinate m n)) (sym (ΣPathP (PlusBis.+'≡+ b c , toPathP (sym (A.cupH⁺-source b c (B.leaf false b true) (B.leaf true c true))))))
    ∙ law 0 RP.X (axis m) (axis n) (b , RP.gen b) (c , RP.gen c)
    ∙ cong₂ _and_ (one m b) (one n c)

coeff : (m n : ℕ) → List ℕ → ℕ → ℕ → Bool
coeff m n [] b c = (b ≡ᵇ m) and (c ≡ᵇ n)
coeff m n (i ∷ w) b c = F.total i λ j → choose₂ c j and
  (choose₂ b (i ∸ j) and coeff m n w (b + (i ∸ j)) (c + j))

abstract
  product : (m n : ℕ) (w : List ℕ) (b c : ℕ) →
    read (B.word-read (coordinate m n) w) b c ≡ coeff m n w b c
  product m n [] b c = entry m n b c
  product m n (i ∷ w) b c =
    B.one-square (B.word-read (coordinate m n) w) i (append (single false b) true c)
      ∙ F.congruent i _ _ (λ j _ → cong (choose₂ c j and_)
        (cong (choose₂ b (i ∸ j) and_) (product m n w (b + (i ∸ j)) (c + j))))

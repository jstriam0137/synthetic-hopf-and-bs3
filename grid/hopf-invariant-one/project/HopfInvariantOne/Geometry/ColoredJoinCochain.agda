{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinCochain where

-- A parameter-dependent coefficient on any named cell defines an
-- actual relative map. The coefficient may depend on the whole tuple;
-- in particular it may be an EM representative on a total path family.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Empty as E using (⊥)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.Data.List.Base using ([]; _∷_)
import Cubical.Data.Sum.Base as S
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence using (Label; read)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps
import HopfInvariantOne.Geometry.CofiberCounit as C

Loops : ℕ → Pointed₀ → Pointed₀
Loops zero Z = Z
Loops (suc s) Z = Loops s (Ω Z)

module LiftCone (A : Sequence) (P : Type₀) (s : ℕ) (Z : Pointed₀)
  (q : P → Relative A s (Ω Z)) where
  module X = Add A P
  lift-track : Relative X.sequence (suc s) Z
  value lift-track (inl a) = pt Z
  value lift-track (inr p) = pt Z
  value lift-track (push (a , p) i) = value (q p) a i
  null lift-track (inl a) = refl
  null lift-track (inr p) = refl
  null lift-track (push (a , p) i) j = null (q p) a j i

coordinate : (ps : Colors) (s : ℕ) (u : Face ps s) (Z : Pointed₀) →
  (parameter ps s u → typ (Loops s Z)) → Relative (skeleton ps) s Z
coordinate (P ∷ ps) zero (S.inl u) Z φ = Keep.track (skeleton ps) P 0 Z (coordinate ps 0 u Z φ)
value (coordinate (P ∷ ps) zero (S.inr tt) Z φ) (inl a) = pt Z
value (coordinate (P ∷ ps) zero (S.inr tt) Z φ) (inr p) = φ p
value (coordinate (P ∷ ps) zero (S.inr tt) Z φ) (push (a , p) k) = E.rec {A = pt Z ≡ φ p} (zero-empty ps a) k
null (coordinate (P ∷ ps) zero (S.inr tt) Z φ) ()
coordinate (P ∷ ps) (suc s) (S.inl u) Z φ = Keep.track (skeleton ps) P (suc s) Z (coordinate ps (suc s) u Z φ)
coordinate (P ∷ ps) (suc s) (S.inr u) Z φ = LiftCone.lift-track (skeleton ps) P s Z (λ p → coordinate ps s u (Ω Z) (λ z → φ (z , p)))

-- An arbitrary iterated loop, written on the actual simplex disk.
universal : (s : ℕ) (Z : Pointed₀) → typ (Loops s Z) → Disk s → typ Z
universal zero Z h tt = h
universal (suc s) Z h (inl d) = pt Z
universal (suc s) Z h (inr tt) = pt Z
universal (suc s) Z h (push d i) = universal s (Ω Z) h d i

track : (s : ℕ) (Z : Pointed₀) (h : typ (Loops s Z)) (b : boundary (pair s)) →
  pt Z ≡ universal s Z h (into (pair s) b)
track zero Z h ()
track (suc s) Z h (inl d) = refl
track (suc s) Z h (inr (inl b)) = refl
track (suc s) Z h (inr (inr tt)) = refl
track (suc s) Z h (inr (push b k)) j = track s (Ω Z) h b j k
track (suc s) Z h (push b k) = refl

on-sphere : (s : ℕ) (Z : Pointed₀) → typ (Loops s Z) → cofib∙ (into (pair s)) →∙ Z
on-sphere s Z h = C.cofiber-extension∙ (into (pair s)) (pt Z) (universal s Z h) (track s Z h)

disk-value : (ps : Colors) (s : ℕ) (u : Face ps s) (Z : Pointed₀) (φ : parameter ps s u → typ (Loops s Z))
  (z : parameter ps s u) (d : Disk s) →
  value (coordinate ps s u Z φ) (cell ps s u z d) ≡ universal s Z (φ z) d
disk-value (P ∷ ps) zero (S.inl u) Z φ z d = disk-value ps zero u Z φ z d
disk-value (P ∷ ps) zero (S.inr tt) Z φ p tt = refl
disk-value (P ∷ ps) (suc s) (S.inl u) Z φ z d = disk-value ps (suc s) u Z φ z d
disk-value (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inl d) = refl
disk-value (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (inr tt) = refl
disk-value (P ∷ ps) (suc s) (S.inr u) Z φ (z , p) (push d k) j = disk-value ps s u (Ω Z) (λ z → φ (z , p)) z d j k

{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.AdmissibleFiberMaskWindow where

-- The actual old-space homogeneous polynomial labels are equivalent to
-- the homogeneous squarefree masks in the join, at every cutoff.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; zero-<suc)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Vec.Properties as VP
import Cubical.Data.FinData.Base as F
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
import HopfInvariantOne.Algebra.SquarefreeRectangles as R
import HopfInvariantOne.Algebra.AdmissibleBinaryWindow as Binary
import HopfInvariantOne.Serre.BorelFiniteCoordinates as B
import HopfInvariantOne.Serre.BorelAdmissibleFactors as Factors
import HopfInvariantOne.Serre.AdmissibleCobarHilbert as Hilbert

private
  computes : ∀ l (a : F.Fin l → ℕ) (m : Mask l) →
    weight (VP.FinVec→Vec (λ i → suc (a i))) m ≡ B.squarefree-weight l a (R.lookup l m)
  computes zero a tt = refl
  computes (suc l) a (false , m) = computes l (λ i → a (F.suc i)) m
  computes (suc l) a (true , m) = cong (suc (a F.zero) +_) (computes l (λ i → a (F.suc i)) m)

private
  section-iso : {M N : Type₀} (f : M → N) (g : N → M)
    (fg : ∀ n → f (g n) ≡ n) (gf : ∀ m → g (f m) ≡ m)
    (p : M → ℕ) (q : N → ℕ) (commutes : ∀ m → q (f m) ≡ p m) (t : ℕ) →
    (Σ[ n ∈ N ] q n ≡ t) ≃ (Σ[ m ∈ M ] p m ≡ t)
  section-iso f g fg gf p q commutes t = isoToEquiv (iso
    (λ v → g (v .fst) , sym (commutes (g (v .fst))) ∙ cong q (fg (v .fst)) ∙ v .snd)
    (λ v → f (v .fst) , commutes (v .fst) ∙ v .snd)
    (λ v → Σ≡Prop (λ _ → isSetℕ _ _) (gf (v .fst)))
    (λ v → Σ≡Prop (λ _ → isSetℕ _ _) (fg (v .fst))))

module At (k D : ℕ) where
  module A = Factors.At k D using (offset; count; fibre-degree)
  module G = Factors.At.G k D using (pack; unpack; unpack-pack; pack-unpack)
  module Old = Factors.At.B k D using (Rows; weight)
  module H = Hilbert.At k D using (weights)
  Slice : ℕ → Type₀
  Slice t = Σ[ m ∈ Mask A.count ] weight H.weights m ≡ t
  module In (t : ℕ) (le : t ≤ D) where
    module Q = Binary.At.In (suc k) D zero-<suc t le using (Slices; Mons; equivalence)
    rectangle-degree : (v : Old.Rows) → weight H.weights (G.pack v) ≡ Old.weight v
    rectangle-degree v = computes A.count A.offset (G.pack v) ∙ A.fibre-degree v
    masks : Slice t ≃ Q.Slices
    masks = section-iso G.pack G.unpack G.pack-unpack G.unpack-pack Old.weight (weight H.weights) rectangle-degree t
    monomials : Slice t ≃ Q.Mons
    monomials = compEquiv masks Q.equivalence

{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FullBinaryBoundary where

-- A cyclic James boundary is faithful on the binary part
-- if its full size is already forced by the preceding suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; _^_; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (isSetFin)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.TorsionTransfer using (Comm; Inverse)
open import StemThree.BoundTransfers using (fin-bound)
open import ThreeByThree using (send; Period)
open import BinaryAscent using (Lower)
open import BinaryBounds using (Image)
open import KernelLabels using (restricted)
import FullKernelCover
import CyclicPrimaryLine
open IsGroupHom

module At {G H V D : Group₀} (c : Comm G) (f : GroupHom G H)
  (i : GroupHom G V) (mono : (r : ℕ) → isMono (restricted c i r))
  (comm : Comm D) (d : GroupHom D V)
  (previous : (x : fst G) → isInKer f x → isInIm d (fst i x))
  (a b k : ℕ) (e : GroupEquiv (ℤGroup/ suc k) D)
  (eq : (2 + a) · suc b ≡ suc k) (odd : Inverse (suc b) 2)
  (m : ℕ) (u : Lower {G} (suc m · (2 + a)) c) (bound : Image (suc m) c f) where
  module L = CyclicPrimaryLine.With a b k e eq
  module M = L.At odd
  restricted-boundary = compGroupHom L.line d

  abstract
    monic : isMono restricted-boundary
    monic {x} {y} t = T.rec (isSetFin _ _) (λ { (r , family) →
      FullKernelCover.At.injective (restricted c f r) (restricted c i r) (mono r)
        m (2 + a) family (bound r) (fst restricted-boundary) isSetFin (fin-bound (2 + a))
        (λ z q → M.binary comm d r _ (send {n = 2 ^ r} i (fst z) (snd z))
          (previous (fst z) q)) x y t }) u

    detects : (r : ℕ) (x : fst D) → Period (2 ^ r) D x → isInKer d x →
      x ≡ GroupStr.1g (snd D)
    detects r x p h = let j , t = L.cover x (M.reduce r x p) in
      sym t ∙ cong (fst L.line) (monic (cong (fst d) t ∙ h
        ∙ sym (pres1 (snd restricted-boundary)))) ∙ pres1 (snd L.line)

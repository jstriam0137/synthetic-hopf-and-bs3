{-# OPTIONS --safe --cubical --lossy-unification #-}
module StemThree.MooreSquareReadout where

-- Candidate reusable detection step for two consecutive doublings.
-- No secondary operation or Adams product law is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; _+_; suc)
open import Cubical.Data.Nat.Properties using (+-suc; +-zero; isSetℕ)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
import HopfInvariantOne.Geometry.SphericalInitialLifts as Sphere
import HopfInvariantOne.Geometry.MooreFundamentalSquare as Moore

-- A loop of natural-number degree transports is uniquely the identity.
same-degree : {X : Pointed₀} {d : ℕ} (x : coHomRed d ℤ/2 X) (p : d ≡ d)
  → subst (λ q → coHomRed q ℤ/2 X) p x ≡ x
same-degree {X} {d} x p = cong (λ q → subst (λ e → coHomRed e ℤ/2 X) q x)
  (isSetℕ d d p refl) ∙ substRefl x

module At (k : ℕ) {A B : Pointed₀} (p : A →∙ B)
  (u : S₊∙ (2 + k) →∙ B) (v : S₊∙ (2 + k) →∙ A)
  (square : p ∘∙ v ≡ u ∘∙ Sphere.Initial.twice k) where
  n = 2 + k
  d = Sphere.Initial.twice k
  module C = Cof.PointedArrow p
  module M = Cof.PointedArrow d
  module S = Square.At d p v u (λ x → cong (λ z → z .fst x) (sym square))
  module E = LES.Sequence p ℤ/2 n
  module E′ = LES.Sequence d ℤ/2 n
  module G = AbGroupStr (coHomRedGr (n + 1) ℤ/2 C.Cofiber .snd)
  module G′ = AbGroupStr (coHomRedGr (n + 1) ℤ/2 M.Cofiber .snd)

  -- LES uses suc n whereas the positive Sq¹ API uses n+1.
  output-path : suc n ≡ n + 1
  output-path = sym (+-suc n 0 ∙ cong suc (+-zero n))
  raise : {X : Pointed₀} → coHomRed (suc n) ℤ/2 X → coHomRed (n + 1) ℤ/2 X
  raise {X} = subst (λ d → coHomRed d ℤ/2 X) output-path
  raise-zero : {X : Pointed₀} → raise {X} (0ₕ∙ (suc n)) ≡ 0ₕ∙ (n + 1)
  raise-zero = fromPathP (λ i → 0ₕ∙ (output-path i))
  connecting : coHomRed n ℤ/2 A → coHomRed (n + 1) ℤ/2 C.Cofiber
  connecting r = raise (E.connecting .fst r)
  connecting-square : (r : coHomRed n ℤ/2 A)
    → coHomFun∙ (n + 1) S.map (connecting r)
      ≡ raise (E′.connecting .fst (coHomFun∙ n v r))
  connecting-square r = sym (substCommSlice
      (λ d → coHomRed d ℤ/2 C.Cofiber) (λ d → coHomRed d ℤ/2 M.Cofiber)
      (λ d → coHomFun∙ d S.map) output-path (E.connecting .fst r))
    ∙ cong raise (S.In.connecting-square ℤ/2 n r)

  -- Cofiber maps preserve the codomain injection; this follows by
  -- the homogeneous-target lemma if pointed computation is opaque.
  detects : (a : coHomRed n ℤ/2 C.Cofiber) (r : coHomRed n ℤ/2 A)
    (extra : coHomRed (n + 1) ℤ/2 C.Cofiber)
    → connecting r ≡ G._+_ (Sq.SqRed⁺ n 1 a) extra
    → coHomFun∙ (n + 1) S.map extra ≡ 0ₕ∙ (n + 1)
    → ¬ (coHomFun∙ n u (coHomFun∙ n C.quotient a) ≡ 0ₕ∙ n)
    → ¬ (coHomFun∙ n v r ≡ 0ₕ∙ n)
  detects a r extra relation extra-zero nz null = Moore.At.detects k (coHomFun∙ n S.map a) bottom-nz square-zero
    where
    bottom-eq : coHomFun∙ n M.quotient (coHomFun∙ n S.map a) ≡ coHomFun∙ n u (coHomFun∙ n C.quotient a)
    bottom-eq = Exact.Functor.compose ℤ/2 n M.quotient S.map a
      ∙ Exact.Functor.homotopy ℤ/2 n (S.map ∘∙ M.quotient) (C.quotient ∘∙ u) (λ _ → refl) a
      ∙ sym (Exact.Functor.compose ℤ/2 n u C.quotient a)
    bottom-nz : ¬ (coHomFun∙ n M.quotient (coHomFun∙ n S.map a) ≡ 0ₕ∙ n)
    bottom-nz eq = nz (sym bottom-eq ∙ eq)
    pulled-relation : coHomFun∙ (n + 1) S.map (connecting r) ≡ Sq.SqRed⁺ n 1 (coHomFun∙ n S.map a)
    pulled-relation = cong (coHomFun∙ (n + 1) S.map) relation
      ∙ IsGroupHom.pres· (coHomHom∙ {G = ℤ/2} (n + 1) S.map .snd) (Sq.SqRed⁺ n 1 a) extra
      ∙ cong₂ G′._+_ (Sq.SqRed⁺-natural n 1 S.map a) extra-zero
      ∙ G′.+IdR _
    square-zero : Sq.SqRed⁺ n 1 (coHomFun∙ n S.map a) ≡ 0ₕ∙ (n + 1)
    square-zero = sym pulled-relation ∙ connecting-square r
      ∙ cong (λ x → raise (E′.connecting .fst x)) null
      ∙ cong raise (IsGroupHom.pres1 (E′.connecting .snd)) ∙ raise-zero

  -- A convenient equivalent interface when the complete relation has
  -- already been reduced on the two-cell Moore cone.
  detects-pulled : (a : coHomRed n ℤ/2 C.Cofiber) (r : coHomRed n ℤ/2 A)
    → coHomFun∙ (n + 1) S.map (connecting r)
      ≡ Sq.SqRed⁺ n 1 (coHomFun∙ n S.map a)
    → ¬ (coHomFun∙ n u (coHomFun∙ n C.quotient a) ≡ 0ₕ∙ n)
    → ¬ (coHomFun∙ n v r ≡ 0ₕ∙ n)
  detects-pulled a r relation nz null = Moore.At.detects k (coHomFun∙ n S.map a) bottom-nz square-zero
    where
    bottom-eq : coHomFun∙ n M.quotient (coHomFun∙ n S.map a)
      ≡ coHomFun∙ n u (coHomFun∙ n C.quotient a)
    bottom-eq = Exact.Functor.compose ℤ/2 n M.quotient S.map a
      ∙ Exact.Functor.homotopy ℤ/2 n (S.map ∘∙ M.quotient) (C.quotient ∘∙ u) (λ _ → refl) a
      ∙ sym (Exact.Functor.compose ℤ/2 n u C.quotient a)
    bottom-nz : ¬ (coHomFun∙ n M.quotient (coHomFun∙ n S.map a) ≡ 0ₕ∙ n)
    bottom-nz eq = nz (sym bottom-eq ∙ eq)
    square-zero : Sq.SqRed⁺ n 1 (coHomFun∙ n S.map a) ≡ 0ₕ∙ (n + 1)
    square-zero = sym relation ∙ connecting-square r
      ∙ cong (λ x → raise (E′.connecting .fst x)) null
      ∙ cong raise (IsGroupHom.pres1 (E′.connecting .snd)) ∙ raise-zero

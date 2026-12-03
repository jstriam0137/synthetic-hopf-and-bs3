{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveTripleTensor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis; isSetℕ)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.FinData.Properties as FP
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom; compGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; coHomGr; 0ₕ)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.AugmentedTensorContraction as Scalar
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf as Ring
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectiveExternalCupTensor as T
import HopfInvariantOne.Geometry.ProjectiveTensorCoordinate as Coord
import HopfInvariantOne.Geometry.ProjectiveCupDegrees as Deg
import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives as B
import HopfInvariantOne.Geometry.Degree32ProjectiveProductExpansion as V
open import HopfInvariantOne.Algebra.Degree32ProjectiveProbeTable using (Exponents)
open PlusBis

open import HopfInvariantOne.Geometry.ProjectiveTripleCupGeometry using (Pair; module X; module Y; triple; move-left)

module At (d : ℕ) where
  module J = Deg.At d using (Labels; p; q; degree)
  module U = Coord.At Pair d using (cell; coord; agrees; same; other)
  module L (j : J.Labels) = Coord.At RP.X (J.p j) using (cell; coord; agrees; same; other)
  module Lbl (j : J.Labels) = Deg.At (J.p j) using (Labels; p; q; degree)
  Ix = Σ[ j ∈ J.Labels ] Lbl.Labels j
  exponents : Ix → Exponents
  exponents (j , k) = J.q j , Lbl.q j k , Lbl.p j k
  degree+ : (j : J.Labels) → J.p j + J.q j ≡ d
  degree+ j = sym (+'≡+ (J.p j) (J.q j)) ∙ J.degree j
  inner+ : (j : J.Labels) (k : Lbl.Labels j) → Lbl.p j k + Lbl.q j k ≡ J.p j
  inner+ j k = sym (+'≡+ (Lbl.p j k) (Lbl.q j k)) ∙ Lbl.degree j k
  basis : Ix → X.H d
  basis (j , k) = U.cell j (L.cell j k (RP.gen (Lbl.p j k)))

  named : (i : Ix) (w : V.degree (exponents i) ≡ d) →
    subst X.H w (V.P.realize (V.monomial (exponents i))) ≡ basis i
  named (j , k) w = cong (subst X.H w) (triple a b c)
    ∙ cong (λ u → subst X.H u product-class) (isSetℕ _ _ w (cong (_+ a) v ∙ e))
    ∙ substComposite X.H (cong (_+ a) v) e product-class
    ∙ cong (subst X.H e) (move-left v a (Y.cross c b (RP.gen c)))
    ∙ U.agrees j e (subst Y.H v (Y.cross c b (RP.gen c)))
    ∙ cong (U.cell j) (L.agrees j k v (RP.gen c))
    where
    a = J.q j
    b = Lbl.q j k
    c = Lbl.p j k
    v = inner+ j k
    e = degree+ j
    product-class : X.H ((c + b) + a)
    product-class = X.cross (c + b) a (Y.cross c b (RP.gen c))

  private
    read-rp : (n : ℕ) → AbGroupHom (coHomGr n ℤ/2 RP.X) Scalar.Scalars
    read-rp n = GroupEquiv→GroupHom (compGroupEquiv (GroupIso→GroupEquiv (Ring.HⁿRP∞≅ℤ/2 n)) Bits.binary)
    after : (i : Ix) → AbGroupHom (coHomGr (J.p (i .fst)) ℤ/2 Pair) Scalar.Scalars
    after (j , k) = compGroupHom (L.coord j k) (read-rp (Lbl.p j k))
  observe : (i : Ix) → AbGroupHom (coHomGr d ℤ/2 V.Product) Scalar.Scalars
  observe i = compGroupHom (U.coord (i .fst)) (after i)

  self : (i : Ix) → observe i .fst (basis i) ≡ true
  self (j , k) = cong (after (j , k) .fst) (U.same j h)
    ∙ cong (read-rp n .fst) (L.same j k (RP.gen n))
    ∙ B.reads n true
    where
    n = Lbl.p j k
    h = L.cell j k (RP.gen n)

  private
    wrong-inner : (j : J.Labels) (k l : Lbl.Labels j) → (l ≡ k → ⊥) → observe (j , k) .fst (basis (j , l)) ≡ false
    wrong-inner j k l ne = cong (after (j , k) .fst) (U.same j h)
      ∙ cong (read-rp (Lbl.p j k) .fst) (L.other j l k ne b)
      ∙ IsGroupHom.pres1 (read-rp (Lbl.p j k) .snd)
      where
      b = RP.gen (Lbl.p j l)
      h = L.cell j l b
    unequal-inner : (u : Ix) (j : J.Labels) (e : j ≡ u .fst) (l : Lbl.Labels j) →
      ((j , l) ≡ u → ⊥) → observe u .fst (basis (j , l)) ≡ false
    unequal-inner u j e l = J-refl-proof j e l
      where
      J-refl-proof : (j : J.Labels) (e : j ≡ u .fst) (l : Lbl.Labels j) →
        ((j , l) ≡ u → ⊥) → observe u .fst (basis (j , l)) ≡ false
      J-refl-proof j e = J (λ j w → (l : Lbl.Labels j) → ((j , l) ≡ u → ⊥) → observe u .fst (basis (j , l)) ≡ false)
        (λ l ne → wrong-inner (u .fst) (u .snd) l (λ p → ne (cong (u .fst ,_) p))) (sym e)

  different : (u i : Ix) → (i ≡ u → ⊥) → observe u .fst (basis i) ≡ false
  different u (j , l) ne with FP.discreteFin j (u .fst)
  ... | yes e = unequal-inner u j e l ne
  ... | no e = cong (after u .fst) (U.other j (u .fst) e h)
    ∙ IsGroupHom.pres1 (after u .snd)
    where h = L.cell j l (RP.gen (Lbl.p j l))

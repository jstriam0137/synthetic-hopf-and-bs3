{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectivePowerCoordinates where

-- A cohomology coordinate for every monomial of a positive finite
-- projective product. Each successive axis is the actual inverse
-- external-cup incidence with a specified projective generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; module PlusBis)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_; curryIso)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.FinData.Properties as FP
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; GroupIso→GroupEquiv; compGroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Algebra.AugmentedTensorContraction as Scalar
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf as Ring
import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives as Gen
import HopfInvariantOne.Geometry.ProjectiveCupDegrees as Degrees
import HopfInvariantOne.Geometry.ProjectiveTensorCoordinate as Coord
import HopfInvariantOne.Geometry.ProjectiveExternalCupKunneth as K
import HopfInvariantOne.Geometry.ProjectiveExternalCupTensor as T
module D = Degrees.At using (Labels; p; q; degree)

-- The index r describes r+1 projective factors.
Product : ℕ → Type₀
Product zero = RP.X
Product (suc r) = Product r × RP.X
Index : ℕ → ℕ → Type₀
Index zero d = Unit
Index (suc r) d = Σ[ j ∈ D.Labels d ] Index r (D.p d j)
H : ℕ → ℕ → Type₀
H r d = coHom d ℤ/2 (Product r)

coordinates : (r d : ℕ) → H r d ≃ (Index r d → Bool)
coordinates zero d = compEquiv (Gen.coordinate d) (isoToEquiv (iso (λ b _ → b) (λ f → f tt) (λ _ → refl) (λ _ → refl)))
coordinates (suc r) d = compEquiv (invEquiv (K.At.Over.kunneth d (Product r) .fst))
  (compEquiv (equivΠCod (λ j → coordinates r (D.p d j))) (isoToEquiv (invIso curryIso)))

basis : (r d : ℕ) → Index r d → H r d
basis zero d i = RP.gen d
basis (suc r) d (j , i) = Coord.At.cell (Product r) d j (basis r (D.p d j) i)

external : ∀ r d (j : D.Labels d) (i : Index r (D.p d j)) →
  subst (H (suc r)) (sym (PlusBis.+'≡+ (D.p d j) (D.q d j)) ∙ D.degree d j)
    (T.At.cross (Product r) (D.p d j) (D.q d j) (basis r (D.p d j) i)) ≡ basis (suc r) d (j , i)
external r d j i = Coord.At.agrees (Product r) d j _ _

observe : (r d : ℕ) → Index r d → AbGroupHom (coHomGr d ℤ/2 (Product r)) Scalar.Scalars
observe zero d i = GroupEquiv→GroupHom (compGroupEquiv (GroupIso→GroupEquiv (Ring.HⁿRP∞≅ℤ/2 d)) Bits.binary)
observe (suc r) d (j , i) = compGroupHom (Coord.At.coord (Product r) d j) (observe r (D.p d j) i)

self : (r d : ℕ) (i : Index r d) → observe r d i .fst (basis r d i) ≡ true
self zero d i = Gen.reads d true
self (suc r) d (j , i) = cong (observe r (D.p d j) i .fst) (Coord.At.same (Product r) d j _) ∙ self r (D.p d j) i

different : (r d : ℕ) (u i : Index r d) → (i ≡ u → ⊥) → observe r d u .fst (basis r d i) ≡ false
different zero d u i ne = Cubical.Data.Empty.rec (ne refl)
different (suc r) d (k , b) (j , a) ne with FP.discreteFin k j
... | no e = cong (observe r (D.p d k) b .fst) (Coord.At.other (Product r) d j k (λ h → e (sym h)) _)
  ∙ IsGroupHom.pres1 (observe r (D.p d k) b .snd)
... | yes e = J (λ j _ → (a : Index r (D.p d j)) → ((j , a) ≡ (k , b) → ⊥) →
    observe (suc r) d (k , b) .fst (basis (suc r) d (j , a)) ≡ false)
    (λ a ne → cong (observe r (D.p d k) b .fst) (Coord.At.same (Product r) d k _)
      ∙ different r (D.p d k) b a (λ p → ne (cong (k ,_) p))) e a ne

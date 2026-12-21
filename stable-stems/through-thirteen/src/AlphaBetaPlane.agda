{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AlphaBetaPlane where

-- Two axes in the quaternionic decomposition yield a marked
-- ℤ/3 × ℤ/3 subgroup. Suspension coequalizes the two generators.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom; GroupEquiv; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.TripledStem using (q; chart)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (send; Period)
open import AlphaBetaRise using (module Four; module ThreeAxis; three-injective; product; first; first-three)
open import AlphaBetaProjection using (hopf; on-hopf; post)
open import AlphaBetaFive using (second; on-first)
open import FiveSuspensionReflection using (module Degree)
open Degree 16 using (G; E₄)
import UnstableQuaternion as Q
import TenthComplete as Ten
import BetaSeven as Seven
import CyclicTests
open IsGroupHom

module Split = Q.Given q chart 15
module SevenAxis = Generated Split.B Seven.β₁ 2 Seven.three
domain = DirProd (ℤGroup/ 3) (ℤGroup/ 3)

private
  module X = GroupStr (snd Four.A)
  module Y = GroupStr (snd G)
  module P = GroupTheory Four.A
  module R = Torsion Four.A (π'-comm 15 {A = S₊∙ 4}) 3
  module S = GroupStr (snd Split.B)
  module D = GroupStr (snd Four.D₃)
  module Test = CyclicTests.Test 2 (1 , tt) (1 , tt)
  pair : GroupHom domain (DirProd Split.B Four.D₃)
  fst pair (i , j) = SevenAxis.map i , ThreeAxis.map j
  snd pair = makeIsGroupHom λ { (i , j) (k , l) → ≡-×
    (pres· (snd SevenAxis.hom) i k) (pres· (snd ThreeAxis.hom) j l) }

  abstract
    beta-live : ¬ (Seven.β₁ ≡ 1π' 17)
    beta-live p = Ten.nonzero (transport Seven.criterion p)

    seven-injective : isMono SevenAxis.hom
    seven-injective = Test.For.mono tt SevenAxis.hom nz nz
      where
      nz : ¬ (pos 1 ℤ[ Split.B ]· Seven.β₁ ≡ S.1g)
      nz z = beta-live (sym (S.·IdR Seven.β₁) ∙ z)

    independent : (b d : fst (DirProd Split.B Four.D₃)) →
      fst (fst Split.splitting) b ≡ fst (fst Split.splitting) d → b ≡ d
    independent b d p = let e = fst Split.splitting in
      sym (retEq e b) ∙ cong (invEq e) p ∙ retEq e d

plane : GroupHom domain Four.A
plane = compGroupHom pair (GroupEquiv→GroupHom Split.splitting)

abstract
  mono : isMono plane
  mono {i , j} {k , l} p = ≡-× (seven-injective {i} {k} (cong fst t))
    (three-injective {j} {l} (cong snd t))
    where
    t : Path (fst (DirProd Split.B Four.D₃))
      (SevenAxis.map i , ThreeAxis.map j) (SevenAxis.map k , ThreeAxis.map l)
    t = independent (SevenAxis.map i , ThreeAxis.map j) (SevenAxis.map k , ThreeAxis.map l) p

  distinct : ¬ (first ≡ hopf)
  distinct p = beta-live (cong fst (independent (Seven.β₁ , 1π' 16) (1π' 17 , product)
    (Split.formula Seven.β₁ (1π' 16) ∙ cong (hopf X.·_) (pres1 (snd Four.E))
      ∙ X.·IdR hopf ∙ sym p ∙ sym (X.·IdL first)
      ∙ cong (X._· first) (sym (pres1 (snd post)))
      ∙ sym (Split.formula (1π' 17) product))))

difference : fst Four.A
difference = first X.· X.inv hopf

abstract
  three : Period 3 Four.A difference
  three = pres· (snd R.scale) first (X.inv hopf) ∙ cong₂ X._·_ first-three
    (presinv (snd R.scale) hopf ∙ cong X.inv (send {n = 3} post Seven.β₁ Seven.three)
      ∙ P.inv1g) ∙ X.·IdR X.1g

  nonzero : ¬ (difference ≡ 1π' 17)
  nonzero z = distinct (sym (X.·IdR first) ∙ cong (first X.·_)
    (sym (X.·InvL hopf)) ∙ X.·Assoc first (X.inv hopf) hopf ∙ cong (X._· hopf) z ∙ X.·IdL hopf)

  kernel : isInKer E₄ difference
  kernel = pres· (snd E₄) first (X.inv hopf) ∙ cong₂ Y._·_ on-first
    (presinv (snd E₄) hopf ∙ cong Y.inv on-hopf) ∙ Y.·InvR second

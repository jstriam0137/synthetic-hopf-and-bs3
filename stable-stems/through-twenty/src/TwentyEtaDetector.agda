{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyEtaDetector where

-- On π₂₇(S¹⁰) measure η² and ν. The first detector sees the
-- suspension from S³ that gives 4ξ, the second is evaluated
-- after stabilization. They suffice for the right Toda ambiguity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; invEquiv; compEquiv; idEquiv; _≃_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (≃-×; _×_)
open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import SuspendedEtaChain using (η₃)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate; raise; module Post)
open import JoinInterchange using (normalize-many)
open ST using (∣_∣₂)
open IsGroupHom

open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)

open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Foundations.Isomorphism using (idIso; isoToEquiv; invIso; compIso)
open import Cubical.Data.Sigma using (prodIso)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Relation.Nullary using (¬_)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import BinaryFlagChart using (Triple)
open import LowProducts using (η; η²; ν)
open import SeventeenTen using (twenty-seven-ten)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SuspensionThrough using (split)
import SeventeenSuspension as S
import NineteenThirdDetection as Detect
import NineteenRhoLift
import IndexedSuspensions as I

Y = π'Gr 26 (S₊∙ 10)
A = π'Gr 26 (S₊∙ 8)
B = π'Gr 27 (S₊∙ 9)
read = π'∘∙Hom 26 (η² 4)
E₈ = iterate 26 7 1
f = compGroupHom read E₈
rise = iterate 26 6 39
post = π'∘∙Hom 26 (ν 2)
g = compGroupHom post rise

private
  labels : fst Triple ≃ Fin 8
  labels = isoToEquiv (compIso (prodIso idIso (Iso-Fin×Fin-Fin· {2} {2}))
    (Iso-Fin×Fin-Fin· {2} {4}))
  up = iterate 27 8 37
  from-three = iterate 19 2 7
  a = Detect.M.square
  abstract
    square : raise 4 2 5 a ≡ η² 4
    square = I.Maps.unpack 9 7 _ _ (I.combine 4 2 1 4 a)
      ∙ cong (raise 5 3 4) (suspend-composite-at 3 4 (η 0) (η 1))

    compare : (v : fst S.G) →
      fst (iterate 21 2 43) (fst Detect.post v) ≡ fst up (fst f (fst from-three v))
    compare v = I.Classes.unpack 64 45 _ _ (split 21 2 6 37 (fst Detect.post v))
      ∙ cong (fst up) (I.Classes.unpack 27 8 _ _ (split 21 2 5 1 (fst Detect.post v))
        ∙ cong (fst E₈) (Post.natural 21 4 2 a 5 (fst S.E² v)
          ∙ cong (λ u → fst (π'∘∙Hom 26 u) (fst (iterate 21 4 5) (fst S.E² v))) square
          ∙ cong (fst read) (sym (I.Classes.unpack 26 9 _ _ (split 19 2 2 5 v)))))

abstract
  small : Bound 8 (fst Y)
  small = equivalence-bound (compEquiv (invEquiv labels) (fst twenty-seven-ten)) (fin-bound 8)

  hit : T.∥ Σ[ x ∈ fst Y ] ¬ isInKer f x ∥₁
  hit = T.map (λ { (v , t) → fst from-three v , λ p → Detect.live
    (sym t ∙ compare v ∙ cong (fst up) p ∙ pres1 (snd up)) })
    (Detect.hit NineteenRhoLift.exists)

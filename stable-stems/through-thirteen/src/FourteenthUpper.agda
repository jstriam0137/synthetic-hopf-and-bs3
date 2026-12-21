{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourteenthUpper where

-- Two factors of two suffice for the passage from S⁶ to the
-- stable image of triples. The first is the surviving James
-- coordinate, the second is the octonionic square.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import FourteenthDescent using (Stable)
open import FourteenthOctonion using (A₇; from-seven)
open import SevenRestriction using (encode; u; one; letter)
open import SevenFibreHopf using (H)
open import SuspensionComposition using (iterate; module Post)
open import EighthClassification using (C₂; Klein; eighth-stem)
import JamesCupLift
private module Cup = JamesCupLift.At 4
open IsGroupHom
open ST using (∣_∣₂)

open import Cubical.Data.Nat.Base using (ℕ) renaming (_·_ to _*_)
open import Cubical.Algebra.Group.Morphisms using (Ker)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
open import StemThree.FiniteFamilyBound using (ImageBound; image-via; isPropImageBound; precompose-surjection)
open import StemThree.BoundTransfers using (image-precompose; image-two-candidates; fin-bound)
open import StemThree.GroupImageBound using (extension; kernel-read)
open import StemThree.TwoPrimaryReadout using (multiply)
open import FourteenthDescent using (A₈; from-eight)
open import FourteenthJamesImage using (from-six)
open import FourteenthSixDescent using (A₆; E₆)
open import FourteenthFiveDescent using (E₅)
import SixJames
import FourteenthSixComplete as Complete
import FourteenthSixAxis as Axis₆
import FourteenthSixDescent as Six
import FourteenthOctonion as Oct
import FourteenthSevenDescent as Seven
import FourteenthJamesImage as J
import DeltaWhitehead
import OctonionicSplitting
import MarkedSigmaSquare as Square
import StemSeven.TorsionTransfer as Transfer
import KappaIndependence as K
import Cubical.Data.Sum.Base as Sum

from-five = compGroupHom E₅ from-six
private
  module A = GroupStr (snd Stable)
  triple = Transfer.Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 3
  split = invGroupEquiv (OctonionicSplitting.splitting 20)
  top : GroupHom A₈ Stable
  top = compGroupHom (GroupEquiv→GroupHom split)
    (compGroupHom (fst , makeIsGroupHom (λ _ _ → refl)) Oct.top)

  abstract
    two : ImageBound 2 (fst top)
    two = image-two-candidates (fst top) A.1g Square.value λ x →
      T.∣ Oct.binary (fst (fst (fst split) x)) ∣₁

    lower : (x : fst A₈) → isInKer top x → isInIm from-seven (fst from-eight x)
    lower x p = T.∣ snd (fst (fst split) x) , sym (Oct.coordinates x
      ∙ cong (A._· fst from-seven (snd (fst (fst split) x))) p ∙ A.·IdL _) ∣₁

module Along {Y : Group₀} (f : GroupHom Stable Y) where
  read₇ = compGroupHom from-seven f
  read₈ = compGroupHom from-eight f

  abstract
    eight : (m : ℕ) → ImageBound m (fst read₇) → ImageBound (2 * m) (fst f)
    eight m b = precompose-surjection (fst f) (fst from-eight) DeltaWhitehead.onto
      (extension read₈ top {m = 2} {n = m} two
        (image-via (kernel-read read₈ top) (fst read₇)
          (λ { (v , t) → T.map (λ { (x , q) → x , cong (fst f) q }) (lower v t) }) b))

  module Via (r : GroupHom Stable Y)
    (on-three : (x : fst Stable) → fst r (fst triple x) ≡ fst f x) where
    read₆ = compGroupHom from-six r

    module At (h : Cup.James) (p : Cup.Agreement encode u h) where
      module L = J.At h p
      abstract
        seven : (m : ℕ) → ImageBound m (fst read₆) → ImageBound (2 * m) (fst read₇)
        seven m b = extension read₇ L.read {m = 2} {n = m}
          (image-precompose (λ x → x) L.bit (fin-bound 2))
          (image-via (kernel-read read₇ L.read) (fst read₆) (λ { (x , q) →
            T.map (λ { (z , t) → z , cong (fst r) t ∙ on-three (fst from-seven x) })
              (L.descend x q) }) b)

    abstract
      bound : (m : ℕ) → ImageBound m (fst read₆) → ImageBound (2 * (2 * m)) (fst f)
      bound m b = eight (2 * m) (T.rec (isPropImageBound (2 * m) (fst read₇))
        (λ { (h , p) → At.seven h p m b }) (Cup.extension encode one u letter))

abstract
  triples : (m : ℕ) → ImageBound m (fst from-six) → ImageBound (2 * (2 * m)) (fst triple)
  triples = Along.Via.bound triple idGroupHom (λ _ → refl)

  residues : (m : ℕ) → ImageBound m (fst (compGroupHom from-six K.projection)) →
    ImageBound (2 * (2 * m)) (fst K.projection)
  residues = Along.Via.bound K.projection K.projection (λ x →
    homPresℤ· K.projection x (pos 3)
      ∙ cong (fst K.projection x R.·_) (cong (fst K.projection x R.·_) (R.·IdR _) ∙ R.·InvR _)
      ∙ R.·IdR _)
    where module R = GroupStr (snd K.residues)

private
  scale = Transfer.Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 6
  abstract
    erased : isInKer scale Square.value
    erased = multiply Stable Square.value 3 2
      ∙ cong (pos 3 ℤ[ Stable ]·_) Square.twice-σ² ∙ rUnitℤ· Stable (pos 3)

    reach : (x : fst Stable) → Oct.Covered x → isInIm from-six (fst scale x)
    reach x (y , p) = T.map (λ { (v , t) → v , cong (fst from-seven) t
      ∙ homPresℤ· from-seven y (pos 6) ∙ sym (Sum.rec (cong (fst scale))
        (λ q → cong (fst scale) q ∙ pres· (snd scale) Square.value (fst from-seven y)
          ∙ cong (A._· fst scale (fst from-seven y)) erased ∙ A.·IdL _) p) }) (Six.six y)

abstract
  six : (x : fst Stable) → isInIm from-six (pos 6 ℤ[ Stable ]· x)
  six x = T.rec T.squash₁ (reach x) (Seven.cover x)

  -- Both James coordinates on S⁶ have stably trivial lifts.
  descend-six : (v : fst A₆) → isInIm from-five (fst from-six v)
  descend-six v = T.rec T.squash₁ (λ { (h , p) →
    Complete.descent h p T.∣ Axis₆.axis , Axis₆.At.detected h p , Axis₆.killed ∣₁ v })
    SixJames.extension

  six-from-five : (x : fst Stable) → isInIm from-five (pos 6 ℤ[ Stable ]· x)
  six-from-five x = T.rec T.squash₁ (λ { (y , p) → subst (isInIm from-five) p
    (descend-six y) }) (six x)

  reduce : {Y : Group₀} (f : GroupHom Stable Y) (m : ℕ) →
    ImageBound m (fst (compGroupHom from-five f)) →
    ImageBound m (fst (compGroupHom from-six f))
  reduce f m = image-via (fst (compGroupHom from-six f)) (fst (compGroupHom from-five f))
    (λ y → T.map (λ { (v , t) → v , cong (fst f) t }) (descend-six y))

  triples-from-five : (m : ℕ) → ImageBound m (fst from-five) →
    ImageBound (2 * (2 * m)) (pos 3 ℤ[ Stable ]·_)
  triples-from-five m b = triples m (reduce idGroupHom m b)

  residues-from-five : (m : ℕ) → ImageBound m (fst (compGroupHom from-five K.projection)) →
    ImageBound (2 * (2 * m)) (fst K.projection)
  residues-from-five m b = residues m (reduce K.projection m b)

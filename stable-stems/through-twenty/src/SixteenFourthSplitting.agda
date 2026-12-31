{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenFourthSplitting where

-- E₄ kills the whole binary summand coming from π₂₀(S⁷).
-- The other summand is the suspension from S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq; secEq)
import Cubical.Data.Sum.Base as Sum
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×; _×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import PrimeTransfer using (Reduced)
open import UnstableClient using (quaternionic)
open import ThirteenSeven using (A₇; stabilize; two)
open import ThirteenJames using (Stable)
open import ThirteenComplete using (module Base)
open import ThirteenBinary using (δν²; kernel)
open import SixteenMuSigma using (G)
open import SixteenQuaternionicAxis using (A₄; A₅; E₃; E₄; z; post; killed)
import DeltaNuSquare
open IsGroupHom

P = DirProd A₇ G
E² = compGroupHom E₃ E₄
private
  module A = GroupStr (snd A₄)
  module B = GroupStr (snd A₅)
  e = quaternionic 18
  i = GroupEquiv→GroupHom e
  r = GroupEquiv→GroupHom (invGroupEquiv e)
  abstract
    right : (x : fst G) → fst i (1π' 20 , x) ≡ fst E₃ x
    right x = cong (A._· fst E₃ x) (pres1 (snd post)) ∙ A.·IdL _

    left : fst i (δν² , 1π' 19) ≡ z
    left = cong (z A.·_) (pres1 (snd E₃)) ∙ A.·IdR _

    cancel : (x : fst A₇) → Period 4 A₇ x → isInKer stabilize x
    cancel x p = sym (snd (inverse 3 4 1 1 refl) Stable (fst stabilize x)
      (Chart.period 2 Stable Base.chart _))
      ∙ GroupStr.·IdR (snd Stable) _ ∙ send {n = 4} stabilize x p

    drop : (x : fst A₇) → Period 2 A₇ x → isInKer E₄ (fst post x)
    drop x p = T.rec (ST.squash₂ _ _) (Sum.rec
      (λ a → cong (fst E₄) (cong (fst post) a ∙ pres1 (snd post)) ∙ pres1 (snd E₄))
      (λ a → cong (fst E₄) (cong (fst post) a) ∙ killed))
      (kernel x (cancel x (multiply A₇ x 2 2 ∙ cong (pos 2 ℤ[ A₇ ]·_) p ∙ rUnitℤ· A₇ (pos 2))))

abstract
  nonzero : ¬ (z ≡ 1π' 20)
  nonzero t = DeltaNuSquare.nonzero (cong fst (sym (retEq (fst e) (δν² , 1π' 19))
    ∙ cong (fst r) (left ∙ t) ∙ pres1 (snd r)))

  mono : isMono E₃
  mono {x} {y} t = cong snd (sym (retEq (fst e) (1π' 20 , x))
    ∙ cong (fst r) (right x ∙ t ∙ sym (right y)) ∙ retEq (fst e) (1π' 20 , y))

  separate : (x : fst G) → ¬ (fst E₃ x ≡ z)
  separate x t = DeltaNuSquare.nonzero (cong fst (sym (retEq (fst e) (δν² , 1π' 19))
    ∙ cong (fst r) (left ∙ sym t ∙ sym (right x)) ∙ retEq (fst e) (1π' 20 , x)))

  reduced : Reduced 2 G → Reduced 2 A₄
  reduced small x t = cong (pos 2 ℤ[ A₄ ]·_) (sym (secEq (fst e) x))
    ∙ send {n = 2} i (fst r x)
      (≡-× (two _ (cancel _ (cong fst q))) (small _ (sym (multiply G _ 2 2) ∙ cong snd q)))
    where
    q : Period 4 P (fst r x)
    q = send {n = 4} r x (multiply A₄ x 2 2 ∙ t)

  factor : (x : fst A₄) → Period 2 A₄ x →
    Σ[ u ∈ fst G ] (Period 2 G u) × (fst E² u ≡ fst E₄ x)
  factor x p = snd (fst r x) , cong snd q , sym
    (cong (fst E₄) (sym (secEq (fst e) x)) ∙ pres· (snd E₄) (fst post (fst (fst r x)))
      (fst E₃ (snd (fst r x))) ∙ cong (B._· fst E² (snd (fst r x)))
        (drop (fst (fst r x)) (cong fst q)) ∙ B.·IdL _)
    where
    q : Period 2 P (fst r x)
    q = send {n = 2} r x p

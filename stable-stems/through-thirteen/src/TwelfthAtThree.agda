{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthAtThree where

-- The extra seventh-sphere bit and the two composites through S⁶
-- exhaust the kernel on elements killed by four.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.BoundExhaustion using (exhausts)
open import ThreeByThree using (send; Period)
open import UnstableClient using (quaternionic)
open import TwelfthBinary using (D)
open import TwelfthFourthTest using (A; E; module Values)
open import TwelfthQuaternionicTest using (B; E₃; post; read; first; on-susp; C)
open import TwelfthThreeAxes using (axes; mono; two)
open import TwelfthThreePeriod using (on-three)
open import TwelfthThirdBound using (Kernel; bound)
import TwelfthFiveChart as Five
import SevenClassification as Seven
import SevenLiftDeath
import SeventhDetection as Low
import MuClassification as M
import SixClassification as Six
import SplitKernel
open IsGroupHom

private
  e = fst (quaternionic 14)
  f = GroupEquiv→GroupHom (quaternionic 14)
  module X = GroupStr (snd A)
  module Y = GroupStr (snd C)

  module With (c : M.Candidate) where
    chart = M.Charts.twelve-three (fst (M.with-representative c))
    seven = Seven.at-seven c
    bit : fst M.C₂ → fst B
    bit u = fst (fst seven) (GroupStr.1g (snd Six.P) , u)
    plane : fst M.K → fst D
    plane w = fst axes (fst (fst chart) w)
    value : fst Six.P → fst A
    value (u , w) = fst e (bit u , plane w)

    abstract
      dies : (u : fst M.C₂) → isInKer read (fst post (bit u))
      dies = ℤ/2-elim {A = λ u → isInKer read (fst post (bit u))}
        (cong (λ b → fst read (fst post b)) (pres1 (snd seven))
           ∙ pres1 (snd (compGroupHom post read)))
        (cong (λ b → fst read (fst post b)) (Seven.extra c)
           ∙ first _ ∙ SevenLiftDeath.killed)

      in-kernel : (z : fst Six.P) → isInKer E (value z)
      in-kernel (u , w) = Five.exact _ (pres· (snd read) (fst post (bit u)) (fst E₃ (plane w))
        ∙ cong₂ Y._·_ (dies u) (on-susp (plane w)) ∙ Y.·IdR _)

      period : (z : fst Six.P) → Period 4 A (value z)
      period (u , w) = multiply A (value (u , w)) 2 2 ∙ cong (pos 2 ℤ[ A ]·_) t ∙ rUnitℤ· A (pos 2)
        where
        t : Period 2 A (value (u , w))
        t = send {n = 2} f (bit u , plane w) (≡-× (Values.binary (bit u)) (two (fst (fst chart) w)))

      unique : (u v : fst Six.P) → value u ≡ value v → u ≡ v
      unique (a , x) (b , y) r =
        let q = isoFunInjective (equivToIso e) (bit a , plane x) (bit b , plane y) r
        in ≡-× (cong snd (isoFunInjective (equivToIso (fst seven))
            (GroupStr.1g (snd Six.P) , a) (GroupStr.1g (snd Six.P) , b) (cong fst q)))
          (isoFunInjective (equivToIso (fst chart)) x y
            (mono {fst (fst chart) x} {fst (fst chart) y} (cong snd q)))

    entry : Fin 8 → Kernel
    entry i = let z = Iso.inv SplitKernel.code i in value z , period z , in-kernel z

    abstract
      cancel : {i j : Fin 8} → entry i ≡ entry j → i ≡ j
      cancel {i} {j} q = sym (Iso.sec SplitKernel.code i)
        ∙ cong (Iso.fun SplitKernel.code) (unique (Iso.inv SplitKernel.code i)
          (Iso.inv SplitKernel.code j) (cong fst q)) ∙ Iso.sec SplitKernel.code j

      cover : (x : fst D) → Period 4 D x → isInIm axes x
      cover x t = T.map build (exhausts bound entry cancel (fst E₃ x , send {n = 4} E₃ x t , Five.double x))
        where
        build : (Σ[ i ∈ Fin 8 ] entry i ≡ (fst E₃ x , send {n = 4} E₃ x t , Five.double x)) →
          Σ[ y ∈ fst Low.B ] fst axes y ≡ x
        build (i , r) =
          let (u , w) = Iso.inv SplitKernel.code i
          in fst (fst chart) w , cong snd (sym (retEq e (bit u , plane w))
             ∙ cong (invEq e) (cong fst r ∙ sym (cong (X._· fst E₃ x) (pres1 (snd post)) ∙ X.·IdL _))
             ∙ retEq e (1π' 16 , x))

abstract
  cover : (k : ℕ) (x : fst D) → Period (2 ^ k) D x → isInIm axes x
  cover k x t = T.rec T.squash₁ (λ c → With.cover c x (on-three k x t)) M.exists

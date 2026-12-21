{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourteenthSixAxis where

-- The generator on S⁶ has James invariant η². Composing with
-- σ₁₃ supplies the missing ση² coordinate without changing the
-- stable image. We compare the composites in the sphere section.

open import Cubical.Foundations.Prelude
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


open import SuspensionComposition using (iterate; module Post)
open import EighthClassification using (C₂; Klein; eighth-stem)
import JamesCupLift
private module Cup = JamesCupLift.At 4
open IsGroupHom
open ST using (∣_∣₂)

open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Empty as Empty using (isProp⊥; ⊥)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableSecond using (second-stem; second-stem-at-one)
open import UnstableClient using (thirteen-six; twelve-five)
open import StemSeven.Cyclic120 using (module Chart)
open import LowProducts using (η²)
open import HopfLiftDesuspension using (suspend-composite-at)
open import SpectrumCharts using (from-base)
open import SpectrumPairings using (read-class)
open import SixHopfParity using (module L)
open import FourteenthFiveDescent using (A; H)
open import SixFibreDetection using (detect)
open import FibreCohomology using (down)
import SixJames
import SixHopfParity
import TenthDescent
import NineSpectrum as N
import MuProduct as Mu
import FourteenthHopfAxis as Axis

up = iterate 19 5 10
private
  U = π'Gr 12 (S₊∙ 6)
  V = π'Gr 11 (S₊∙ 5)
  module C = Chart 59 U thirteen-six
  E = suspMapπ'Hom {A = S₊∙ 5} 11
  e = fst (from-base 9 0)
  next = suspMapπ'Hom {A = S₊∙ 6} 12

  abstract
    commute : ∣ η² 7 ∘∙ σ 4 ∣₂ ≡ Mu.σ·η²
    commute = sym (retEq e _) ∙ cong (invEq e)
      (sym (N.η²σ.evaluate N.η² N.σ (η² 7) (σ 3)
        (read-class 2 7 7 (η² 0)) (read-class 7 2 3 (σ 0))) ∙ N.η²·σ) ∙ retEq e _

    missed : isInIm E C.generator → Empty.⊥
    missed = T.rec isProp⊥ (λ { (v , t) → snotz (C.detect 30
      (cong (pos 30 ℤ[ U ]·_) (sym t) ∙ sym (homPresℤ· E v (pos 30))
        ∙ cong (fst E) (Chart.period 29 V twelve-five v) ∙ pres1 (snd E))) })

    natural : (x : fst U) → fst up (ST.map (_∘∙ σ 4) x) ≡
      fst from-seven (ST.map (_∘∙ σ 5) (fst next x))
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong (fst from-seven) (cong ∣_∣₂ (suspend-composite-at 12 19 g (σ 4)))

axis : fst A
axis = ST.map (_∘∙ σ 4) C.generator

abstract
  killed : isInKer up axis
  killed = natural C.generator ∙ Axis.product (fst next C.generator)

module At (h : SixJames.James) (p : SixJames.Agreement h) where
  private
    module J = SixHopfParity.At h p
    module Edge = TenthDescent.Edge {X = S₊∙ 5} h J.D.j (λ _ → refl) 10
    y = fst (L.H h 11) C.generator
    s = fst (second-stem 7)

    abstract
      nonzero : y ≡ 1π' 13 → Empty.⊥
      nonzero t = missed (subst (isInIm E) (Iso.sec (fst (L.Source.adj 11)) C.generator)
        (Edge.factor gap (fst (L.Source.down 11) C.generator)
          (isoFunInjective (fst (L.Target.adj 11)) _ _ (t ∙ sym (pres1 (snd (L.Target.up 11)))))))
        where
        gap : isContr (π' 11 J.G.fib)
        gap = detect 10 J.G.fib (isConnectedSubtr 3 6 J.D.second)
          (λ Z → down Z 11 (down Z 12 (down Z 13 (J.D.acyclic J.C.comparison Z))))

      read : y ≡ ∣ η² 7 ∣₂
      read = choose (invEq s y) (secEq s y)
        where
        choose : (i : fst C₂) → fst s i ≡ y → y ≡ ∣ η² 7 ∣₂
        choose (0 , _) t = Empty.rec (nonzero (sym t ∙ pres1 (snd (second-stem 7))))
        choose (1 , _) t = sym t ∙ second-stem-at-one 7
        choose (2 , ())

  abstract
    detected : fst (H h) axis ≡ Mu.σ·η²
    detected = L.Right.natural 18 11 (σ 3) h C.generator
      ∙ cong (ST.map (_∘∙ σ 4)) read ∙ commute

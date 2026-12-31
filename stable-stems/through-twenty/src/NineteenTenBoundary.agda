{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenTenBoundary where

-- The only possible binary boundary is W₁₀μη. Commuting η
-- through μ reduces it to 6σνμ, which is zero by 2μ = 0.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (module Torsion; Inverse; inverse; compose; two)
open import StemThree.TwoPrimaryReadout using (multiply)
open import LowProducts using (module StableRight; η)
open import SuspensionComposition using (iterate; module Post)
open import ChosenCharts using (C; K; module All)
open import PeriodCharts using (along; both; period)
open import ThreeByThree using (send; Period)
open import PrimaryHeight using (cancel)
open import TenLetterComparison using (James; Agreement; extension)
open import TenthWhiteheadReduction public using (A; B; E; P; D)
open import SeventeenTenProducts using (w; s; six)
open import RimProjection using (complete)
import TenthWhiteheadReduction as Next
import EighteenTenthWhitehead as Triple
import MuClassification as Moore
import TenthComplete as Ten
import TenthDetection
import SeventhDetection
open ST using (∣_∣₂)
open IsGroupHom

X = Stem.G 10 7
Y = Stem.G 9 9
private
  e = Ten.stable 7
  module Axis = Chart 5 X e
  scale = Torsion.scale A (π'-comm 27 {A = S₊∙ 10}) 3
  t = compGroupHom P scale
  post = π'∘∙Hom 28 (η 16)
  module H = GroupStr (snd A)

  abstract
    power : (n : ℕ) → Inverse 3 (2 ^ n)
    power zero = inverse 3 1 1 0 refl
    power (suc n) = compose (two 1) (power n)

    square : (v : fst Y) → Period 2 Y v
    square = along 2 (All.nine complete 9) (both {C 2} {K} 2 (period 1 1)
      (both 2 (period 1 1) (period 1 1)))

    product : (v : fst Y) → isInKer P (fst post v)
    product = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      let pre = StableRight.precompose 9 9 g (S₊∙ 10) in
      cong ∣_∣₂ (sym (∘∙-assoc w (η 16) g))
      ∙ cong (fst pre) six ∙ homPresℤ· pre ∣ s ∣₂ (pos 6)
      ∙ multiply A (fst pre ∣ s ∣₂) 3 2
      ∙ cong (pos 3 ℤ[ A ]·_) (send {n = 2} (π'∘∙Hom 28 s) ∣ g ∣₂ (square ∣ g ∣₂))
      ∙ rUnitℤ· A (pos 3)

    right : isInKer P (Ten.Stable.mu-eta-image 7)
    right = T.rec (ST.squash₂ _ _) (λ c →
      let u = SeventhDetection.On.m c in
      cong (fst P) (cong (fst (iterate 21 11 7)) (sym (TenthDetection.second-axis c))
        ∙ Post.natural 11 2 1 HopfMap 17 u) ∙ product (fst (iterate 11 2 17) u))
      Moore.exists

    base : isInKer t Axis.generator
    base = sym (homPresℤ· P Axis.generator (pos 3))
      ∙ cong (fst P) (sym (homPresℤ· (GroupEquiv→GroupHom e) (1 , tt) (pos 3))
        ∙ Ten.Stable.residue-three 7) ∙ right

    third : (v : fst X) → Period 3 A (fst P v)
    third v = let n = pos (fst (invEq (fst e) v)) in
      cong (fst t) (sym (Axis.generates v)) ∙ homPresℤ· t Axis.generator n
      ∙ cong (n ℤ[ A ]·_) base ∙ rUnitℤ· A n

module On (h : James) (a : Agreement h) =
  Next.On h a Triple.value Triple.nonzero (Triple.On.kernel h a) (Chart.period 1 _ (first 25))

abstract
  kernel : (x : fst A) → isInKer E x → Period 3 A x
  kernel x p = T.rec (ST.squash₂ _ _) (λ { (h , a) → T.rec (ST.squash₂ _ _)
    (λ { (v , q) → subst (Period 3 A) q (third v) }) (On.boundary h a x p) }) extension

  mono : (r : ℕ) (x : fst A) → Period (2 ^ r) A x → isInKer E x → x ≡ 1π' 29
  mono r x d p = cancel {A} 3 (2 ^ r) (power r) x (kernel x p) d

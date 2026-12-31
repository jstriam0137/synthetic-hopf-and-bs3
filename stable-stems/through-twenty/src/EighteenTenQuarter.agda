{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTenQuarter where

-- The two axes in E₉ have different stable right η products.
-- Consequently any class y of order eight on S¹⁰ satisfies
-- 2y = ± E²(σζ) and 4y is the Whitehead class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import DyadicScale using (doubles)
open import EighteenOctonionicCharts using (σζ)
open import EighteenOctonion using (ζ₁₅)
open import HopfWitnesses using (σ; σ₄₆)
open import EighteenTenEta using (read; seen; rise; off)
open import EighteenTenPeriod using (B; p; double; reduce)
open import EighteenTenBinary using (bounded; large)
open import EighteenElevenFourth using (from-ten)
open import EighteenBinaryBounds using (A; c)
import BinaryReach
open import EighteenNineImage as Image using (a; b; module D; chart; first; second)
import TwelfthStable
import NineteenMarked as M
open import EighteenSigmaBound using (post)
open import SuspensionComposition using (iterate; module Post)
open import SuspensionThrough using (split)
import IndexedSuspensions as I
open import NuStarSuspension using (compare)
open import EighteenEtaReading using (η₆₃)
open import EighteenTenAttachment using (boundary; suspends)
open import EighteenTenLine using (z)
open import EighteenTenFibre using (E₁₀)
import StemSeven.EtaPre as Pre
import StemSeven.Signs as Signs
import DetectedQuarter
import JointInvolutionReading as Joint
open IsGroupHom

private
  next = iterate 25 14 38
  after = π'∘∙Hom 64 σ₄₆
  pre = Pre.With.At.by η₆₃ (S₊∙ 53)
  abstract
    raised : fst rise a ≡ fst post (fst next ζ₁₅)
    raised = I.Classes.unpack 63 45 (fst rise a) (fst (iterate 25 7 38) σζ)
      (sym (compare 26 9 36 a) ∙ sym (split 25 7 2 36 σζ)) ∙ Post.natural 25 14 7 σ 38 ζ₁₅
    natural : (t : π' 64 (S₊∙ 53)) → isInKer M.EtaReading.by-eta (fst post t)
    natural t = sym (Pre.With.commute η₆₃ σ₄₆ t)
      ∙ cong (fst after) (isContr→isProp (TwelfthStable.stable 39) (fst pre t) (1π' 65)) ∙ pres1 (snd after)

abstract
  killed : isInKer read a
  killed = cong (fst M.EtaReading.by-eta) raised ∙ natural (fst next ζ₁₅)

private
  h = compGroupHom (GroupEquiv→GroupHom chart) D.include
  module Q = DetectedQuarter.At h read (cong (fst read) first ∙ killed)
    (λ p → seen (cong (fst read) (sym second) ∙ p))
  module S = Signs.At B

  abstract
    signed : (y : fst B) → ¬ Period 4 B y → (u : fst D.image) → fst u ≡ fst p y →
      S.Signed (fst p y) a
    signed y nz u l = subst2 S.Signed eq first
      (Q.identify v (cong (fst read) eq ∙ cong (fst read) (sym (doubles B 1 y)) ∙ off y)
        (λ j → nz (multiply B y 2 2 ∙ cong (fst p) (sym eq) ∙ j)))
      where
      v : fst Joint.M
      v = invEq (fst chart) u
      eq : fst h v ≡ fst p y
      eq = cong fst (secEq (fst chart) u) ∙ l

abstract
  half : (y : fst B) → Period 8 B y → ¬ Period 4 B y → T.∥ S.Signed (fst p y) a ∥₁
  half y t nz = T.map (λ { (u , l) → signed y nz u l }) (double 3 y t)

  quarter : (y : fst B) → Period 8 B y → ¬ Period 4 B y → pos 4 ℤ[ B ]· y ≡ z
  quarter y t nz = T.rec (ST.squash₂ _ _) (λ j → multiply B y 2 2
    ∙ DetectedQuarter.fixed {B} _ _ (S.map p j) (sym (multiply B a 2 2) ∙ Image.order)
    ∙ sym boundary) (half y t nz)

  -- The fourth multiple on the next sphere is also determined.
  through : (x : fst (A 11)) → Period 8 (A 11) x → ¬ Period 4 (A 11) x →
    pos 4 ℤ[ A 11 ]· x ≡ fst E₁₀ a
  through x t nz = T.rec (ST.squash₂ _ _) (λ { (y , l , k , r) → via y l (reduce k y r) })
    (BinaryReach.lift (c 10) E₁₀ 2 (pos 2 ℤ[ A 11 ]· x) (sym (multiply (A 11) x 4 2) ∙ t) (from-ten x) bounded)
    where
    via : (y : fst B) → fst E₁₀ y ≡ pos 2 ℤ[ A 11 ]· x → Period 8 B y →
      pos 4 ℤ[ A 11 ]· x ≡ fst E₁₀ a
    via y l h = eq ∙ T.rec (ST.squash₂ _ _) (λ j →
      DetectedQuarter.fixed {A 11} _ _ (Signs.At.map (A 11) E₁₀ j)
        (sym (homPresℤ· E₁₀ a (pos 2)) ∙ suspends))
      (half y h (large y h (λ p → nz (eq ∙ p))))
      where
      eq : pos 4 ℤ[ A 11 ]· x ≡ fst E₁₀ (fst p y)
      eq = multiply (A 11) x 2 2 ∙ cong (pos 2 ℤ[ A 11 ]·_) (sym l) ∙ sym (homPresℤ· E₁₀ y (pos 2))

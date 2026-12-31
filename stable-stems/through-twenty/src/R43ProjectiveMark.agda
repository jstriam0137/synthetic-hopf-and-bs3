{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43ProjectiveMark where

open import Cubical.Data.Unit using (tt)

-- The secondary difference restricted to the two-line test has a
-- distinguished measurement. The lifts involved in defining it only
-- require a component of each reduction path.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import PointwiseAdem using (E; add)

private module R43ProjectiveDifference where
  -- If U is null and L lifts, the inner comparison Z is a constant
  -- plus a first square and a second square of two explicit differences.
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  import FirstSquareAt as First
  import SqFreeLoops
  import EMTrackClass
  module Δ (k : ℕ) = EMTrackClass.At ℤ/2 k
  import FirstSquareCore as Core
  open import R43IntegralTriangles using
    (module D52; module D55; module D57; module D58; module D59; P; R; L; U; square55; link)
  import R43ThirdIntegral as Third

  import SphereReductionDomain

  private
    origin = pt D55.Z
    abstract
      base : D55.red origin ≡ 0ₖ 55
      base = cong (λ f → f origin) (Core.red-path 53) ∙ snd (SphereReductionDomain.At.s 54)
      a : P origin ≡ 0ₖ 58
      a = cong D57.first (cong (Sq⁺ 55 2) base ∙ Sq⁺-zero 55 2) ∙ D57.zero-at
      b : R origin ≡ 0ₖ 59
      b = cong (Sq⁺ 55 4) base ∙ Sq⁺-zero 55 4

    left : R origin ≡ 0ₖ 59 → Sq⁺ 58 2 (P origin) ≡ 0ₖ 60
    left r = square55 origin ∙ cong D59.first r ∙ D59.zero-at
    right : P origin ≡ 0ₖ 58 → Sq⁺ 58 2 (P origin) ≡ 0ₖ 60
    right t = cong (Sq⁺ 58 2) t ∙ Sq⁺-zero 58 2

  constant : E 59
  constant = Δ.δ 58 (left b) (right a)
  Form : E 59 → Type
  Form v = Σ[ x ∈ E 58 ] Σ[ y ∈ E 57 ]
    v ≡ add 59 (Sq⁺ 58 1 x) (add 59 constant (Sq⁺ 57 2 y))

  private
    abstract
      changes : (r : R origin ≡ 0ₖ 59) → Δ.δ 58 (left r) (left b) ≡ Sq⁺ 58 1 (Δ.δ 57 r b)
      changes r = Δ.prefix 58 (square55 origin) _ _
        ∙ Δ.suffix 58 (cong D59.first r) (cong D59.first b) D59.zero-at
        ∙ (λ i → Δ.δ 58 (cong (fst (D59.comparison refl (Sq⁺∙ 59 1) refl i)) r)
                         (cong (fst (D59.comparison refl (Sq⁺∙ 59 1) refl i)) b))
        ∙ SqFreeLoops.At.tracks 58 1 r b

      normal : (r : R origin ≡ 0ₖ 59) (t : P origin ≡ 0ₖ 58) →
        Δ.δ 58 (left r) (right t) ≡ add 59 (Sq⁺ 58 1 (Δ.δ 57 r b))
           (add 59 constant (Sq⁺ 57 2 (Δ.δ 56 a t)))
      normal r t =
        Δ.combine 58 (left r) (left b) (right t)
          ∙ cong₂ (add 59) (changes r)
            (Δ.combine 58 (left b) (right a) (right t)
              ∙ cong (add 59 constant) (Δ.suffix 58 (cong (Sq⁺ 58 2) a) (cong (Sq⁺ 58 2) t)
                (Sq⁺-zero 58 2) ∙ SqFreeLoops.At.tracks 57 2 a t))

    Goal : typ D55.Z → E 58 → Type
    Goal z v = (t : P z ≡ 0ₖ 58) (r : R z ≡ D58.first v) →
      Form (Third.Compare.A.short z t r (First.Pair.twice 56 v))
    abstract
      reduce : (m : typ D58.Z) → Goal origin (D58.red m)
      reduce m t r = Δ.δ 57 g b , Δ.δ 56 a t ,
        cong (λ p → Δ.δ 58 (square55 origin ∙ p) (right t)) along ∙ normal g t
        where
        g : R origin ≡ 0ₖ 59
        g = r ∙ D58.integral m
        along : cong D59.first r ∙ First.Pair.twice 56 (D58.red m)
          ≡ cong D59.first g ∙ D59.zero-at
        along = cong (cong D59.first r ∙_) (First.Pair.on-integral 56 m) ∙ assoc _ _ _
          ∙ cong (_∙ D59.zero-at) (sym (cong-∙ D59.first r (D58.integral m)))

  abstract
    evaluate : (s : typ D52.Z) → U s ≡ origin → (m : typ D58.Z) →
      L s ≡ D58.red m → Form (Third.From.Z s)
    evaluate s p m q = subst2 Goal (sym p) (sym q) (reduce m) (Third.J₀ s) (link s)

open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import EMTrackTest using (module At)
open IsGroupHom
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
import EMTrackMark as Marks
import Cubical.HITs.SetTruncation as ST
import EMTrackReindex
import SphereReductionDomain
open import TowerProbeBase using (B)
import SuspendedProjectiveIntegral as Section
import SuspendedEvenSection as Even
import EvenProjectiveSection
import MarkedReduction
import MarkedOddSquare

open import R43ProjectiveTest using (V; input; test; gap53; gap57; kills)
open import R43IntegralTriangles using (L; module D52)
import R43ThirdIntegral as Third
private module Terms = R43ProjectiveDifference using (Form; constant; evaluate)

private
  module A = EMTrackReindex.On 57 V
  module M = Marks.Over.AtTest 57 V test using (Null; connect; fixed; level)
  module R = A.AtMark test using (add-null; constant)
  module F = MarkedReduction.On 52 V (Section.In.section 2 48) gap53 using (module For)
  module G = MarkedReduction.On 56 V (Section.In.section 4 48) gap57 using (module For)
  module Y = MarkedOddSquare.On 56 V
      (Even.Over.section B 8 48 (λ y → EvenProjectiveSection.pair 4 (ST.map fst y))) gap57
    using (module Along)
  module S = MarkedOddSquare.Post 55 2 V test kills gap57 using (null)
  abstract
    word : (a : typ V → E 59) → ((x : typ V) → Terms.Form (a x)) → M.Null a
    word a e = M.connect (M.fixed (λ x → snd (snd (e x))))
      (R.add-null (Y.Along.null 1 test tt (λ x → fst (e x)))
        (R.add-null (R.constant Terms.constant) (S.null (λ x → fst (snd (e x))))))

module Along (s : V →∙ D52.Z) where
  private
    module A₁ = F.For (λ x → Sq⁺ 52 2 (D52.red (fst s x))) using (Agreement; chosen; contract)
    module A₂ = G.For (λ x → L (fst s x)) using (Agreement; chosen; integral)

  letter : typ V → E 59
  letter x = Third.From.Z (fst s x)

  private
    abstract
      calibrate : A₁.Agreement → A₂.Agreement → M.Null letter
      calibrate p q = word letter (λ x → Terms.evaluate (fst s x)
        (A₁.contract p x) (fst A₂.integral x) (q x))

  abstract
    mark : M.Null letter
    mark = ST.rec2 (M.level letter A.A.origin) calibrate A₁.chosen A₂.chosen

private
  data₀ = Section.In.section 1 48 input
point : V →∙ D52.Z
point = fst data₀
abstract
  reads : ∣ SphereReductionDomain.At.s 51 ∘∙ point ∣₂ ≡ input
  reads = snd data₀

open Along point public using (letter; mark)

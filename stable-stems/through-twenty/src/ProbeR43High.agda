{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43High where

-- On the degree-51 factor the joined defect has a measured
-- comparison with a known multiple of Sq⁷ Sq².

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import PointwiseAdem using (E; add)

private module R43HighAxis where
  -- If the left variable and its contraction are constant, only
  -- the path for the right variable remains. Its target is the
  -- integral comparison used in the two-line calibration.

  open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (assocₖ)
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
  import EMTrackClass

  private module EMTrackZigzag where
    -- A comparison through a fixed intermediate vertex is the sum
    -- of its constant part and a comparison at the variable vertex.

    import EMTrackComparison
    import EMTrackSplitting

    module Over (k : ℕ) {X : Type} (f : X → EMTrackClass.At.B ℤ/2 k) where
      module D = EMTrackClass.At ℤ/2 k using (B; combine; n; δ)
      module C = EMTrackComparison.Over.Along ℤ/2 k f using (extend; step; unfold)
      open D using (B; n)
      abstract
        across : {x y w z o : X} {v u : B} (p : x ≡ y) (j : x ≡ w) (r : w ≡ z) (b : y ≡ o)
            (l : f y ≡ v) (e : v ≡ u) (h : f z ≡ u) (t : f o ≡ u) →
          D.δ (C.extend p l ∙ e) (C.extend j (C.extend r h)) ≡
          add n (D.δ (l ∙ e) (C.extend b t)) (D.δ h (C.extend (sym (sym p ∙ j ∙ r) ∙ b) t))
        across {x} {y} {z = z} {u = u} p j r b l e h t = cong₂ D.δ (sym (assoc (cong f p) l e)) (C.unfold j r h)
          ∙ C.step p q v h ∙ D.combine v (C.extend b t) (C.extend s h)
          ∙ cong (add n (D.δ v (C.extend b t)))
            (EMTrackSplitting.Over.reverse k (C.extend b t) (C.extend s h) ∙ C.step s b h t)
          where
          v : f y ≡ u
          v = l ∙ e
          q : x ≡ z
          q = j ∙ r
          s : y ≡ z
          s = sym p ∙ q

  module Δ (k : ℕ) = EMTrackClass.At ℤ/2 k
  open import R43IntegralTriangles using (module D52; P; Q; R; L)
  import R43ThirdIntegral as Third

  import PointwiseRotation as Old
  import R43SecondarySquare as S
  import R43JoinedArms as J₁
  open J₁ using (F; V; t; common; at-left; at-zero)

  import R43JoinedSquare as JS
  import EMTrackComparison
  open import R43IntegralTriangles using (zero)

  module C = EMTrackComparison.Over.Along ℤ/2 59 Q using (extend)
  module Fixed (x : E 51) (a : Old.first x ≡ 0ₖ 54) (b : Sq⁺ 51 7 x ≡ 0ₖ 58) where
    private
      u : F (Old.first x) ≡ 0ₖ 61
      u = cong F a ∙ at-zero
      e : common (t x) ≡ 0ₖ 61
      e = sym (at-left x) ∙ u
      v : Q (Sq⁺ 51 7 x) ≡ 0ₖ 61
      v = J₁.other x ∙ e
    constant : E 60
    constant = add 60 (Δ.δ 59 (at-left x ∙ e) u) (Δ.δ 59 v (C.extend b zero))
    module For (y : E 53) (z : S.Z) (r : Old.second x y ≡ fst S.I.s z) where
      path : S.a (x , y) ≡ S.b z
      path i = a i , r i
      d : E 60
      d = JS.On.value (x , y) z path
      private
        module A = JS.At x y z path e using (first; second; split)
        p : Sq⁺ 55 3 (Old.second x y) ≡ Sq⁺ 51 7 x
        p = J₁.seven x y
        j : Sq⁺ 55 3 (Old.second x y) ≡ Sq⁺ 55 3 (fst S.I.s z)
        j = cong (Sq⁺ 55 3) r
        q : Sq⁺ 55 3 (Old.second x y) ≡ P z
        q = j ∙ J₁.to-P z
        h : Q (P z) ≡ 0ₖ 61
        h = Third.erase z
        l : Sq⁺ 51 7 x ≡ P z
        l = sym p ∙ q
      route : P z ≡ 0ₖ 58
      route = sym l ∙ b
      abstract
        formula : d ≡ add 60 constant (Third.Compare.value z route)
        formula = A.split ∙ cong (add 60 A.first) part ∙ assocₖ 60 A.first (Δ.δ 59 v (C.extend b zero)) (Third.Compare.value z route)
          where
          part : A.second ≡ add 60 (Δ.δ 59 v (C.extend b zero)) (Third.Compare.value z route)
          part = EMTrackZigzag.Over.across 59 Q p j (J₁.to-P z) b (J₁.other x) e h zero

open import Cubical.Data.Bool using (Bool)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open IsGroupHom
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)

open import TowerProbeComparison using (X)
open import ProbeComparisonEntries using (jv)
open import ProbeR43Square using (Bridge; y; z; square; left-v)
open import ProbeCalibratedSpace using (module Using)
open import R43IntegralTriangles using (module D52)
open import R43HighVariation using (module C; module M; module N; module R; standard)
open import R43HighCharacter using (module J)
import ProbeChosenIntegral
import ProbeCupChoice
import ProbeIntegralEquation
import PointwiseBockstein as B
import FirstSquareCore as Core
import PointwiseRotation as Old
import R43SecondarySquare as S
import R43JoinedSquare as JS
import Cubical.ZCohomology.GroupStructure as Int
import ProbeR43Joined as Joined

private
  module A = Using ProbeChosenIntegral.chosen using (third)
  module H₀ = ProbeIntegralEquation.Given ProbeCupChoice.chosen using (right)

  x₀ : E 51
  x₀ = fst (y (pt X))
  z′ : E 51 → S.Z
  z′ x = z (fst jv x)
  y′ : E 51 → E 53
  y′ x = snd (y (fst jv x))

  abstract
    fixed : Sq⁺ 51 7 x₀ ≡ 0ₖ 58
    fixed = cong (Sq⁺ 51 7) (snd A.third) ∙ Sq⁺-zero 51 7

    reduces : (x : E 51) → z′ x ≡ standard x
    reduces x = cong (Int._+ₖ_ (fst B.E.β l)) (snd H₀.right) ∙ Int.rUnitₖ 55 (fst B.E.β l)
      ∙ cong (fst B.E.β) (cong (Sq⁺ 52 2)
        (sym (Core.reads 49 refl (Sq⁺∙ 51 1) refl x) ∙ cong D52.red (λ i → Core.beta-path 49 i x)))
      ∙ (λ i → Core.beta-path 52 (~ i) (Sq⁺ 52 2 (D52.red (fst J.β x))))
      where
      l : E 54
      l = Sq⁺ 52 2 (Sq⁺ 51 1 x)

module On (h : Bridge) where
  private
    a : Old.first x₀ ≡ 0ₖ 54
    a = cong fst (square h (pt X))
    r : (x : E 51) → Old.second x₀ (y′ x) ≡ fst S.I.s (z′ x)
    r x = cong snd (square h (fst jv x))
    module D = R43HighAxis.Fixed x₀ a fixed using (module For; constant)
    module L (x : E 51) = D.For (y′ x) (z′ x) (r x)
    module V = R43HighVariation.On z′ L.route reduces using (bit; mark)

    abstract
      rewrite-value : (x : E 51) → Joined.On.value h (fst jv x) ≡ L.d x
      rewrite-value x = cong (λ p → JS.On.value (x₀ , y′ x) (z′ x) (λ i → p i , r x i))
        (left-v h x)
  bit : Bool
  bit = V.bit

  abstract
    mark : M.Mark (λ x → Joined.On.defect h (fst jv x)) (C.term bit)
    mark = N.drop-left (R.constant JS.offset)
      (M.connect (M.fixed (λ x → rewrite-value x ∙ L.formula x))
        (N.drop-left (R.constant D.constant) V.mark))

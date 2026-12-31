{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43ProjectiveEvaluation where

open import Cubical.Data.Unit using (tt)

-- A single calibration for both projective restrictions. Actual
-- integral representatives and components of their reductions are
-- sufficient. The original square can use arbitrary paths.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import PointwiseAdem using (E; add)

private module R43ProjectiveLeft where
  -- When the Bockstein of x contracts, the first arm reduces to
  -- its value at zero and the ordinary loop operation in degree 53.
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
  import SqFreeLoops
  import EMTrackClass
  module Δ (k : ℕ) = EMTrackClass.At ℤ/2 k
  import FirstSquareCore as Core
  open import R43IntegralTriangles using (module D52; module D59; module D60; P; L; U)
  import R43ThirdIntegral as Third

  import PointwiseRotation as Old
  import R43SecondarySquare as S
  import R43JoinedArms as J₁
  open J₁ using (F; V; w; t; common; at-left; at-zero)

  import R43JoinedSquare as JS
  import EMTrackComparison
  import SecondaryReduction as Sec
  import SphereReductionDomain
  open J₁ using (T; left; convert)

  module D = EMTrackComparison.Over.Along ℤ/2 59 F using (extend; unfold)

  row : E 53 → E 60
  row x = add 60 (Sq⁺ 56 4 (Sq⁺ 54 2 (Sq⁺ 53 1 x))) (Sq⁺ 53 7 x)

  private

    abstract
      linear : {x y : E 54} (p q : x ≡ y) →
        Δ.δ 59 (cong F p) (cong F q) ≡ row (Δ.δ 52 p q)
      linear {x} {y} p q = JS.Split.total
        (cong (Sq⁺ 57 4) r) (cong (Sq⁺ 57 4) s) (cong (Sq⁺ 54 7) p) (cong (Sq⁺ 54 7) q)
        ∙ cong₂ (add 60)
          (SqFreeLoops.At.tracks 56 4 r s ∙ cong (Sq⁺ 56 4)
            (SqFreeLoops.At.tracks 54 2 (cong (Sq⁺ 54 1) p) (cong (Sq⁺ 54 1) q)
              ∙ cong (Sq⁺ 54 2) (SqFreeLoops.At.tracks 53 1 p q))) (SqFreeLoops.At.tracks 53 7 p q)
        where
        r s : Sq⁺ 55 2 (Sq⁺ 54 1 x) ≡ Sq⁺ 55 2 (Sq⁺ 54 1 y)
        r = cong (Sq⁺ 55 2) (cong (Sq⁺ 54 1) p)
        s = cong (Sq⁺ 55 2) (cong (Sq⁺ 54 1) q)

    base = pt D52.Z
    red0 : D52.red base ≡ 0ₖ 52
    red0 = (λ i → Core.red-path 50 i base) ∙ snd (SphereReductionDomain.At.s 51)
    T₀ : T base ≡ 0ₖ 54
    T₀ = cong (Sq⁺ 52 2) red0 ∙ Sq⁺-zero 52 2
    w₀ : w base ≡ 0ₖ 60
    w₀ = cong (Sq⁺ 52 8) red0 ∙ Sq⁺-zero 52 8

  close : {s : typ D52.Z} → s ≡ base → w s ≡ 0ₖ 60
  close p = cong w p ∙ w₀
  end : {s : typ D52.Z} → s ≡ base → common s ≡ 0ₖ 61
  end p = Sec.apply (close p)

  private
    value : {s : typ D52.Z} → s ≡ base → T s ≡ 0ₖ 54 → E 60
    value {s} p q = Δ.δ 59 (left s ∙ end p) (D.extend q at-zero)
  constant : E 60
  constant = value refl T₀

  Form : E 60 → Type
  Form z = Σ[ a ∈ E 53 ] z ≡ add 60 constant (row a)
  private
    abstract
      at : (p : T base ≡ 0ₖ 54) → Form (value refl p)
      at p = Δ.δ 52 T₀ p , Δ.combine 59 (left base ∙ end refl) (D.extend T₀ at-zero) (D.extend p at-zero)
        ∙ cong (add 60 constant) (Δ.suffix 59 (cong F T₀) (cong F p) at-zero ∙ linear T₀ p)

      general : {s : typ D52.Z} (p : s ≡ base) (q : T s ≡ 0ₖ 54) → Form (value p q)
      general p = J (λ u r → (q : T u ≡ 0ₖ 54) → Form (value (sym r) q)) at (sym p)

  abstract
    evaluate : (x : E 51) (a : Old.first x ≡ 0ₖ 54) (p : t x ≡ base) →
      Form (Δ.δ 59 (at-left x ∙ end p) (D.extend a at-zero))
    evaluate x a p = subst Form (sym compared) (general p q)
      where
      q : T (t x) ≡ 0ₖ 54
      q = sym (convert x) ∙ a
      compared : Δ.δ 59 (at-left x ∙ end p) (D.extend a at-zero) ≡ value p q
      compared = cong (λ z → Δ.δ 59 z (D.extend a at-zero))
          (sym (assoc (cong F (convert x)) (left (t x)) (end p)))
        ∙ EMTrackComparison.Over.move ℤ/2 59 (cong F (convert x)) (left (t x) ∙ end p) (D.extend a at-zero)
        ∙ cong (Δ.δ 59 (left (t x) ∙ end p)) (D.unfold (sym (convert x)) a at-zero)

private module R43ProjectiveRight where
  -- If both degree-59 inputs lift integrally, the second comparison
  -- is a first square. The path between the inputs need not be fixed.
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
  import EMTrackClass
  module Δ (k : ℕ) = EMTrackClass.At ℤ/2 k
  import FirstSquareCore as Core
  open import R43IntegralTriangles using (module D52; module D59; module D60; P; Q; R; L; U; square55)
  import R43ThirdIntegral as Third

  import PointwiseRotation as Old
  import R43SecondarySquare as S
  import R43AlignedDrop as Drop
  import R43JoinedArms as J₁
  open J₁ using (V; w; t; common; at-right; at-bottom)

  import EMTrackComparison
  import SecondaryReduction as Sec
  open J₁ using (to-P; bridge; seven)

  open import R43ProjectivePair using (Form; both)
  module D = EMTrackComparison.Over.Along ℤ/2 59 D60.first using (extend; unfold)
  module M = EMTrackComparison.Over.Along ℤ/2 59 Q using (unfold)
  private
    abstract
      through : {i j : E 60} {u : E 61} (s : i ≡ j) (l : D60.first j ≡ u) (r : u ≡ 0ₖ 61)
        {v : E 60} (p : j ≡ v) (q : D60.first v ≡ 0ₖ 61) →
        l ∙ r ≡ D.extend p q →
        (cong D60.first s ∙ l) ∙ r ≡ D.extend (s ∙ p) q
      through s l r p q e = sym (assoc (cong D60.first s) l r)
        ∙ cong (cong D60.first s ∙_) e ∙ D.unfold s p q

      ready : (x : E 60) (y : E 59) (p : x ≡ 0ₖ 60) →
        Drop.drop x y ∙ Sec.apply p ≡ D.extend (Drop.reduce y p) (Core.twice 57 y)
      ready x y p = Drop.along y p

      front : {u v : E 58} (j : u ≡ v) (x : E 60) (y : E 59)
        (a : Sq⁺ 58 2 v ≡ add 60 x (D59.first y)) (p : x ≡ 0ₖ 60) →
        (cong Q j ∙ (cong D60.first a ∙ Drop.drop x y)) ∙ Sec.apply p ≡
        Sec.long {x = y} (cong (Sq⁺ 58 2) j ∙ a ∙ Drop.reduce y p)
      front j x y a p = through (cong (Sq⁺ 58 2) j)
        (D.extend a (Drop.drop x y)) (Sec.apply p) (a ∙ Drop.reduce y p) (Core.twice 57 y)
        (through a (Drop.drop x y) (Sec.apply p) (Drop.reduce y p) (Core.twice 57 y) (ready x y p))

      two : {u v b : E 58} (j : u ≡ v) (k : v ≡ b) (y : E 59) (a : Sq⁺ 58 2 b ≡ D59.first y) →
        cong Q j ∙ (cong Q k ∙ Sec.long {x = y} a) ≡
        Sec.long {x = y} (cong (Sq⁺ 58 2) (j ∙ k) ∙ a)
      two j k y a = M.unfold j k (Sec.long {x = y} a)
        ∙ D.unfold (cong (Sq⁺ 58 2) (j ∙ k)) a (Core.twice 57 y)

  module On (x : E 51) (y : E 53) (z : S.Z) (r : Old.second x y ≡ fst S.I.s z)
      (p : w (t x) ≡ 0ₖ 60) where
    private
      u : E 58
      u = Sq⁺ 55 3 (Old.second x y)
      l : E 59
      l = Sq⁺ 51 8 x
      a : Sq⁺ 58 2 u ≡ D59.first l
      a = cong (Sq⁺ 58 2) (seven x y) ∙ bridge x ∙ Drop.reduce l p
      j : u ≡ P z
      j = cong (Sq⁺ 55 3) r ∙ to-P z
      b : Sq⁺ 58 2 u ≡ D59.first (R z)
      b = cong (Sq⁺ 58 2) j ∙ square55 z
      e : common (t x) ≡ 0ₖ 61
      e = Sec.apply p

    abstract
      evaluate : (s t′ : typ D59.Z) (h : l ≡ D59.red s) (k : R z ≡ D59.red t′) →
        Form (Δ.δ 59 (at-right x y ∙ e) (cong V r ∙ at-bottom z))
      evaluate s t′ h k = subst Form (sym (cong₂ (Δ.δ 59)
        (front (seven x y) (w (t x)) l (bridge x) p)
        (two (cong (Sq⁺ 55 3) r) (to-P z) (R z) (square55 z))))
        (both {x = l} {y = R z} a b s t′ h k)

open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import EMTrackTest using (module At)
open import AdamsTerms using (H)
open IsGroupHom
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import SuspendedProjectiveClass using (K)
import EMTrackMark as Marks
import Cubical.HITs.SetTruncation as ST
import EMTrackSquares
import EMTrackReindex
import FirstSquareCore as Core
import SphereReductionDomain
open import PointwiseEven using (Odd)
import SuspendedEvenSection as Even
import MarkedReduction
import MarkedOddSquare

open import R43IntegralTriangles using (module D52; module D59; R)
import R43SecondarySquare as S
import R43JoinedArms as J₁
import R43JoinedSquare as JS
private module A = R43ProjectiveLeft using (Form; close; constant; end; evaluate)

import R43ProjectivePair

section : Pointed₀ → ℕ → Type
section X k = (x : fst (H X (2 + k))) → Σ[ u ∈ (X →∙ Core.Z k) ]
    ∣ SphereReductionDomain.At.s (suc k) ∘∙ u ∣₂ ≡ x
even : Pointed₀ → ℕ → Type
even X k = (x : fst (H X (2 + k))) → Σ[ u ∈ (X →∙ K (2 + k)) ] (∣ u ∣₂ ≡ x)
    × ((i : ℕ) → Odd i → Sq⁺∙ (2 + k) i ∘∙ u ≡ const∙ _ _)
gap : Pointed₀ → ℕ → Type
gap X n = (x : fst (H X n)) → x ≡ 0ₕ∙ n

module On (X : Pointed₀) (c₅ : section X 49) (c₉ : section X 57)
    (e₃ : even X 51) (e₉ : even X 57)
    (g₀ : gap X 50) (g₂ : gap X 52) (g₈ : gap X 58)
    (ψ : AbGroupHom (H X 59) Scalars) where
  module M = Marks.Over.AtTest 58 X ψ
  module N = EMTrackReindex.On.AtMark 58 X ψ
  private
    module V = MarkedReduction.On 49 X c₅ g₀ using (module For)
    module L = MarkedReduction.On 57 X c₉ g₈ using (module For)
    module G = MarkedOddSquare.On 51 X e₃ g₂ using (module Along)
    module H₀ = MarkedOddSquare.On 57 X e₉ g₈ using (module Along)
    module O = EMTrackSquares.On.Along 54 4 X ψ using (pull; zero)
    module P = EMTrackSquares.On.Along 52 2 X O.pull using (pull; zero)
    abstract
      first : (a : typ X → E 60) → ((u : typ X) → A.Form (a u)) → M.Null a
      first a h = M.connect (M.fixed (λ u → snd (h u))) (N.add-null (N.constant A.constant)
        (N.add-null (O.zero (P.zero (G.Along.null 1 P.pull tt f)))
          (G.Along.null 7 ψ tt f)))
        where
        f : typ X → E 53
        f u = fst (h u)

      second : (a : typ X → E 60) → ((u : typ X) → R43ProjectivePair.Form (a u)) → M.Null a
      second a h = M.connect (M.fixed (λ u → snd (h u))) (H₀.Along.null 1 ψ tt (λ u → fst (h u)))

  module Apply (y : typ X → S.Y) (z : typ X → S.Z)
      (h : (u : typ X) → S.a (y u) ≡ S.b (z u)) where
    value : typ X → E 60
    value u = JS.On.value (y u) (z u) (h u)
    private
      x : typ X → E 51
      x u = fst (y u)
      module U = V.For x using (Agreement; chosen; contract)
      module L₁ = L.For (λ u → Sq⁺ 51 8 (x u)) using (Agreement; chosen; integral)
      module L₂ = L.For (λ u → R (z u)) using (Agreement; chosen; integral)
      module Given (p : U.Agreement) where
        private
          null : (u : typ X) → J₁.t (x u) ≡ pt D52.Z
          null = U.contract p
          module B₀ (u : typ X) = JS.At (x u) (snd (y u)) (z u) (h u) (A.end (null u))
        abstract
          mark : L₁.Agreement → L₂.Agreement → M.Null value
          mark q r = M.connect (M.fixed B₀.split)
            (N.add-null (first B₀.first (λ u → A.evaluate (x u) (cong fst (h u)) (null u)))
              (second B₀.second (λ u → R43ProjectiveRight.On.evaluate (x u) (snd (y u)) (z u)
                (cong snd (h u)) (A.close (null u))
                (fst L₁.integral u) (fst L₂.integral u) (q u) (r u))))
    abstract
      mark : M.Null value
      mark = ST.rec (M.level value (λ _ → 0ₖ 60))
        (λ p → ST.rec2 (M.level value (λ _ → 0ₖ 60)) (Given.mark p) L₁.chosen L₂.chosen) U.chosen

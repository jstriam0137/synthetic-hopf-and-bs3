{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenDecomposables where

-- The complete positive part of multiplication into degree fourteen.
-- There is a nonzero product precisely on the σ² axis, while no
-- member of the fourfold bracket can be a sum of such products.

open import Cubical.Foundations.Prelude

private module CubicAlphaZeta where
  -- The two middle composites agree after graded interchange, while
  -- the triples of the two arguments are opposite. Their difference
  -- therefore has order nine and is annihilated by α₁.

  private module CubicCentralSign where
    -- The two middle composites acquire a minus sign on interchange.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.HITs.Susp using (suspFun∙)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
    open import StableStems.Range using (module Stem)
    open import SuspensionComposition using (S; iterate; raise; module Along)
    open import JoinInterchange using (normalize-many)
    open import TodaRowTest using (pre; post)
    open import CubicRowGeometry using (f; q)
    open import CubicChi using (G; D)
    open import CubicChiMirror using (E)
    open import BetaOne using (α₁)
    open import ThirdStageRaise using (step)
    open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import ReadSuspensions using (on-map)
    import BetaOne as B
    import GradedInterchange as Sign
    open ST using (∣_∣₂)

    private
      module A = GroupStr (snd D)
      module Lower = Sign.Reflect 29 15 3 (snd (fst (Stem.stabilize 14 3))) idGroupHom using (module At)

      composite : (m : ℕ) → fst (π'Gr m (S 15)) → fst (π'Gr 29 (S m)) → fst D
      composite m = ST.rec2 ST.squash₂ (λ f g → ∣ f ∘∙ g ∣₂)

      abstract
        combine : (m : ℕ) (u : fst (π'Gr m (S 15))) (v : fst (π'Gr 29 (S m)))
          (x : S m →∙ S 15) (y : S 29 →∙ S m) →
          u ≡ ∣ x ∣₂ → v ≡ ∣ y ∣₂ → composite m u v ≡ ∣ x ∘∙ y ∣₂
        combine m u v x y a b = cong₂ (composite m) a b

        swap : (a : S 7 →∙ S 4) (x : S 23 →∙ S 12) →
          composite 26 (fst (iterate 23 12 3) ∣ x ∣₂) (fst (iterate 7 4 22) ∣ a ∣₂)
            ≡ A.inv (composite 18 (fst (iterate 7 4 11) ∣ a ∣₂) (fst (iterate 23 12 6) ∣ x ∣₂))
        swap a x = Cut.negative-sign
          (combine 26 _ _ (raise 23 12 3 x) (raise 7 4 22 a) (on-map 23 12 3 x) (on-map 7 4 22 a))
          (combine 18 _ _ (raise 7 4 11 a) (raise 23 12 6 x) (on-map 7 4 11 a) (on-map 23 12 6 x))
          (Top.negative-sign 240 refl)
          where
          module Cut = Lower.At 26 18 (raise 23 12 3 x) (raise 7 4 22 a) (raise 7 4 11 a) (raise 23 12 6 x)
          module Top = Sign.Square.Raised 7 4 23 12 a x refl refl refl refl
            (fst (Along.ordinary 7 4 24 a)) (fst (Along.ordinary 7 4 13 a)) refl refl
            (normalize-many 7 4 25 a) (normalize-many 7 4 14 a)

        change : (n : ℕ) → fst (fst (Stem.stabilize 3 n)) ∣ α₁ 0 ∣₂ ≡ ∣ α₁ n ∣₂
        change zero = refl
        change (suc n) = cong (fst (fst (Stem.step 3 n))) (change n) ∙ B.step n

        pre-q : (x : fst G) → pre q x ≡ composite 26 x (fst (iterate 7 4 22) ∣ α₁ 0 ∣₂)
        pre-q = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong (fst (π'∘∙Hom 29 u)) (step 21 ∙ sym (change 22))

        post-f : (x : fst (Stem.G 11 6)) → composite 18 (fst (iterate 7 4 11) ∣ α₁ 0 ∣₂) x ≡ post f x
        post-f = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong (ST.map (_∘∙ u)) (change 11)

        at-base : (x : fst (Stem.G 11 0)) → pre q (fst (iterate 23 12 3) x)
          ≡ A.inv (post f (fst (iterate 23 12 6) x))
        at-base = ST.elim (λ _ → ST.isSetPathImplicit) λ u → pre-q (fst (iterate 23 12 3) ∣ u ∣₂)
          ∙ swap (α₁ 0) u ∙ cong A.inv (post-f (fst (iterate 23 12 6) ∣ u ∣₂))

    abstract
      interchange : (x : fst G) → pre q x ≡ A.inv (post f (fst E x))
      interchange x = let t = fst (Stem.stabilize 11 3) in
        subst (λ y → pre q y ≡ A.inv (post f (fst E y))) (secEq t x) (at-base (invEq t x))

  private module CubicChiOrder where
    -- The old boundaries are ternary. One is detected at the bottom of
    -- the stable range, and the other is killed by sliding the degree
    -- past its first letter.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Empty using (isProp⊥)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Susp using (suspFun; suspFun∙)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (-Π; 1π')
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import StableStems.Range using (module Stem)
    open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
    open import HigherStems.SuspendedDegree using (ordinary-degree-class)
    open import SuspensionComposition using (S; iterate; module Along)
    open import SuspendedClasses using (pointed)
    open import ThreeByThree using (Period)
    open import CubicRowGeometry using (d; h; k; g; e)
    open import CubicRow using (Diagram)
    open import CubicChi using (G)
    open import BetaOne as B using (α₁)
    open import ThirdStageRaise using (step)
    import HigherStems.Toda as Toda
    import TodaPairRaise
    import TodaLadder
    import TodaRowRealization as Real
    import ElevenEndpoints
    import MooreIncidence as M
    open ST using (∣_∣₂)

    module At (w : Diagram) where
      open Diagram w
      open CubicChi.At w
      private
        module Lo = Toda.Bracket (α₁ 8) d U using (Member; from-null-classes)
        module P = Toda.Bracket U h k using (LeftNull; RightNull; value)
        module Q = Toda.Bracket g e W using (Member)
        u = Along.ordinary 15 8
        module F = TodaPairRaise.Twice (α₁ 8) d U (α₁ 9) (degree 16 3) (u 8 s) (α₁ 10) (degree 17 3) (u 9 s)
          using (send)
        module J = TodaPairRaise.Twice (α₁ 10) (degree 17 3) (u 9 s) (α₁ 11) (degree 18 3) (u 10 s)
          (α₁ 12) (degree 19 3) (u 11 s) using (send)
        module K = TodaPairRaise.Twice (α₁ 12) (degree 19 3) (u 11 s) (α₁ 13) (degree 20 3) (u 12 s) g e W
          using (send)

        abstract
          raised : (x : fst (Stem.G 11 0)) → Lo.Member x → Q.Member (fst (iterate 23 12 6) x)
          raised x a = K.send (step 12) (ordinary-degree-class 19 3) refl (step 13) (ordinary-degree-class 20 3) refl _
            (J.send (step 10) (ordinary-degree-class 17 3) refl (step 11) (ordinary-degree-class 18 3) refl _
              (F.send (step 8) (ordinary-degree-class 15 3) refl (step 9) (ordinary-degree-class 16 3) refl x a))

          reflect : (x : fst (Stem.G 11 0)) → fst (iterate 23 12 6) x ≡ 1π' 30 → x ≡ 1π' 24
          reflect x z = let E = Stem.stabilize 11 6 in sym (retEq (fst E) x)
            ∙ cong (invEq (fst E)) (z ∙ sym (IsGroupHom.pres1 (snd E))) ∙ retEq (fst E) _

        module AlongNull (t : Real.Null (d ∘∙ U)) (l : P.LeftNull) (r : P.RightNull) where
          module J₀ = TodaLadder.Four (pt (S 15)) (pt (S 15)) (pt (S 22))
            (fst d) (fst U) (fst h) (fst k) (λ z i → fst (t i) z)
            (λ z i → fst (l i) z) (λ z i → fst (r i) z) using (before)
          module A₀ = Real.Bracket d U h t l using (negative; r)
          module B₀ = Real.Bracket U h k l r using (positive; r)

          abstract
            slide : ∣ d ∘∙ B₀.r ∣₂ ≡ 1π' 27
            slide = pointed N.ca (d ∘∙ B₀.r) (-Π A₀.r ∘∙ suspFun∙ (fst k))
              (cong (fst d ∘_) (sym B₀.positive) ∙ funExt J₀.before ∙ cong (_∘ suspFun (fst k)) A₀.negative)
              ∙ N.right₁ ∣ -Π A₀.r ∣₂

      abstract
        nonzero : ¬ (fst C.old₂ ≡ 1π' 30)
        nonzero z = T.rec isProp⊥ (λ { (x , m) → ElevenEndpoints.live (α₁ 8) U (B.three 8 , B.nonzero 8)
          (first , live) (subst Lo.Member (reflect x (Right.independent W (_ , raised x m) C.old₂ ∙ z)) m) })
          (Lo.from-null-classes (source-degree 15 3 (α₁ 8) ∙ B.three 8) N.dU)

        three : Period 3 G (fst C.old₁)
        three = T.rec2 (ST.squash₂ _ _) (λ { t ((l , r) , p) → subst (Period 3 G) p
          (sym (M.Action.scale 14 25 (3 , refl) {3} d
            (pos 3 , refl , sym (pinchMultiple-class 15 3 (idfun∙ _))) (P.value (l , r)))
            ∙ AlongNull.slide t l r) }) (Iso.fun ST.PathIdTrunc₀Iso N.dU) (snd C.old₁)

  open import Cubical.Foundations.Equiv using (invEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom; π'-comm)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import CubicRowGeometry using (f)
  open import CubicRow using (Diagram; row)
  open import CubicChi using (G; H; D)
  open import CubicChiMirror using (E)
  open CubicCentralSign using (interchange)
  open import FourteenCubicLetters using (product)

  import FourteenCubicPeriods
  import ThirdPrimitive
  import CubicMarked
  open IsGroupHom

  private
    e = CubicMarked.Integral.stable 6
    module Z = Chart 503 H e using (generates; generator; period)
    module A = GroupStr (snd D)
    module B = GroupStr (snd H)
    a = π'∘∙Hom 29 f
    comm = π'-comm 28 {A = S₊∙ 19}
    scale = Torsion.scale H comm 3
    module Detect = ThirdPrimitive.Action comm a Z.generator FourteenCubicPeriods.first using (detect)

    -- A nonzero triple of period three in the cyclic group of order
    -- 504 = 56 · 9 cannot be a ninth multiple.
    abstract
      indivisible : (x y : fst H) → Period 3 H y → ¬ (y ≡ B.1g) → pos 3 ℤ[ H ]· x ≡ y →
        (u : fst H) → ¬ (x ≡ pos 3 ℤ[ H ]· u)
      indivisible x y t nz v u p = nz (sym (B.·IdR y) ∙ cong (y B.·_) (sym z)
        ∙ multiply H y 19 3 ∙ cong (pos 19 ℤ[ H ]·_) t ∙ rUnitℤ· H (pos 19))
        where
        z : pos 56 ℤ[ H ]· y ≡ B.1g
        z = cong (pos 56 ℤ[ H ]·_) (sym v ∙ cong (pos 3 ℤ[ H ]·_) p ∙ sym (multiply H u 3 3))
          ∙ sym (multiply H u 56 9) ∙ Z.period u

      twice-negative : (y : fst H) → Period 3 H y → B.inv y B.· B.inv y ≡ y
      twice-negative y t = GroupTheory.·CancelR H y
        (sym (B.·Assoc (B.inv y) (B.inv y) y) ∙ cong (B.inv y B.·_) (B.·InvL y)
          ∙ B.·IdR (B.inv y) ∙ sym (GroupTheory.invUniqueR H {g = y} {h = pos 2 ℤ[ H ]· y} t)
          ∙ cong (y B.·_) (B.·IdR y))

    module At (w : Diagram) where
      open CubicChi.At w
      module M = CubicChiMirror.At w using (mirror)
      module O = CubicChiOrder.At w using (nonzero; three)
      x = C.Y B.· B.inv (fst E C.X)
      y = fst C.old₂

      abstract
        left : pos 3 ℤ[ H ]· fst E C.X ≡ y
        left = sym (homPresℤ· E C.X (pos 3)) ∙ cong (fst E)
          (triple₁ ∙ sym (GroupTheory.invUniqueR G {g = fst C.old₁} {h = pos 2 ℤ[ G ]· fst C.old₁} O.three)
            ∙ sym double₁) ∙ sym M.mirror

        period : Period 3 H y
        period = subst (Period 3 H) (sym M.mirror)
          (send {n = 3} E (fst C.new₁) (subst (Period 3 G) (sym double₁)
            (send {n = 3} (Torsion.scale G (π'-comm 25 {A = S₊∙ 16}) 2) (fst C.old₁) O.three)))

        triple : pos 3 ℤ[ H ]· x ≡ y
        triple = pres· (snd scale) C.Y (B.inv (fst E C.X))
          ∙ cong₂ B._·_ triple₂ (presinv (snd scale) (fst E C.X) ∙ cong B.inv left)
          ∙ twice-negative y period

        killed : isInKer a x
        killed = pres· (snd a) C.Y (B.inv (fst E C.X))
          ∙ cong (fst a C.Y A.·_) (presinv (snd a) (fst E C.X) ∙ sym (interchange C.X))
          ∙ C.product

        zero : product ≡ 1π' 30
        zero = Detect.detect x (indivisible x y period O.nonzero triple) killed
          (pos (fst (invEq (fst e) x))) (sym (Z.generates x))

  abstract
    vanishes : product ≡ 1π' 30
    vanishes = T.rec (A.is-set _ _) At.zero row

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import SpectrumCharts using (G)
open SpectrumCharts.Products using (image)
open import ThreeByThree using (Period)
open import FourteenSpectrumSigns using
  (module NuLeft; module NuRight; nu-sign; module SixLeft; module SixRight)
open import FourteenSpectrumZero
open import FourteenSpectrumMarks using (σ; σ²; module Square; module Values; sigma-square; alternatives)
import FourteenSpectrumMarks as Marks
import FourteenSpectrumNu as N
import FourteenNuDeath as Binary
import FourteenBinary as B

import KappaNonzero
import KappaSeparation
import KappaConstruction as Br
import SectionMarkings as Section
open IsGroupHom

H = G 14 0
private
  module A = GroupStr (snd H)
  module S = Section.At 14 0 using (base; down; to-base; to-section)
  module B₀ = B.Section 0 using (kappa-at; marked)

abstract
  marked-zero : N.value ≡ A.1g
  marked-zero = N.decompose ∙ cong₂ A._·_ Binary.in-spectrum
    (cong (image 14 0) CubicAlphaZeta.vanishes ∙ pres1 (snd S.to-section))
    ∙ A.·IdR _

  zero-3 : (x : fst (G 3 11)) (y : fst (G 11 3)) → NuLeft.product x y ≡ A.1g
  zero-3 x y = N.calculate x y
    ∙ cong (m ℤ[ H ]·_) (cong (n ℤ[ H ]·_) (sym N.decompose ∙ marked-zero) ∙ rUnitℤ· H n)
    ∙ rUnitℤ· H m
    where
    m : Cubical.Data.Int.Base.ℤ
    m = pos (N.Third.coefficient x)
    n : Cubical.Data.Int.Base.ℤ
    n = pos (N.Eleventh.coefficient y)

  zero-11 : (x : fst (G 11 3)) (y : fst (G 3 11)) → NuRight.product x y ≡ A.1g
  zero-11 x y = nu-sign y x ∙ cong A.inv (zero-3 y x) ∙ GroupTheory.inv1g H

data Inputs : Type₀ where
  p₁ : fst (G 1 13) → fst (G 13 1) → Inputs
  p₂ : fst (G 2 12) → fst (G 12 2) → Inputs
  p₃ : fst (G 3 11) → fst (G 11 3) → Inputs
  p₄ : fst (G 4 10) → fst (G 10 4) → Inputs
  p₅ : fst (G 5 9) → fst (G 9 5) → Inputs
  p₆ : fst (G 6 8) → fst (G 8 6) → Inputs
  p₇ : fst (G 7 7) → fst (G 7 7) → Inputs
  p₈ : fst (G 8 6) → fst (G 6 8) → Inputs
  p₉ : fst (G 9 5) → fst (G 5 9) → Inputs
  p₁₀ : fst (G 10 4) → fst (G 4 10) → Inputs
  p₁₁ : fst (G 11 3) → fst (G 3 11) → Inputs
  p₁₂ : fst (G 12 2) → fst (G 2 12) → Inputs
  p₁₃ : fst (G 13 1) → fst (G 1 13) → Inputs

multiply : Inputs → fst H
multiply (p₁ x y) = By1.product x y
multiply (p₂ x y) = By2.product x y
multiply (p₃ x y) = NuLeft.product x y
multiply (p₄ x y) = By4.product x y
multiply (p₅ x y) = By5.product x y
multiply (p₆ x y) = SixLeft.product x y
multiply (p₇ x y) = Square.product x y
multiply (p₈ x y) = SixRight.product x y
multiply (p₉ x y) = By9.product x y
multiply (p₁₀ x y) = By10.product x y
multiply (p₁₁ x y) = NuRight.product x y
multiply (p₁₂ x y) = By12.product x y
multiply (p₁₃ x y) = By13.product x y

-- A two-sided description of the image, with actual witnesses.
Decomposable : fst H → Type₀
Decomposable = Values.Either

abstract
  factors : (a : Inputs) → Decomposable (multiply a)
  factors (p₁ x y) = inl (zero-1 x y)
  factors (p₂ x y) = inl (zero-2 x y)
  factors (p₃ x y) = inl (zero-3 x y)
  factors (p₄ x y) = inl (zero-4 x y)
  factors (p₅ x y) = inl (zero-5 x y)
  factors (p₆ x y) = inl (zero-6 x y)
  factors (p₇ x y) = alternatives x y
  factors (p₈ x y) = inl (zero-8 x y)
  factors (p₉ x y) = inl (zero-9 x y)
  factors (p₁₀ x y) = inl (zero-10 x y)
  factors (p₁₁ x y) = inl (zero-11 x y)
  factors (p₁₂ x y) = inl (zero-12 x y)
  factors (p₁₃ x y) = inl (zero-13 x y)

  realizes : (x : fst H) → Decomposable x → Σ[ a ∈ Inputs ] multiply a ≡ x
  realizes x (inl p) = p₇ A₇.1g σ , pres1 (snd (Square.by-right σ)) ∙ sym p
    where module A₇ = GroupStr (snd (G 7 7))
  realizes x (inr p) = p₇ σ σ , sigma-square ∙ sym p

  closed : (x y : fst H) → Decomposable x → Decomposable y → Decomposable (x A.· y)
  closed = Values.closed

  excludes : (x : fst H) → Marks.At.Bracket 0 x → ¬ Decomposable x
  excludes x b (inl p) = KappaNonzero.excludes-zero
    (subst Br.Kappa (cong S.down p ∙ pres1 (snd S.to-base)) b)
  excludes x b (inr p) = KappaSeparation.outside
    (subst Br.Kappa (cong S.down p ∙ S.base B.σ²) b)

  indecomposable : ¬ Decomposable B₀.kappa-at
  indecomposable = excludes B₀.kappa-at B₀.marked
